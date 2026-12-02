import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { deduceLine } from './line.mjs';

interface Puzzle {
  id: string;
  W: number;
  H: number;
  area: number;
  clues: number[][];
}

interface Budget {
  calls: number;
  work: number;
}

type ProbeResult = 'solved' | 'stuck' | 'contradiction';

// At 40 microseconds per call, the global call cap represents
// approximately 44 seconds of line solving.
//
// The independent work cap limits expensive, clue-dense lines.
// Actual wall-time calibration requires an external contest benchmark.
const GLOBAL_CALL_CAP = 1_100_000;
const GLOBAL_WORK_CAP = 1_200_000_000;

const MAX_RESTARTS = 3;
const RESTART_NODES = 4000;
const TOTAL_NODE_CAP = 24_000;

const OK = 1;
const CONTRA = 0;
const ABORT = -1;
const RESTART = -2;

function parsePuzzle(dir: string, id: string): Puzzle {
  const lines = readFileSync(join(dir, id, 'puzzle.txt'), 'utf8')
    .split(/\r?\n/)
    .map(s => s.trim())
    .filter(s => s.length !== 0);

  const [W, H] = lines[0].split(/\s+/).map(Number);
  const clues: number[][] = [];

  for (let l = 0; l < H + W; l++) {
    clues.push(
      lines[l + 1]
        .split(/\s+/)
        .map(Number)
        .filter(n => n > 0)
    );
  }

  return { id, W, H, area: W * H, clues };
}

function capForArea(area: number): number {
  if (area <= 625) return 45_000;
  if (area <= 900) return 75_000;
  if (area <= 1600) return 150_000;
  if (area <= 2500) return 240_000;
  return 290_000;
}

function workCapForArea(area: number): number {
  if (area <= 625) return 35_000_000;
  if (area <= 900) return 65_000_000;
  if (area <= 1600) return 140_000_000;
  if (area <= 2500) return 270_000_000;
  return 390_000_000;
}

class Solver {
  p: Puzzle;
  global: Budget;
  cap: number;
  workCap: number;

  calls = 0;
  work = 0;
  nodes = 0;
  attemptNodes = 0;
  variant = 0;

  // A failed charge may occur just below a numerical work cap,
  // when the next line costs more than the remaining allowance.
  budgetStopped = false;

  grid: Int8Array;
  trail: number[] = [];
  best: Int8Array;
  bestCount = 0;

  rowOf: Int16Array;
  colOf: Int16Array;
  lineCells: Int32Array[];
  unknown: Int16Array;
  lineCost: Int32Array;

  queue: Int16Array;
  queued: Uint8Array;
  qhead = 0;
  qtail = 0;
  qsize = 0;

  rowBuf: Int8Array;
  colBuf: Int8Array;

  // Reusable storage for trial A's trail delta.
  //
  // Trial B remains on the live trail while its intersection
  // with A is collected. This avoids copying either full grid.
  trialAIndices: Int32Array;
  trialAValues: Int8Array;

  // A sparse lookup table for the values decided by trial A.
  // Entries outside the captured A delta have value -1.
  trialAMap: Int8Array;

  // Reusable storage for trial B or the intersection delta.
  trialBIndices: Int32Array;
  trialBValues: Int8Array;

  constructor(p: Puzzle, global: Budget, cap: number, workCap: number) {
    this.p = p;
    this.global = global;
    this.cap = cap;
    this.workCap = workCap;

    const { W, H, area } = p;
    const L = H + W;

    this.grid = new Int8Array(area).fill(-1);
    this.best = this.grid.slice();

    this.rowOf = new Int16Array(area);
    this.colOf = new Int16Array(area);
    this.lineCells = [];
    this.unknown = new Int16Array(L);
    this.lineCost = new Int32Array(L);

    for (let r = 0; r < H; r++) {
      const cells = new Int32Array(W);

      for (let c = 0; c < W; c++) {
        const idx = r * W + c;
        cells[c] = idx;
        this.rowOf[idx] = r;
        this.colOf[idx] = H + c;
      }

      this.lineCells.push(cells);
      this.unknown[r] = W;
    }

    for (let c = 0; c < W; c++) {
      const cells = new Int32Array(H);

      for (let r = 0; r < H; r++) {
        cells[r] = r * W + c;
      }

      this.lineCells.push(cells);
      this.unknown[H + c] = H;
    }

    for (let l = 0; l < L; l++) {
      const n = this.lineCells[l].length;
      this.lineCost[l] = n * (p.clues[l].length + 2);
    }

    this.queue = new Int16Array(L + 1);
    this.queued = new Uint8Array(L);

    this.rowBuf = new Int8Array(W);
    this.colBuf = new Int8Array(H);

    this.trialAIndices = new Int32Array(area);
    this.trialAValues = new Int8Array(area);
    this.trialAMap = new Int8Array(area).fill(-1);

    this.trialBIndices = new Int32Array(area);
    this.trialBValues = new Int8Array(area);
  }

  snapshot(): number {
    return this.trail.length;
  }

  clearQueue(): void {
    this.queued.fill(0);
    this.qhead = 0;
    this.qtail = 0;
    this.qsize = 0;
  }

  enqueue(line: number): void {
    if (this.queued[line]) return;

    this.queued[line] = 1;
    this.queue[this.qtail] = line;

    if (++this.qtail === this.queue.length) {
      this.qtail = 0;
    }

    this.qsize++;
  }

  dequeue(): number {
    const line = this.queue[this.qhead];

    if (++this.qhead === this.queue.length) {
      this.qhead = 0;
    }

    this.qsize--;
    this.queued[line] = 0;

    return line;
  }

  setCell(idx: number, value: number, source = -1): boolean {
    const old = this.grid[idx];

    if (old !== -1) {
      return old === value;
    }

    this.grid[idx] = value;
    this.trail.push(idx);

    const r = this.rowOf[idx];
    const c = this.colOf[idx];

    this.unknown[r]--;
    this.unknown[c]--;

    if (r !== source) this.enqueue(r);
    if (c !== source) this.enqueue(c);

    return true;
  }

  restore(mark: number): void {
    this.clearQueue();

    while (this.trail.length > mark) {
      const idx = this.trail.pop()!;

      this.grid[idx] = -1;
      this.unknown[this.rowOf[idx]]++;
      this.unknown[this.colOf[idx]]++;
    }
  }

  saveBest(): void {
    if (this.trail.length > this.bestCount) {
      this.bestCount = this.trail.length;
      this.best.set(this.grid);
    }
  }

  exhausted(): boolean {
    return this.budgetStopped ||
      this.calls >= this.cap ||
      this.work >= this.workCap ||
      this.global.calls >= GLOBAL_CALL_CAP ||
      this.global.work >= GLOBAL_WORK_CAP ||
      this.nodes >= TOTAL_NODE_CAP;
  }

  charge(line: number, multiplier = 1): boolean {
    const cost = this.lineCost[line] * multiplier;

    if (this.calls + 1 > this.cap ||
        this.global.calls + 1 > GLOBAL_CALL_CAP ||
        this.work + cost > this.workCap ||
        this.global.work + cost > GLOBAL_WORK_CAP) {
      this.budgetStopped = true;
      return false;
    }

    this.calls++;
    this.global.calls++;

    this.work += cost;
    this.global.work += cost;

    return true;
  }

  readLine(line: number): Int8Array {
    const cells = this.lineCells[line];
    const buf = line < this.p.H ? this.rowBuf : this.colBuf;

    for (let i = 0; i < cells.length; i++) {
      buf[i] = this.grid[cells[i]];
    }

    return buf;
  }

  propagate(): number {
    while (this.qsize !== 0) {
      const line = this.dequeue();

      if (!this.charge(line)) {
        this.clearQueue();
        return ABORT;
      }

      const known = this.readLine(line);
      const result = deduceLine(this.p.clues[line], known, false);

      if (result.contra) {
        this.clearQueue();
        return CONTRA;
      }

      const cells = this.lineCells[line];
      const out = result.out;

      for (let i = 0; i < cells.length; i++) {
        if (known[i] === -1 && out[i] !== -1) {
          this.setCell(cells[i], out[i], line);
        }
      }
    }

    // Only completed, contradiction-free propagation contributes
    // to best-partial tracking.
    //
    // A single trial assumption can contribute a best partial grid,
    // but its cells never enter the parent without proof.
    this.saveBest();

    return OK;
  }

  // Capture indices and values before restoring the trial.
  // Every entry in this delta was unknown at the parent snapshot.
  captureDelta(
    mark: number,
    indices: Int32Array,
    values: Int8Array
  ): number {
    const count = this.trail.length - mark;

    for (let i = 0; i < count; i++) {
      const idx = this.trail[mark + i];
      indices[i] = idx;
      values[i] = this.grid[idx];
    }

    return count;
  }

  clearTrialAMap(count: number): void {
    for (let i = 0; i < count; i++) {
      this.trialAMap[this.trialAIndices[i]] = -1;
    }
  }

  // Apply a captured, proven delta to the restored parent.
  // setCell seeds only the affected rows and columns.
  applyDelta(
    indices: Int32Array,
    values: Int8Array,
    count: number
  ): void {
    for (let i = 0; i < count; i++) {
      this.setCell(indices[i], values[i]);
    }
  }

  // Full intersection probing.
  //
  // The parent is always at a propagation fixpoint when a trial
  // begins. Both trials therefore require only single-cell seeding.
  //
  // A completed full pass with no deductions is the sole normal
  // stopping condition. Budget exhaustion is the other stopping
  // condition and is distinguished through exhausted().
  probe(): ProbeResult {
    const initialStatus = this.propagate();

    if (initialStatus === CONTRA) return 'contradiction';
    if (initialStatus === ABORT) return 'stuck';

    if (this.trail.length === this.p.area) {
      return 'solved';
    }

    const area = this.p.area;
    const grid = this.grid;
    const trail = this.trail;

    const aIndices = this.trialAIndices;
    const aValues = this.trialAValues;
    const aMap = this.trialAMap;

    const bIndices = this.trialBIndices;
    const bValues = this.trialBValues;

    for (;;) {
      let changed = false;

      // Continue scanning after each deduction. Earlier cells are
      // revisited by the next full pass. This avoids repeated scans
      // of an unchanged prefix after every successful intersection.
      for (let idx = 0; idx < area; idx++) {
        if (grid[idx] !== -1) continue;
        if (this.exhausted()) return 'stuck';

        const mark = this.snapshot();

        // Trial A: filled.
        this.setCell(idx, 1);

        const statusA = this.propagate();

        if (statusA === ABORT) {
          this.restore(mark);
          return 'stuck';
        }

        if (statusA === OK && trail.length === area) {
          // A complete, validated satisfying assignment is itself
          // sufficient to finish the current search.
          //
          // Its assumption is retained solely as part of that
          // solution. It is never used as a forced parent deduction.
          return 'solved';
        }

        let countA = 0;

        if (statusA === OK) {
          countA = this.captureDelta(mark, aIndices, aValues);

          for (let i = 0; i < countA; i++) {
            aMap[aIndices[i]] = aValues[i];
          }
        }

        this.restore(mark);

        if (this.exhausted()) {
          this.clearTrialAMap(countA);
          return 'stuck';
        }

        // Trial B: empty. The restored parent has an empty queue.
        this.setCell(idx, 0);

        const statusB = this.propagate();

        if (statusB === ABORT) {
          this.restore(mark);
          this.clearTrialAMap(countA);
          return 'stuck';
        }

        if (statusA === CONTRA && statusB === CONTRA) {
          this.restore(mark);
          return 'contradiction';
        }

        let deductionCount = 0;

        if (statusA === CONTRA) {
          // Trial B is proven. Capture its entire successful delta.
          //
          // A solved B is also adopted through the normal proven
          // deduction path, followed by parent propagation.
          deductionCount = this.captureDelta(
            mark,
            bIndices,
            bValues
          );

          const solvedB = trail.length === area;

          this.restore(mark);
          this.applyDelta(bIndices, bValues, deductionCount);

          changed = true;

          const parentStatus = this.propagate();

          if (parentStatus === CONTRA) {
            return 'contradiction';
          }

          if (parentStatus === ABORT) {
            // When B was already fully validated, replaying its exact
            // delta produces the same complete satisfying grid.
            // The aborted redundant propagation cannot invalidate it.
            if (solvedB && trail.length === area) {
              return 'solved';
            }

            return 'stuck';
          }

          if (trail.length === area) return 'solved';

          continue;
        }

        if (statusB === CONTRA) {
          // Trial A is proven. Its captured delta is complete because
          // statusA was OK and the propagation queue had drained.
          this.restore(mark);
          this.clearTrialAMap(countA);

          this.applyDelta(aIndices, aValues, countA);

          changed = true;

          const parentStatus = this.propagate();

          if (parentStatus === CONTRA) {
            return 'contradiction';
          }

          if (parentStatus === ABORT) {
            return 'stuck';
          }

          if (trail.length === area) return 'solved';

          continue;
        }

        // Both trials succeeded.
        //
        // This includes a solved B when A only reached a partial
        // fixpoint. In that case B's complete assignment participates
        // in intersection exactly like any successful trial.
        //
        // Comparing the sparse trail deltas guarantees that each
        // collected cell was unknown in the parent and was explicitly
        // decided to the same value by both trials.
        //
        // The probe cell itself cannot appear in the intersection
        // because its values in A and B differ.
        const countB = trail.length - mark;

        if (countA <= countB) {
          // Inspect the smaller delta when A is smaller.
          for (let i = 0; i < countA; i++) {
            const cell = aIndices[i];
            const value = aValues[i];

            if (grid[cell] === value) {
              bIndices[deductionCount] = cell;
              bValues[deductionCount] = value;
              deductionCount++;
            }
          }
        } else {
          // Otherwise traverse B's live trail and look up A's value.
          for (let i = mark; i < trail.length; i++) {
            const cell = trail[i];
            const value = grid[cell];

            if (aMap[cell] === value) {
              bIndices[deductionCount] = cell;
              bValues[deductionCount] = value;
              deductionCount++;
            }
          }
        }

        this.restore(mark);
        this.clearTrialAMap(countA);

        if (deductionCount === 0) {
          continue;
        }

        this.applyDelta(bIndices, bValues, deductionCount);

        changed = true;

        // Every newly adopted cell enqueues its two incident lines.
        // Drain that queue before considering another trial.
        const parentStatus = this.propagate();

        if (parentStatus === CONTRA) {
          return 'contradiction';
        }

        if (parentStatus === ABORT) {
          return 'stuck';
        }

        if (trail.length === area) {
          return 'solved';
        }
      }

      if (!changed) return 'stuck';
      if (this.exhausted()) return 'stuck';
    }
  }

  // Select the first unknown cell of the line with the fewest
  // unknowns. Lines are stored with rows first and columns second.
  //
  // Attempt zero uses the reference solver's exact tie-breaking.
  // Later deterministic restart variants reverse equal-line order
  // or reverse the order of cells within the chosen line.
  branchCell(): number {
    let bestLine = -1;
    let bestUnknown = 32767;

    const reverseLines = this.variant === 2 || this.variant === 3;

    if (reverseLines) {
      for (let l = this.unknown.length - 1; l >= 0; l--) {
        const u = this.unknown[l];

        if (u > 0 && u < bestUnknown) {
          bestUnknown = u;
          bestLine = l;
        }
      }
    } else {
      for (let l = 0; l < this.unknown.length; l++) {
        const u = this.unknown[l];

        if (u > 0 && u < bestUnknown) {
          bestUnknown = u;
          bestLine = l;
        }
      }
    }

    if (bestLine < 0) {
      return -1;
    }

    const cells = this.lineCells[bestLine];

    if (this.variant === 3) {
      for (let i = cells.length - 1; i >= 0; i--) {
        const idx = cells[i];

        if (this.grid[idx] === -1) {
          return idx;
        }
      }
    } else {
      for (let i = 0; i < cells.length; i++) {
        const idx = cells[i];

        if (this.grid[idx] === -1) {
          return idx;
        }
      }
    }

    return this.grid.indexOf(-1);
  }

  search(depth: number): number {
    if (this.exhausted()) return ABORT;

    if (this.variant < MAX_RESTARTS &&
        this.attemptNodes >= RESTART_NODES) {
      return RESTART;
    }

    this.nodes++;
    this.attemptNodes++;

    // probe() first drains any pending parent propagation, then
    // performs full intersection passes at this search node.
    const probeStatus = this.probe();

    if (probeStatus === 'solved') return OK;
    if (probeStatus === 'contradiction') return CONTRA;
    if (this.exhausted()) return ABORT;

    const idx = this.branchCell();

    if (idx < 0) {
      return ABORT;
    }

    const mark = this.snapshot();

    // The primary attempt tries filled before empty.
    const first = this.variant === 1 || this.variant === 3 ? 0 : 1;

    for (let branch = 0; branch < 2; branch++) {
      const value = branch === 0 ? first : 1 - first;

      this.setCell(idx, value);

      // The child's probe drains this single-cell seed before
      // executing its own trials.
      const status = this.search(depth + 1);

      if (status === OK) {
        return OK;
      }

      this.restore(mark);

      if (status !== CONTRA) {
        return status;
      }
    }

    return CONTRA;
  }

  solve(): boolean {
    // Only the initial puzzle requires all lines to be enqueued.
    for (let l = 0; l < this.unknown.length; l++) {
      this.enqueue(l);
    }

    const rootStatus = this.propagate();

    if (rootStatus !== OK) return false;
    if (this.trail.length === this.p.area) return true;

    // Full probing is independent of restart branch ordering.
    // Run it once at the root and retain its proven deductions
    // across every deterministic search restart.
    if (this.exhausted()) return false;

    this.nodes++;
    this.attemptNodes++;

    const rootProbe = this.probe();

    if (rootProbe === 'solved') return true;
    if (rootProbe === 'contradiction') return false;
    if (this.exhausted()) return false;

    const root = this.snapshot();
    const rootIdx = this.branchCell();

    if (rootIdx < 0) return false;

    for (this.variant = 0; this.variant <= MAX_RESTARTS; this.variant++) {
      this.attemptNodes = 0;

      if (this.exhausted()) break;

      // The root was already fully probed. Start its DFS branches
      // directly to avoid repeating an expensive no-change pass.
      const idx = this.variant === 0 ? rootIdx : this.branchCell();

      if (idx < 0) return false;

      const first = this.variant === 1 || this.variant === 3 ? 0 : 1;

      let status = CONTRA;

      for (let branch = 0; branch < 2; branch++) {
        const value = branch === 0 ? first : 1 - first;

        this.setCell(idx, value);

        status = this.search(1);

        if (status === OK) {
          return this.trail.length === this.p.area;
        }

        this.restore(root);

        if (status !== CONTRA) {
          break;
        }
      }

      if (status !== RESTART || this.exhausted()) {
        break;
      }
    }

    return false;
  }
}

function render(grid: Int8Array, W: number, H: number): string {
  const lines: string[] = [];

  for (let r = 0; r < H; r++) {
    let s = '';

    for (let c = 0; c < W; c++) {
      s += grid[r * W + c] === 1 ? '#' : '.';
    }

    lines.push(s);
  }

  return lines.join('\n') + '\n';
}

function main(): void {
  const input = process.env.MAKEFUN_INPUT_DIR || '/input';
  const output = process.env.MAKEFUN_OUTPUT_DIR || '/output';

  const puzzles: Puzzle[] = [];

  for (let i = 1; i <= 10; i++) {
    const id = `i${String(i).padStart(3, '0')}`;
    puzzles.push(parsePuzzle(input, id));
  }

  puzzles.sort(
    (a, b) => a.area - b.area ||
      (a.id < b.id ? -1 : a.id > b.id ? 1 : 0)
  );

  // Create every required output before starting expensive search.
  // Each fallback is replaced by that puzzle's final best grid.
  for (const p of puzzles) {
    const dir = join(output, p.id);

    mkdirSync(dir, { recursive: true });

    writeFileSync(
      join(dir, 'solution.txt'),
      ('.'.repeat(p.W) + '\n').repeat(p.H)
    );
  }

  const global: Budget = { calls: 0, work: 0 };

  for (let i = 0; i < puzzles.length; i++) {
    const p = puzzles[i];
    const remaining = puzzles.length - i;

    const remainingCalls = Math.max(
      0,
      GLOBAL_CALL_CAP - global.calls
    );

    const remainingWork = Math.max(
      0,
      GLOBAL_WORK_CAP - global.work
    );

    // Retain vD's remaining-share formula. Small puzzles have
    // inexpensive area caps, allowing unused budget to carry
    // forward to the larger, probing-intensive puzzles.
    const cap = Math.min(
      capForArea(p.area),
      remainingCalls,
      Math.floor(remainingCalls / remaining * 1.5)
    );

    const workCap = Math.min(
      workCapForArea(p.area),
      remainingWork,
      Math.floor(remainingWork / remaining * 1.5)
    );

    const solver = new Solver(p, global, cap, workCap);
    const solved = solver.solve();

    const grid = solved ? solver.grid : solver.best;
    const dir = join(output, p.id);

    writeFileSync(
      join(dir, 'solution.txt'),
      render(grid, p.W, p.H)
    );
  }
}

main();
