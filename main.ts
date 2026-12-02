import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deduceLine, solveBig, verifyGrid } from './line.mjs';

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

const SMALL_CALL_CAP = 1_100_000;
const SMALL_WORK_CAP = 1_200_000_000;
const BIG_CALL_CAP = 4_800_000;
const BIG_WORK_CAP = 3_520_000_000;
const BIG_PUZZLE_WORK_CAP = 970_000_000;
const FALLBACK_CALL_CAP = 400_000;
const FALLBACK_WORK_CAP = 250_000_000;

// Both BP entry points draw from the same counted budget.
// The vJ wall time on practice and generated sets is unmeasured.
const OK = 1;
const CONTRA = 0;
const ABORT = -1;
const RESTART = -2;
const SOLVED = 2;
const TOTAL_NODE_CAP = 24_000;
const RESTART_NODES = 4_000;
const MAX_RESTARTS = 3;

function parsePuzzle(dir: string, id: string): Puzzle {
  const lines = readFileSync(join(dir, id, 'puzzle.txt'), 'utf8')
    .split(/\r?\n/)
    .map(s => s.trim())
    .filter(Boolean);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const clues: number[][] = [];
  for (let line = 0; line < H + W; line++) {
    clues.push(lines[line + 1].split(/\s+/).map(Number).filter(n => n > 0));
  }
  return { id, W, H, area: W * H, clues };
}

function smallCaps(area: number): [number, number] {
  if (area <= 625) return [45_000, 35_000_000];
  if (area <= 900) return [75_000, 65_000_000];
  if (area <= 1600) return [150_000, 140_000_000];
  return [240_000, 270_000_000];
}

class SmallSolver {
  p: Puzzle;
  global: Budget;
  cap: number;
  workCap: number;
  calls = 0;
  work = 0;
  nodes = 0;
  attemptNodes = 0;
  variant = 0;
  budgetStopped = false;

  grid: Int8Array;
  best: Int8Array;
  bestCount = 0;
  trail: number[] = [];
  rowOf: Int16Array;
  colOf: Int16Array;
  lineCells: Int32Array[] = [];
  unknown: Int16Array;
  lineCost: Int32Array;
  queue: Int16Array;
  queued: Uint8Array;
  qhead = 0;
  qtail = 0;
  qsize = 0;
  rowBuf: Int8Array;
  colBuf: Int8Array;
  aIndices: Int32Array;
  aValues: Int8Array;
  aMap: Int8Array;
  bIndices: Int32Array;
  bValues: Int8Array;

  constructor(p: Puzzle, global: Budget, cap: number, workCap: number) {
    this.p = p;
    this.global = global;
    this.cap = cap;
    this.workCap = workCap;
    const { W, H, area } = p;
    const lines = H + W;

    this.grid = new Int8Array(area).fill(-1);
    this.best = this.grid.slice();
    this.rowOf = new Int16Array(area);
    this.colOf = new Int16Array(area);
    this.unknown = new Int16Array(lines);
    this.lineCost = new Int32Array(lines);
    this.queue = new Int16Array(lines + 1);
    this.queued = new Uint8Array(lines);
    this.rowBuf = new Int8Array(W);
    this.colBuf = new Int8Array(H);
    this.aIndices = new Int32Array(area);
    this.aValues = new Int8Array(area);
    this.aMap = new Int8Array(area).fill(-1);
    this.bIndices = new Int32Array(area);
    this.bValues = new Int8Array(area);

    for (let r = 0; r < H; r++) {
      const cells = new Int32Array(W);
      for (let c = 0; c < W; c++) {
        const index = r * W + c;
        cells[c] = index;
        this.rowOf[index] = r;
        this.colOf[index] = H + c;
      }
      this.lineCells.push(cells);
      this.unknown[r] = W;
    }
    for (let c = 0; c < W; c++) {
      const cells = new Int32Array(H);
      for (let r = 0; r < H; r++) cells[r] = r * W + c;
      this.lineCells.push(cells);
      this.unknown[H + c] = H;
    }
    for (let line = 0; line < lines; line++) {
      this.lineCost[line] = this.lineCells[line].length * (p.clues[line].length + 2);
    }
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
    if (++this.qtail === this.queue.length) this.qtail = 0;
    this.qsize++;
  }

  dequeue(): number {
    const line = this.queue[this.qhead];
    if (++this.qhead === this.queue.length) this.qhead = 0;
    this.qsize--;
    this.queued[line] = 0;
    return line;
  }

  setCell(index: number, value: number, source = -1): void {
    if (this.grid[index] !== -1) return;
    this.grid[index] = value;
    this.trail.push(index);
    const row = this.rowOf[index];
    const col = this.colOf[index];
    this.unknown[row]--;
    this.unknown[col]--;
    if (row !== source) this.enqueue(row);
    if (col !== source) this.enqueue(col);
  }

  restore(mark: number): void {
    this.clearQueue();
    while (this.trail.length > mark) {
      const index = this.trail.pop()!;
      this.grid[index] = -1;
      this.unknown[this.rowOf[index]]++;
      this.unknown[this.colOf[index]]++;
    }
  }

  exhausted(): boolean {
    return this.budgetStopped ||
      this.calls >= this.cap ||
      this.work >= this.workCap ||
      this.global.calls >= SMALL_CALL_CAP ||
      this.global.work >= SMALL_WORK_CAP ||
      this.nodes >= TOTAL_NODE_CAP;
  }

  charge(line: number): boolean {
    const cost = this.lineCost[line];
    if (this.calls + 1 > this.cap ||
        this.global.calls + 1 > SMALL_CALL_CAP ||
        this.work + cost > this.workCap ||
        this.global.work + cost > SMALL_WORK_CAP) {
      this.budgetStopped = true;
      return false;
    }
    this.calls++;
    this.global.calls++;
    this.work += cost;
    this.global.work += cost;
    return true;
  }

  propagate(): number {
    while (this.qsize !== 0) {
      const line = this.dequeue();
      if (!this.charge(line)) {
        this.clearQueue();
        return ABORT;
      }
      const cells = this.lineCells[line];
      const known = line < this.p.H ? this.rowBuf : this.colBuf;
      for (let i = 0; i < cells.length; i++) known[i] = this.grid[cells[i]];
      const result = deduceLine(this.p.clues[line], known, false);
      if (result.contra) {
        this.clearQueue();
        return CONTRA;
      }
      for (let i = 0; i < cells.length; i++) {
        if (known[i] === -1 && result.out[i] !== -1) {
          this.setCell(cells[i], result.out[i], line);
        }
      }
    }
    if (this.trail.length > this.bestCount) {
      this.bestCount = this.trail.length;
      this.best.set(this.grid);
    }
    return OK;
  }

  capture(mark: number, indices: Int32Array, values: Int8Array): number {
    const count = this.trail.length - mark;
    for (let i = 0; i < count; i++) {
      const index = this.trail[mark + i];
      indices[i] = index;
      values[i] = this.grid[index];
    }
    return count;
  }

  clearAMap(count: number): void {
    for (let i = 0; i < count; i++) this.aMap[this.aIndices[i]] = -1;
  }

  apply(indices: Int32Array, values: Int8Array, count: number): void {
    for (let i = 0; i < count; i++) this.setCell(indices[i], values[i]);
  }

  probe(): number {
    const initial = this.propagate();
    if (initial !== OK) return initial;
    if (this.trail.length === this.p.area) return SOLVED;

    const { grid, trail, aIndices, aValues, aMap, bIndices, bValues } = this;
    const area = this.p.area;
    for (;;) {
      let changed = false;
      for (let index = 0; index < area; index++) {
        if (grid[index] !== -1) continue;
        if (this.exhausted()) return ABORT;
        const mark = trail.length;

        this.setCell(index, 1);
        const a = this.propagate();
        if (a === ABORT) {
          this.restore(mark);
          return ABORT;
        }
        if (a === OK && trail.length === area) return SOLVED;

        let countA = 0;
        if (a === OK) {
          countA = this.capture(mark, aIndices, aValues);
          for (let i = 0; i < countA; i++) aMap[aIndices[i]] = aValues[i];
        }
        this.restore(mark);
        if (this.exhausted()) {
          this.clearAMap(countA);
          return ABORT;
        }

        this.setCell(index, 0);
        const b = this.propagate();
        if (b === ABORT) {
          this.restore(mark);
          this.clearAMap(countA);
          return ABORT;
        }
        if (a === CONTRA && b === CONTRA) {
          this.restore(mark);
          return CONTRA;
        }

        let solvedB = false;
        if (a === CONTRA) {
          const countB = this.capture(mark, bIndices, bValues);
          solvedB = trail.length === area;
          this.restore(mark);
          this.apply(bIndices, bValues, countB);
        } else if (b === CONTRA) {
          this.restore(mark);
          this.clearAMap(countA);
          this.apply(aIndices, aValues, countA);
        } else {
          let count = 0;
          if (countA <= trail.length - mark) {
            for (let i = 0; i < countA; i++) {
              const cell = aIndices[i];
              const value = aValues[i];
              if (grid[cell] === value) {
                bIndices[count] = cell;
                bValues[count++] = value;
              }
            }
          } else {
            for (let i = mark; i < trail.length; i++) {
              const cell = trail[i];
              const value = grid[cell];
              if (aMap[cell] === value) {
                bIndices[count] = cell;
                bValues[count++] = value;
              }
            }
          }
          this.restore(mark);
          this.clearAMap(countA);
          if (count === 0) continue;
          this.apply(bIndices, bValues, count);
        }

        changed = true;
        const parent = this.propagate();
        if (parent === CONTRA) return CONTRA;
        if (parent === ABORT) return solvedB && trail.length === area ? SOLVED : ABORT;
        if (trail.length === area) return SOLVED;
      }
      if (!changed) return OK;
      if (this.exhausted()) return ABORT;
    }
  }

  branchCell(): number {
    let bestLine = -1;
    let bestUnknown = 32767;
    const reverse = this.variant >= 2;
    const lines = this.unknown.length;
    for (let i = 0; i < lines; i++) {
      const line = reverse ? lines - 1 - i : i;
      const count = this.unknown[line];
      if (count > 0 && count < bestUnknown) {
        bestUnknown = count;
        bestLine = line;
      }
    }
    if (bestLine < 0) return -1;
    const cells = this.lineCells[bestLine];
    for (let i = 0; i < cells.length; i++) {
      const index = cells[this.variant === 3 ? cells.length - 1 - i : i];
      if (this.grid[index] === -1) return index;
    }
    return this.grid.indexOf(-1);
  }

  branches(index: number): number {
    const mark = this.trail.length;
    const first = this.variant === 1 || this.variant === 3 ? 0 : 1;
    for (let branch = 0; branch < 2; branch++) {
      this.setCell(index, first ^ branch);
      const status = this.search();
      if (status === SOLVED) return SOLVED;
      this.restore(mark);
      if (status !== CONTRA) return status;
    }
    return CONTRA;
  }

  search(): number {
    if (this.exhausted()) return ABORT;
    if (this.variant < MAX_RESTARTS && this.attemptNodes >= RESTART_NODES) return RESTART;
    this.nodes++;
    this.attemptNodes++;
    const status = this.probe();
    if (status !== OK) return status;
    if (this.exhausted()) return ABORT;
    const index = this.branchCell();
    return index < 0 ? ABORT : this.branches(index);
  }

  solve(): boolean {
    for (let line = 0; line < this.unknown.length; line++) this.enqueue(line);
    if (this.propagate() !== OK) return false;
    if (this.trail.length === this.p.area) return true;
    if (this.exhausted()) return false;

    this.nodes++;
    this.attemptNodes++;
    const status = this.probe();
    if (status === SOLVED) return true;
    if (status !== OK || this.exhausted()) return false;
    const rootIndex = this.branchCell();
    if (rootIndex < 0) return false;

    for (this.variant = 0; this.variant <= MAX_RESTARTS; this.variant++) {
      this.attemptNodes = 0;
      if (this.exhausted()) break;
      const index = this.variant === 0 ? rootIndex : this.branchCell();
      if (index < 0) return false;
      const branch = this.branches(index);
      if (branch === SOLVED) return this.trail.length === this.p.area;
      if (branch !== RESTART || this.exhausted()) break;
    }
    return false;
  }
}

function render(grid: Int8Array, W: number, H: number): string {
  const rows: string[] = [];
  for (let r = 0; r < H; r++) {
    let row = '';
    for (let c = 0; c < W; c++) row += grid[r * W + c] === 1 ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

function main(): void {
  const input = process.env.MAKEFUN_INPUT_DIR || '/input';
  const output = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const debug = process.env.NONO_DEBUG !== undefined;
  const puzzles: Puzzle[] = [];
  for (let i = 1; i <= 10; i++) {
    puzzles.push(parsePuzzle(input, `i${String(i).padStart(3, '0')}`));
  }
  puzzles.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : Number(a.id > b.id)));

  for (const p of puzzles) {
    const dir = join(output, p.id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'solution.txt'), ('.'.repeat(p.W) + '\n').repeat(p.H));
  }

  const small: Budget = { calls: 0, work: 0 };
  const bigBudget: Budget = { calls: 0, work: 0 };

  for (let i = 0; i < puzzles.length; i++) {
    const p = puzzles[i];
    const remaining = puzzles.length - i;
    let grid: Int8Array;
    let calls: number;
    let nodes: number;
    let decided: number;
    let big = '-';
    let sweeps = 0;
    let fixedByBP = 0;
    let fixedByProp = 0;
    let backtracks = 0;
    let fb = 0;
    let bpTry = 0;

    if (p.area <= 2500) {
      const [areaCalls, areaWork] = smallCaps(p.area);
      const callsLeft = Math.max(0, SMALL_CALL_CAP - small.calls);
      const workLeft = Math.max(0, SMALL_WORK_CAP - small.work);
      const solver = new SmallSolver(
        p, small,
        Math.min(areaCalls, callsLeft, Math.floor(callsLeft * 1.5 / remaining)),
        Math.min(areaWork, workLeft, Math.floor(workLeft * 1.5 / remaining))
      );
      const solved = solver.solve() && verifyGrid(p, solver.grid);
      grid = solved ? solver.grid : solver.best;
      calls = solver.calls;
      nodes = solver.nodes;
      decided = solver.bestCount;

      if (!solved && p.area > 1400 && !verifyGrid(p, grid)) {
        const fallbackCalls = Math.min(
          FALLBACK_CALL_CAP, Math.floor((BIG_CALL_CAP - bigBudget.calls) / remaining)
        );
        const fallbackWork = Math.min(
          FALLBACK_WORK_CAP, Math.floor((BIG_WORK_CAP - bigBudget.work) / remaining)
        );
        if (fallbackCalls > 0 && fallbackWork > 0) {
          const result = solveBig(p, fallbackCalls, fallbackWork);
          bigBudget.calls += result.calls;
          bigBudget.work += result.work;
          calls += result.calls;
          nodes += result.nodes;
          ({ sweeps, fixedByBP, fixedByProp, backtracks, bpTry } = result);
          fb = 1;
          big = `fallback:${result.debug}`;
          if (verifyGrid(p, result.grid)) grid = result.grid;
        }
      }
    } else {
      const callsLeft = BIG_CALL_CAP - bigBudget.calls;
      const workLeft = BIG_WORK_CAP - bigBudget.work;
      const result = solveBig(
        p,
        Math.min(callsLeft, Math.floor(callsLeft * 1.08 / remaining), 1_250_000),
        Math.min(workLeft, Math.floor(workLeft * 1.08 / remaining), BIG_PUZZLE_WORK_CAP)
      );
      ({ grid, calls, nodes, decided, sweeps, fixedByBP, fixedByProp, backtracks, bpTry, debug: big } = result);
      bigBudget.calls += calls;
      bigBudget.work += result.work;
    }

    const solved = verifyGrid(p, grid);
    if (solved) decided = p.area;
    writeFileSync(join(output, p.id, 'solution.txt'), render(grid, p.W, p.H));
    if (debug) {
      console.error(
        `${p.id} calls=${calls} nodes=${nodes} solved=${solved} decided=${decided}/${p.area}` +
        ` sweeps=${sweeps} fixedByBP=${fixedByBP} fixedByProp=${fixedByProp}` +
        ` backtracks=${backtracks} big=${big} fb=${fb} bpTry=${bpTry}`
      );
    }
  }
}

main();
