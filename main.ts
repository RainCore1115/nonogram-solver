import { readFileSync, readdirSync, writeFileSync, mkdirSync, existsSync } from 'fs';
import { join } from 'path';
import { deduceLine } from './line.mjs';

interface Puzzle {
  id: string;
  W: number;
  H: number;
  rowClues: number[][];
  colClues: number[][];
  area: number;
}

function parsePuzzle(dir: string, id: string): Puzzle {
  const text = readFileSync(join(dir, 'puzzle.txt'), 'utf8');
  const lines = text.split(/\r?\n/);
  let li = 0;
  while (li < lines.length && lines[li].trim() === '') li++;
  const [W, H] = lines[li].trim().split(/\s+/).map(Number);
  li++;
  const rowClues: number[][] = [];
  for (let r = 0; r < H; r++) {
    while (li < lines.length && lines[li].trim() === '') li++;
    const parts = lines[li].trim().split(/\s+/).filter((s) => s.length > 0);
    li++;
    const arr = parts.map(Number).filter((x) => x > 0);
    rowClues.push(arr);
  }
  const colClues: number[][] = [];
  for (let c = 0; c < W; c++) {
    while (li < lines.length && lines[li].trim() === '') li++;
    const parts = lines[li].trim().split(/\s+/).filter((s) => s.length > 0);
    li++;
    const arr = parts.map(Number).filter((x) => x > 0);
    colClues.push(arr);
  }
  return { id, W, H, rowClues, colClues, area: W * H };
}

type Grid = Int8Array[];

interface Counter {
  calls: number;
  cap: number;
  globalCalls: number;
  globalCap: number;
}

class BudgetError extends Error {
  constructor() {
    super('budget');
  }
}

function cloneGrid(g: Grid): Grid {
  const out: Grid = new Array(g.length);
  for (let r = 0; r < g.length; r++) out[r] = g[r].slice();
  return out;
}

function propagate(
  grid: Grid,
  W: number,
  H: number,
  rowClues: number[][],
  colClues: number[][],
  counter: Counter
): boolean {
  const rowQueue: number[] = [];
  const colQueue: number[] = [];
  const inRowQ = new Uint8Array(H);
  const inColQ = new Uint8Array(W);
  for (let r = 0; r < H; r++) { rowQueue.push(r); inRowQ[r] = 1; }
  for (let c = 0; c < W; c++) { colQueue.push(c); inColQ[c] = 1; }

  const rowBuf = new Int8Array(W);
  const colBuf = new Int8Array(H);

  let rHead = 0;
  let cHead = 0;

  while (rHead < rowQueue.length || cHead < colQueue.length) {
    if (rHead < rowQueue.length) {
      const r = rowQueue[rHead++];
      inRowQ[r] = 0;
      const row = grid[r];
      for (let c = 0; c < W; c++) rowBuf[c] = row[c];
      counter.calls++;
      counter.globalCalls++;
      if (counter.calls > counter.cap || counter.globalCalls > counter.globalCap) throw new BudgetError();
      const res = deduceLine(rowClues[r], rowBuf);
      if (res.contra) return false;
      for (let c = 0; c < W; c++) {
        if (row[c] === -1 && res.out[c] !== -1) {
          row[c] = res.out[c];
          if (!inColQ[c]) { colQueue.push(c); inColQ[c] = 1; }
        }
      }
    } else {
      const c = colQueue[cHead++];
      inColQ[c] = 0;
      for (let r = 0; r < H; r++) colBuf[r] = grid[r][c];
      counter.calls++;
      counter.globalCalls++;
      if (counter.calls > counter.cap || counter.globalCalls > counter.globalCap) throw new BudgetError();
      const res = deduceLine(colClues[c], colBuf);
      if (res.contra) return false;
      for (let r = 0; r < H; r++) {
        if (grid[r][c] === -1 && res.out[r] !== -1) {
          grid[r][c] = res.out[r];
          if (!inRowQ[r]) { rowQueue.push(r); inRowQ[r] = 1; }
        }
      }
    }
  }
  return true;
}

function isSolved(grid: Grid, W: number, H: number): boolean {
  for (let r = 0; r < H; r++) {
    const row = grid[r];
    for (let c = 0; c < W; c++) if (row[c] === -1) return false;
  }
  return true;
}

// Find line with fewest unknowns in [1,14]. Returns null if none.
function findBestLine(
  grid: Grid,
  W: number,
  H: number
): { isRow: boolean; index: number; unknown: number[] } | null {
  let best: { isRow: boolean; index: number; unknown: number[] } | null = null;
  for (let r = 0; r < H; r++) {
    const row = grid[r];
    const unk: number[] = [];
    for (let c = 0; c < W; c++) if (row[c] === -1) unk.push(c);
    const n = unk.length;
    if (n < 1 || n > 14) continue;
    if (best === null || n < best.unknown.length) {
      best = { isRow: true, index: r, unknown: unk };
      if (n === 1) return best;
    }
  }
  for (let c = 0; c < W; c++) {
    const unk: number[] = [];
    for (let r = 0; r < H; r++) if (grid[r][c] === -1) unk.push(r);
    const n = unk.length;
    if (n < 1 || n > 14) continue;
    if (best === null || n < best.unknown.length) {
      best = { isRow: false, index: c, unknown: unk };
      if (n === 1) return best;
    }
  }
  return best;
}

// Returns true if progress was made (grid mutated), false if no progress.
function probeRound(
  grid: Grid,
  W: number,
  H: number,
  rowClues: number[][],
  colClues: number[][],
  counter: Counter
): boolean {
  const line = findBestLine(grid, W, H);
  if (line === null) return false;
  const { isRow, index, unknown } = line;

  for (const cell of unknown) {
    // Try value 1
    {
      const g1 = cloneGrid(grid);
      if (isRow) g1[index][cell] = 1;
      else g1[cell][index] = 1;
      let ok: boolean;
      try {
        ok = propagate(g1, W, H, rowClues, colClues, counter);
      } catch (e) {
        if (e instanceof BudgetError) throw e;
        throw e;
      }
      if (!ok) {
        // cell must be 0
        if (isRow) grid[index][cell] = 0;
        else grid[cell][index] = 0;
        if (!propagate(grid, W, H, rowClues, colClues, counter)) {
          // shouldn't happen; treat as progress anyway
        }
        return true;
      }
    }
    // Try value 0
    {
      const g0 = cloneGrid(grid);
      if (isRow) g0[index][cell] = 0;
      else g0[cell][index] = 0;
      const ok = propagate(g0, W, H, rowClues, colClues, counter);
      if (!ok) {
        // cell must be 1
        if (isRow) grid[index][cell] = 1;
        else grid[cell][index] = 1;
        if (!propagate(grid, W, H, rowClues, colClues, counter)) {
          // shouldn't happen
        }
        return true;
      }
    }
  }
  return false;
}

function search(
  grid: Grid,
  depth: number,
  W: number,
  H: number,
  rowClues: number[][],
  colClues: number[][],
  counter: Counter
): Grid | null {
  if (!propagate(grid, W, H, rowClues, colClues, counter)) return null;
  if (isSolved(grid, W, H)) return grid;

  // Probe loop
  for (;;) {
    const progress = probeRound(grid, W, H, rowClues, colClues, counter);
    if (!progress) break;
    if (isSolved(grid, W, H)) return grid;
    // After progress, need to re-propagate to check contradiction
    if (!propagate(grid, W, H, rowClues, colClues, counter)) return null;
    if (isSolved(grid, W, H)) return grid;
  }

  // Branch on first unknown cell of most-constrained line
  const line = findBestLine(grid, W, H);
  if (line === null) {
    // No line with 1..14 unknowns; find any unknown cell
    let found = false;
    let br = -1, bc = -1;
    for (let r = 0; r < H && !found; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r][c] === -1) { br = r; bc = c; found = true; break; }
      }
    }
    if (!found) return grid;
    const g1 = cloneGrid(grid);
    g1[br][bc] = 1;
    const res1 = search(g1, depth + 1, W, H, rowClues, colClues, counter);
    if (res1 !== null) return res1;
    const g0 = cloneGrid(grid);
    g0[br][bc] = 0;
    return search(g0, depth + 1, W, H, rowClues, colClues, counter);
  }

  const { isRow, index, unknown } = line;
  const cell = unknown[0];

  const g1 = cloneGrid(grid);
  if (isRow) g1[index][cell] = 1;
  else g1[cell][index] = 1;
  const res1 = search(g1, depth + 1, W, H, rowClues, colClues, counter);
  if (res1 !== null) return res1;

  const g0 = cloneGrid(grid);
  if (isRow) g0[index][cell] = 0;
  else g0[cell][index] = 0;
  return search(g0, depth + 1, W, H, rowClues, colClues, counter);
}

function render(grid: Grid, W: number, H: number): string {
  const lines: string[] = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r][c] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

function capForArea(area: number): number {
  if (area <= 800) return 60000;
  if (area <= 2000) return 220000;
  return 320000;
}

const GLOBAL_CAP = 800000;

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const entries = readdirSync(inputDir, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();

  const puzzles: Puzzle[] = [];
  for (const id of entries) {
    try {
      puzzles.push(parsePuzzle(join(inputDir, id), id));
    } catch (e) {
      // skip unparseable
    }
  }
  puzzles.sort((a, b) => a.area - b.area);

  let globalCalls = 0;

  for (const p of puzzles) {
    const { W, H, rowClues, colClues } = p;
    const grid: Grid = [];
    for (let r = 0; r < H; r++) grid.push(new Int8Array(W).fill(-1));

    const counter: Counter = {
      calls: 0,
      cap: capForArea(p.area),
      globalCalls,
      globalCap: GLOBAL_CAP,
    };

    let result: Grid | null = null;
    let bestPartial: Grid = grid;

    try {
      // Root propagation
      if (propagate(grid, W, H, rowClues, colClues, counter)) {
        if (isSolved(grid, W, H)) {
          result = grid;
        } else {
          bestPartial = cloneGrid(grid);
          result = search(grid, 0, W, H, rowClues, colClues, counter);
          if (result === null) result = bestPartial;
        }
      } else {
        result = null;
      }
    } catch (e) {
      if (e instanceof BudgetError) {
        result = bestPartial;
      } else {
        throw e;
      }
    }

    globalCalls = counter.globalCalls;

    const outDir = join(outputDir, p.id);
    if (!existsSync(outDir)) mkdirSync(outDir, { recursive: true });
    let text: string;
    if (result === null) {
      const g: Grid = [];
      for (let r = 0; r < H; r++) g.push(new Int8Array(W).fill(0));
      text = render(g, W, H);
    } else {
      text = render(result, W, H);
    }
    writeFileSync(join(outDir, 'solution.txt'), text);
  }
}

main();
