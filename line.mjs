const MAX_N = 70;
const STRIDE = MAX_N + 1;
const TABLE_SIZE = STRIDE * STRIDE;

const F = new Uint8Array(TABLE_SIZE);
const reachable = new Uint8Array(TABLE_SIZE);
const emptyPref = new Int16Array(STRIDE);
const filledPref = new Int16Array(STRIDE);
const coverage = new Int16Array(MAX_N + 2);
const canEmpty = new Uint8Array(MAX_N);
const need = new Int16Array(STRIDE);
const scratchOut = new Int8Array(MAX_N);
const outputViews = Array.from({ length: STRIDE }, (_, n) => scratchOut.subarray(0, n));
const sharedResult = { contra: false, out: outputViews[0] };

function prepareBounds(blocks, known) {
  emptyPref[0] = 0;
  filledPref[0] = 0;
  for (let i = 0; i < known.length; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === 0 ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === 1 ? 1 : 0);
  }

  const k = blocks.length;
  need[k] = 0;
  for (let j = k - 1; j >= 0; j--) {
    need[j] = blocks[j] + need[j + 1] + (j + 1 < k ? 1 : 0);
  }
}

function prepare(blocks, known, cap) {
  const n = known.length;
  const k = blocks.length;
  prepareBounds(blocks, known);
  if (need[0] > n) return 0;

  const base = k * STRIDE;
  const totalFilled = filledPref[n];
  for (let i = 0; i <= n; i++) {
    F[base + i] = filledPref[i] === totalFilled ? 1 : 0;
  }

  for (let j = k - 1; j >= 0; j--) {
    const row = j * STRIDE;
    const next = row + STRIDE;
    const len = blocks[j];
    const last = j + 1 === k;
    const maxStart = n - need[j];

    F.fill(0, row + maxStart + 1, row + n + 1);
    for (let i = maxStart; i >= 0; i--) {
      let count = known[i] !== 1 ? F[row + i + 1] : 0;
      if (count < cap) {
        const e = i + len;
        if (emptyPref[e] === emptyPref[i]) {
          if (last) {
            count += F[next + e];
          } else if (known[e] !== 1) {
            count += F[next + e + 1];
          }
        }
      }
      F[row + i] = count >= cap ? cap : count;
    }
  }
  return F[0];
}

function result(known, contra, copy) {
  const out = outputViews[known.length];
  if (copy) return { contra, out: out.slice() };
  sharedResult.contra = contra;
  sharedResult.out = out;
  return sharedResult;
}

export function deduceLine(blocks, known, copy = true) {
  const n = known.length;
  const k = blocks.length;
  scratchOut.set(known);

  let unknownCount = 0;
  for (let i = 0; i < n; i++) {
    if (known[i] === -1) unknownCount++;
  }

  if (unknownCount === 0) {
    let j = 0;
    let run = 0;
    for (let i = 0; i <= n; i++) {
      if (i < n && known[i] === 1) {
        run++;
      } else if (run !== 0) {
        if (j >= k || run !== blocks[j]) return result(known, true, copy);
        j++;
        run = 0;
      }
    }
    return result(known, j !== k, copy);
  }

  if (k === 0) {
    for (let i = 0; i < n; i++) {
      if (known[i] === 1) return result(known, true, copy);
      scratchOut[i] = 0;
    }
    return result(known, false, copy);
  }

  let required = 0;
  let filled = 0;
  for (let j = 0; j < k; j++) required += blocks[j];
  for (let i = 0; i < n; i++) {
    if (known[i] === 1) filled++;
  }
  if (filled > required || filled + unknownCount < required) {
    return result(known, true, copy);
  }

  if (filled === required || filled + unknownCount === required) {
    const force = filled === required ? 0 : 1;
    let j = 0;
    let run = 0;
    for (let i = 0; i <= n; i++) {
      let value = 0;
      if (i < n) {
        value = known[i] === -1 ? force : known[i];
        scratchOut[i] = value;
      }
      if (value === 1) {
        run++;
      } else if (run !== 0) {
        if (j >= k || run !== blocks[j]) return result(known, true, copy);
        j++;
        run = 0;
      }
    }
    return result(known, j !== k, copy);
  }

  if (prepare(blocks, known, 1) === 0) return result(known, true, copy);
  reachable.fill(0, 0, (k + 1) * STRIDE);
  coverage.fill(0, 0, n + 1);
  canEmpty.fill(0, 0, n);
  reachable[0] = 1;

  for (let j = 0; j < k; j++) {
    const row = j * STRIDE;
    const next = row + STRIDE;
    const len = blocks[j];
    const last = j + 1 === k;
    const maxStart = n - need[j];

    for (let i = 0; i <= maxStart; i++) {
      if (!reachable[row + i]) continue;
      if (known[i] !== 1 && F[row + i + 1]) {
        canEmpty[i] = 1;
        reachable[row + i + 1] = 1;
      }
      const e = i + len;
      if (emptyPref[e] !== emptyPref[i]) continue;

      if (last) {
        if (!F[next + e]) continue;
        reachable[next + e] = 1;
      } else {
        if (known[e] === 1 || !F[next + e + 1]) continue;
        canEmpty[e] = 1;
        reachable[next + e + 1] = 1;
      }
      coverage[i]++;
      coverage[e]--;
    }
  }

  const base = k * STRIDE;
  for (let i = 0; i <= n; i++) {
    if (reachable[base + i]) {
      canEmpty.fill(1, i, n);
      break;
    }
  }

  let active = 0;
  for (let i = 0; i < n; i++) {
    active += coverage[i];
    if (known[i] !== -1) continue;
    if (active === 0) scratchOut[i] = 0;
    else if (!canEmpty[i]) scratchOut[i] = 1;
  }
  return result(known, false, copy);
}

export function countPlacements(blocks, known, cap = 33) {
  cap = Math.max(1, Math.min(255, Math.floor(cap)));
  return prepare(blocks, known, cap);
}

export function enumeratePlacements(blocks, known, limit = 32) {
  const n = known.length;
  const k = blocks.length;
  const placements = [];
  if (limit <= 0 || prepare(blocks, known, 1) === 0) return placements;
  const pattern = new Int8Array(n);

  function visit(j, i) {
    if (placements.length >= limit) return;
    if (j === k) {
      placements.push(pattern.slice());
      return;
    }

    const row = j * STRIDE;
    const next = row + STRIDE;
    const len = blocks[j];
    const last = j + 1 === k;
    if (i > n - need[j] || !F[row + i]) return;

    const e = i + len;
    if (emptyPref[e] === emptyPref[i]) {
      const after = last ? e : e + 1;
      if (F[next + after] && (last || known[e] !== 1)) {
        pattern.fill(1, i, e);
        visit(j + 1, after);
        pattern.fill(0, i, e);
      }
    }
    if (placements.length < limit && known[i] !== 1 && F[row + i + 1]) {
      visit(j, i + 1);
    }
  }

  visit(0, 0);
  return placements;
}

export function verifyGrid(p, grid) {
  for (let line = 0; line < p.H + p.W; line++) {
    const row = line < p.H;
    const count = row ? p.W : p.H;
    const first = row ? line * p.W : line - p.H;
    const step = row ? 1 : p.W;
    const blocks = p.clues[line];
    let run = 0;
    let j = 0;
    for (let i = 0; i <= count; i++) {
      const value = i === count ? 0 : grid[first + i * step];
      if (value === 1) {
        run++;
      } else if (run !== 0) {
        if (blocks[j++] !== run) return false;
        run = 0;
      }
    }
    if (j !== blocks.length) return false;
  }
  return true;
}

function makeAutomaton(blocks) {
  const minimum = blocks.reduce((sum, block) => sum + block, 0) +
    Math.max(0, blocks.length - 1);
  if (minimum >= 64) return null;
  const loop = new Int32Array(2);
  const zero = new Int32Array(2);
  const one = new Int32Array(2);
  let state = 0;
  for (let j = 0; j < blocks.length; j++) {
    loop[state >>> 5] |= 1 << (state & 31);
    for (let k = 0; k < blocks[j]; k++, state++) {
      one[state >>> 5] |= 1 << (state & 31);
    }
    if (j + 1 < blocks.length) {
      zero[state >>> 5] |= 1 << (state & 31);
      state++;
    }
  }
  loop[state >>> 5] |= 1 << (state & 31);
  return {
    l0: loop[0], l1: loop[1], z0: zero[0], z1: zero[1],
    o0: one[0], o1: one[1],
    accept0: state < 32 ? 1 << state : 0,
    accept1: state >= 32 ? 1 << (state & 31) : 0
  };
}

function automatonDeduce(a, n, masks, offset, out, left0, left1) {
  const { l0, l1, z0, z1, o0, o1, accept0, accept1 } = a;
  let s0 = 1;
  let s1 = 0;
  let zeros = 0;
  let ones = 0;

  for (let i = 0; i < n; i++) {
    if ((i & 31) === 0) {
      zeros = masks[offset + (i >>> 5)];
      ones = masks[offset + 3 + (i >>> 5)];
    }
    left0[i] = s0;
    left1[i] = s1;
    let e0 = 0;
    let e1 = 0;
    let stay0 = 0;
    let stay1 = 0;
    if (!(ones & 1)) {
      e0 = s0 & z0;
      e1 = s1 & z1;
      stay0 = s0 & l0;
      stay1 = s1 & l1;
    }
    if (!(zeros & 1)) {
      e0 |= s0 & o0;
      e1 |= s1 & o1;
    }
    s0 = stay0 | (e0 << 1);
    s1 = stay1 | (e1 << 1) | (e0 >>> 31);
    if ((s0 | s1) === 0) return false;
    zeros >>>= 1;
    ones >>>= 1;
  }
  if (((s0 & accept0) | (s1 & accept1)) === 0) return false;

  out.fill(0);
  s0 = accept0;
  s1 = accept1;
  let word = -1;
  for (let i = n - 1; i >= 0; i--) {
    const nextWord = i >>> 5;
    if (nextWord !== word) {
      word = nextWord;
      zeros = masks[offset + word];
      ones = masks[offset + 3 + word];
    }
    const bit = 1 << (i & 31);
    const down0 = (s0 >>> 1) | (s1 << 31);
    const down1 = s1 >>> 1;
    if (zeros & bit) {
      s0 = (s0 & l0) | (down0 & z0);
      s1 = (s1 & l1) | (down1 & z1);
    } else if (ones & bit) {
      s0 = down0 & o0;
      s1 = down1 & o1;
    } else {
      const empty0 = (s0 & l0) | (down0 & z0);
      const empty1 = (s1 & l1) | (down1 & z1);
      const fill0 = down0 & o0;
      const fill1 = down1 & o1;
      const p0 = left0[i];
      const p1 = left1[i];
      if (((p0 & fill0) | (p1 & fill1)) === 0) {
        out[word] |= bit;
      } else if (((p0 & empty0) | (p1 & empty1)) === 0) {
        out[3 + word] |= bit;
      }
      s0 = empty0 | fill0;
      s1 = empty1 | fill1;
    }
  }
  return true;
}

const OK = 1;
const CONFLICT = 0;
const STOP = -1;
const SOLVED = 2;
const CACHE_SLOTS = 128;
const BP_EPSILON = 0.025;
const MESSAGE_CAP = 3;
const BP_RETRY_BACKTRACKS = 96;

// These cumulative shares keep the final quarter available for residual search.
// The first attempt uses the vI damping and initial field.
const BP_ATTEMPTS = [
  { share: 0.50, damping: 0.56, amplitude: 0.23 },
  { share: 0.625, damping: 0.30, amplitude: 0.30 },
  { share: 0.75, damping: 0.60, amplitude: 0.37 }
];

// Position at state (block, extra) is start[block] + extra. A skip uses
// one extra blank. A block edge consumes its run and any mandatory separator.
function makePlacementGraph(blocks, n) {
  const k = blocks.length;
  const start = new Int16Array(k + 1);
  let filled = 0;
  for (let j = 0; j < k; j++) {
    filled += blocks[j];
    start[j + 1] = start[j] + blocks[j] + Number(j + 1 < k);
  }
  const width = n - start[k] + 1;
  return {
    start, width,
    cost: 100 + 3 * n + Math.max(0, width) * (8 * (k + 1) + 2 * filled)
  };
}

const forward = new Float64Array(TABLE_SIZE);
const backward = new Float64Array(TABLE_SIZE);
const edgeCost = new Float64Array(TABLE_SIZE);
const weightPrefix = new Float64Array(STRIDE);
const bestZero = new Float64Array(MAX_N);
const bestOne = new Float64Array(MAX_N);

// All unfilled cells have zero base cost. Each complete path charges
// incoming costs only for its ones. Every edge contributes its best full
// path cost to the min-marginals of the cells it labels.
function minMarginals(blocks, graph, known, incoming, out) {
  const n = known.length;
  const k = blocks.length;
  const { start, width } = graph;
  if (width <= 0) return false;
  emptyPref[0] = 0;
  weightPrefix[0] = 0;
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + Number(known[i] === 0);
    weightPrefix[i + 1] = weightPrefix[i] + incoming[i];
  }

  const endState = (k + 1) * width - 1;
  backward[endState] = 0;
  for (let t = width - 2; t >= 0; t--) {
    backward[k * width + t] = known[start[k] + t] === 1 ?
      Infinity : backward[k * width + t + 1];
  }
  for (let j = k - 1; j >= 0; j--) {
    const row = j * width;
    const len = blocks[j];
    const separator = j + 1 < k;
    for (let t = width - 1; t >= 0; t--) {
      const s = row + t;
      const i = start[j] + t;
      const e = i + len;
      const skip = t + 1 < width && known[i] !== 1 ? backward[s + 1] : Infinity;
      let cost = Infinity;
      if (emptyPref[i] === emptyPref[e] && (!separator || known[e] !== 1)) {
        cost = weightPrefix[e] - weightPrefix[i];
      }
      edgeCost[s] = cost;
      const place = cost + backward[s + width];
      backward[s] = skip < place ? skip : place;
    }
  }
  if (backward[0] === Infinity) return false;

  forward.fill(Infinity, 0, endState + 1);
  bestZero.fill(Infinity, 0, n);
  bestOne.fill(Infinity, 0, n);
  forward[0] = 0;
  for (let j = 0; j <= k; j++) {
    const row = j * width;
    const len = j < k ? blocks[j] : 0;
    const separator = j + 1 < k;
    for (let t = 0; t < width; t++) {
      const s = row + t;
      const prefix = forward[s];
      if (prefix === Infinity) continue;
      const i = start[j] + t;
      if (t + 1 < width && known[i] !== 1 && backward[s + 1] !== Infinity) {
        const total = prefix + backward[s + 1];
        if (prefix < forward[s + 1]) forward[s + 1] = prefix;
        if (total < bestZero[i]) bestZero[i] = total;
      }
      if (j === k || edgeCost[s] === Infinity || backward[s + width] === Infinity) continue;
      const placed = prefix + edgeCost[s];
      const total = placed + backward[s + width];
      if (placed < forward[s + width]) forward[s + width] = placed;
      const e = i + len;
      if (separator && total < bestZero[e]) bestZero[e] = total;
      for (let q = i; q < e; q++) {
        if (total < bestOne[q]) bestOne[q] = total;
      }
    }
  }

  for (let i = 0; i < n; i++) {
    // Remove this cell's incoming cost from its conditional difference
    // to obtain the extrinsic factor message.
    out[i] = known[i] < 0 ? bestOne[i] - bestZero[i] - incoming[i] : 0;
  }
  return true;
}

class BigSolver {
  constructor(p, callCap, workCap) {
    this.p = p;
    this.callCap = callCap;
    this.workCap = workCap;
    this.calls = 0;
    this.work = 0;
    this.nodes = 0;
    this.conflicts = 0;
    this.restarts = 0;
    this.sweeps = 0;
    this.bpLines = 0;
    this.fixedByBP = 0;
    this.fixedByProp = 0;
    this.backtracks = 0;
    this.bpBacktracks = 0;
    this.bpTry = 0;
    this.damping = BP_ATTEMPTS[0].damping;
    this.workStopped = false;
    this.hits = 0;
    this.seed = (0x4f1bbcdc ^ (p.W << 16) ^ p.H ^ Number(p.id.slice(1))) >>> 0;
    this.inBP = true;

    const { W, H, area } = p;
    this.lines = W + H;
    this.grid = new Int8Array(area).fill(-1);
    this.best = this.grid.slice();
    this.bestCount = 0;
    this.bestPath = new Int32Array(area);
    this.bestDepth = 0;
    this.solution = null;
    this.trail = [];
    this.frames = [];

    this.rowOf = new Uint8Array(area);
    this.colOf = new Uint8Array(area);
    this.rowPos = new Uint8Array(area);
    this.colPos = new Uint8Array(area);
    this.cells = Array.from({ length: this.lines }, (_, l) => new Int32Array(l < H ? W : H));
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        const i = r * W + c;
        this.rowOf[i] = r;
        this.colOf[i] = H + c;
        this.rowPos[i] = c;
        this.colPos[i] = r;
        this.cells[r][c] = i;
        this.cells[H + c][r] = i;
      }
    }

    this.queue = new Uint8Array(this.lines);
    this.queued = new Uint8Array(this.lines);
    this.qsize = 0;
    this.unknown = Int16Array.from(this.cells, cells => cells.length);
    this.masks = new Int32Array(this.lines * 6);
    this.forced = new Int32Array(6);
    this.automata = p.clues.map(makeAutomaton);
    this.left0 = new Int32Array(MAX_N);
    this.left1 = new Int32Array(MAX_N);
    this.known = new Int8Array(MAX_N);
    this.buffers = this.cells.map(cells => this.known.subarray(0, cells.length));
    this.cache = new Int32Array(this.lines * CACHE_SLOTS * 12);
    this.tags = new Uint8Array(this.lines * CACHE_SLOTS);

    this.graphs = p.clues.map((blocks, line) => makePlacementGraph(blocks, this.cells[line].length));
    this.rowMsg = new Float64Array(area);
    this.colMsg = new Float64Array(area);
    this.lastInput = this.cells.map(cells => new Float64Array(cells.length));
    this.dirty = new Uint8Array(this.lines).fill(1);
    this.unsettled = new Uint8Array(this.lines);
    this.incoming = new Float64Array(MAX_N);
    this.delta = new Float64Array(MAX_N);
    this.field = new Float64Array(area);
    this.belief = new Float64Array(area);
    this.rounded = new Int8Array(area);
    this.order = [];
    this.orderCursor = 0;
  }

  spend(cost, limit = this.workCap) {
    if (this.work + cost > limit) {
      this.workStopped = true;
      return false;
    }
    this.work += cost;
    return true;
  }

  random() {
    this.seed = (Math.imul(this.seed, 1664525) + 1013904223) >>> 0;
    return this.seed / 4294967296;
  }

  enqueue(line) {
    if (this.queued[line]) return;
    this.queued[line] = 1;
    this.queue[this.qsize++] = line;
  }

  changeMasks(cell, value) {
    const row = this.rowOf[cell];
    const col = this.colOf[cell];
    const c = this.rowPos[cell];
    const r = this.colPos[cell];
    this.masks[6 * row + 3 * value + (c >>> 5)] ^= 1 << (c & 31);
    this.masks[6 * col + 3 * value + (r >>> 5)] ^= 1 << (r & 31);
    this.dirty[row] = 1;
    this.dirty[col] = 1;
  }

  assign(cell, value, source = -1) {
    const row = this.rowOf[cell];
    const col = this.colOf[cell];
    this.grid[cell] = value;
    this.trail.push(cell);
    this.changeMasks(cell, value);
    this.unknown[row]--;
    this.unknown[col]--;
    if (row !== source) this.enqueue(row);
    if (col !== source) this.enqueue(col);
  }

  restore(mark) {
    if (!this.spend(2 * this.lines + 30 * (this.trail.length - mark))) return false;
    this.queued.fill(0);
    this.qsize = 0;
    this.orderCursor = 0;
    while (this.trail.length > mark) {
      const cell = this.trail.pop();
      this.changeMasks(cell, this.grid[cell]);
      this.grid[cell] = -1;
      this.unknown[this.rowOf[cell]]++;
      this.unknown[this.colOf[cell]]++;
      this.rowMsg[cell] = 0;
      this.colMsg[cell] = 0;
    }
    return true;
  }

  linePropagate(line) {
    if (this.calls >= this.callCap || !this.spend(120)) return STOP;
    this.calls++;
    const m = this.masks;
    const offset = line * 6;
    let hash = Math.imul(m[offset] ^ m[offset + 3], 0x9e3779b1);
    hash ^= Math.imul(m[offset + 1] ^ m[offset + 4], 0x85ebca6b);
    hash ^= Math.imul(m[offset + 2] ^ m[offset + 5], 0xc2b2ae35);
    hash ^= Math.imul(m[offset + 3] ^ m[offset + 4] ^ m[offset + 5], 0x27d4eb2f);
    hash ^= hash >>> 16;
    hash ^= hash >>> 8;
    const slot = line * CACHE_SLOTS + (hash & (CACHE_SLOTS - 1));
    const entry = slot * 12;
    const cache = this.cache;
    const tag = this.tags[slot];
    const cells = this.cells[line];
    const n = cells.length;
    const forced = this.forced;

    // Comparing all six words makes a cache collision harmless.
    let hit = tag !== 0;
    for (let k = 0; hit && k < 6; k++) hit = cache[entry + k] === m[offset + k];
    if (hit) {
      this.hits++;
      if (tag === 1) return OK;
      if (tag === 2) return CONFLICT;
      for (let k = 0; k < 6; k++) forced[k] = cache[entry + 6 + k];
    } else {
      const blocks = this.p.clues[line];
      const automaton = this.automata[line];
      if (!this.spend(automaton === null ? n * (blocks.length + 2) : 5 * n)) return STOP;
      let feasible;
      if (automaton !== null) {
        feasible = automatonDeduce(automaton, n, m, offset, forced, this.left0, this.left1);
      } else {
        forced.fill(0);
        const known = this.buffers[line];
        for (let i = 0; i < n; i++) known[i] = this.grid[cells[i]];
        const deduction = deduceLine(blocks, known, false);
        feasible = !deduction.contra;
        if (feasible) {
          for (let i = 0; i < n; i++) {
            const value = deduction.out[i];
            if (known[i] < 0 && value >= 0) {
              forced[3 * value + (i >>> 5)] |= 1 << (i & 31);
            }
          }
        }
      }
      for (let k = 0; k < 6; k++) cache[entry + k] = m[offset + k];
      const proposed = feasible &&
        (forced[0] | forced[1] | forced[2] | forced[3] | forced[4] | forced[5]) !== 0;
      this.tags[slot] = feasible ? (proposed ? 3 : 1) : 2;
      if (!feasible) return CONFLICT;
      if (!proposed) return OK;
      for (let k = 0; k < 6; k++) cache[entry + 6 + k] = forced[k];
    }

    for (let word = 0; word < 6; word++) {
      let bits = forced[word];
      const value = word < 3 ? 0 : 1;
      const base = (word - 3 * value) << 5;
      while (bits !== 0) {
        if (!this.spend(40)) return STOP;
        const index = base + 31 - Math.clz32(bits & -bits);
        bits &= bits - 1;
        this.assign(cells[index], value, line);
        if (this.inBP) this.fixedByProp++;
      }
    }
    return OK;
  }

  propagate() {
    while (this.qsize) {
      const line = this.queue[--this.qsize];
      this.queued[line] = 0;
      const status = this.linePropagate(line);
      if (status !== OK) return status;
    }
    return OK;
  }

  saveFixpoint() {
    if (this.trail.length === this.p.area) {
      if (!verifyGrid(this.p, this.grid)) return CONFLICT;
      this.solution = this.grid.slice();
      this.bestCount = this.p.area;
      return SOLVED;
    }
    if (this.trail.length <= this.bestCount) return OK;
    if (!this.spend(30 + this.p.area + 3 * this.frames.length)) return STOP;
    this.bestCount = this.trail.length;
    this.best.set(this.grid);
    this.bestDepth = this.frames.length;
    for (let i = 0; i < this.bestDepth; i++) {
      const cell = this.frames[i].cell;
      this.bestPath[i] = 2 * cell + this.grid[cell];
    }
    return OK;
  }

  resetMessages(amplitude) {
    if (!this.spend(12 * this.p.area)) return false;
    this.rowMsg.fill(0);
    this.colMsg.fill(0);
    this.dirty.fill(1);
    this.unsettled.fill(0);
    for (let i = 0; i < this.p.area; i++) {
      this.field[i] = amplitude * (2 * this.random() - 1);
      this.belief[i] = this.field[i];
    }
    return true;
  }

  sweep(limit) {
    if (!this.spend(this.lines + 5 * this.p.area, limit)) return STOP;
    const reverse = (this.sweeps & 1) !== 0;
    this.sweeps++;
    let maxChange = 0;
    const damping = this.damping;
    for (let j = 0; j < this.lines; j++) {
      const line = reverse ? this.lines - 1 - j : j;
      if (this.unknown[line] === 0) continue;
      const cells = this.cells[line];
      const row = line < this.p.H;
      const message = row ? this.rowMsg : this.colMsg;
      const opposite = row ? this.colMsg : this.rowMsg;
      const known = this.buffers[line];
      const previous = this.lastInput[line];
      if (!this.spend(5 * cells.length, limit)) return STOP;
      let changed = this.dirty[line] !== 0 || this.unsettled[line] !== 0;
      for (let q = 0; q < cells.length; q++) {
        const cell = cells[q];
        known[q] = this.grid[cell];
        const incoming = known[q] < 0 ? opposite[cell] + this.field[cell] : 0;
        this.incoming[q] = incoming;
        if (Math.abs(incoming - previous[q]) > BP_EPSILON) changed = true;
      }
      if (!changed) continue;
      const graph = this.graphs[line];
      if (!this.spend(graph.cost, limit)) return STOP;
      this.bpLines++;
      if (!minMarginals(this.p.clues[line], graph, known, this.incoming, this.delta)) {
        return CONFLICT;
      }

      let residual = 0;
      for (let q = 0; q < cells.length; q++) {
        previous[q] = this.incoming[q];
        const cell = cells[q];
        const target = Math.max(-MESSAGE_CAP, Math.min(MESSAGE_CAP, this.delta[q]));
        const update = known[q] < 0 ? damping * (target - message[cell]) : -message[cell];
        message[cell] += update;
        const change = Math.abs(update);
        if (change > residual) residual = change;
      }
      this.dirty[line] = 0;
      this.unsettled[line] = Number(residual > BP_EPSILON);
      if (residual > maxChange) maxChange = residual;
    }
    this.residual = maxChange;
    return OK;
  }

  refresh(maxSweeps, limit) {
    let completed = 0;
    for (let i = 0; i < maxSweeps; i++) {
      const status = this.sweep(limit);
      if (status === CONFLICT) return status;
      if (status === STOP) break;
      completed++;
      if (this.residual <= BP_EPSILON) break;
    }
    if (completed === 0 || !this.spend(6 * this.p.area, limit)) return STOP;
    for (let i = 0; i < this.p.area; i++) {
      const belief = this.field[i] + this.rowMsg[i] + this.colMsg[i];
      this.belief[i] = belief;
      this.rounded[i] = this.grid[i] < 0 ? Number(belief < 0) : this.grid[i];
    }
    if (verifyGrid(this.p, this.rounded)) {
      this.solution = this.rounded.slice();
      this.bestCount = this.p.area;
      return SOLVED;
    }
    return OK;
  }

  putDecision(cell, value) {
    if (!this.spend(90)) return false;
    this.assign(cell, value);
    this.nodes++;
    if (this.inBP) this.fixedByBP++;
    return true;
  }

  branch(cell) {
    const first = Number(this.belief[cell] < 0);
    const mark = this.trail.length;
    if (!this.putDecision(cell, first)) return false;
    this.frames.push({ cell, first, mark, flipped: false });
    return true;
  }

  // Frames are bounded by the area. Every mark is an exact fixpoint
  // before the frame's decision, so all its propagated cells roll back with it.
  advance(floor) {
    while (this.frames.length > floor) {
      const frame = this.frames[this.frames.length - 1];
      if (!this.restore(frame.mark)) return STOP;
      this.backtracks++;
      if (this.inBP) this.bpBacktracks++;
      if (!frame.flipped) {
        frame.flipped = true;
        return this.putDecision(frame.cell, frame.first ^ 1) ? OK : STOP;
      }
      this.frames.pop();
    }
    return CONFLICT;
  }

  decimate(limit, amplitude) {
    if (!this.resetMessages(amplitude)) return STOP;
    let sweeps = 10;
    let highWater = this.trail.length;
    let lastProgress = this.nodes;
    let stallLimit = 240;
    const startBacktracks = this.bpBacktracks;

    while (this.work < limit && this.calls < this.callCap) {
      let status = this.propagate();
      if (status === OK) status = this.saveFixpoint();
      if (status === OK) {
        if (this.trail.length > highWater) {
          highWater = this.trail.length;
          lastProgress = this.nodes;
          stallLimit = this.trail.length > 0.7 * this.p.area ? 480 : 240;
        }
        if (this.nodes - lastProgress >= stallLimit ||
            this.bpBacktracks - startBacktracks >= 1_500) return STOP;
        status = this.refresh(sweeps, limit);
      }
      if (status === CONFLICT) {
        this.conflicts++;
        const next = this.advance(0);
        if (next !== OK) return next;
        sweeps = 4;
        continue;
      }
      if (status !== OK) return status;

      if (!this.spend(2 * this.p.area, limit)) return STOP;
      let cell = -1;
      let confidence = -1;
      for (let i = 0; i < this.p.area; i++) {
        if (this.grid[i] >= 0) continue;
        const score = Math.abs(this.belief[i]);
        if (score > confidence) {
          cell = i;
          confidence = score;
        }
      }
      if (cell < 0 || !this.branch(cell)) return STOP;
      // Warm-start each single-cell update. Give diffuse beliefs and a
      // changed branch more passes to settle.
      sweeps = confidence < 0.20 ? 4 : 2;
    }
    return STOP;
  }

  replayPrefix(fraction, rootMark) {
    if (!this.restore(rootMark)) return STOP;
    this.frames.length = 0;
    const depth = Math.floor(this.bestDepth * fraction);
    for (let i = 0; i < depth; i++) {
      const literal = this.bestPath[i];
      const cell = literal >>> 1;
      const value = literal & 1;
      if (this.grid[cell] === value) continue;
      if (this.grid[cell] >= 0) return CONFLICT;
      const mark = this.trail.length;
      if (!this.putDecision(cell, value)) return STOP;
      this.frames.push({ cell, first: value, mark, flipped: false });
      const status = this.propagate();
      if (status !== OK) return status;
    }
    return OK;
  }

  rankCells(limit) {
    if (!this.spend(24 * this.p.area, limit)) return false;
    const order = [];
    for (let i = 0; i < this.p.area; i++) {
      if (this.grid[i] < 0) order.push(i);
    }
    // Explore high confidence first so early branches follow BP's most
    // persistent preferences. A signed belief also sets the initial value.
    order.sort((a, b) => Math.abs(this.belief[b]) - Math.abs(this.belief[a]) || a - b);
    this.order = order;
    this.orderCursor = 0;
    return true;
  }

  dfs(floor, nodeLimit, limit) {
    let refreshAt = this.nodes;
    let ranked = false;
    while (this.nodes < nodeLimit && this.work < limit && this.calls < this.callCap) {
      let status = this.propagate();
      if (status === OK) status = this.saveFixpoint();
      if (status === OK && this.nodes >= refreshAt) {
        const maxSweeps = ranked ? 2 : 7;
        const refreshLimit = Math.min(limit, this.work + (ranked ? 1_100_000 : 4_000_000));
        status = this.refresh(maxSweeps, refreshLimit);
        if (status === STOP) status = OK;
        if (status === OK) {
          if (!this.rankCells(limit)) return STOP;
          refreshAt = this.nodes + 96;
          ranked = true;
        }
      }
      if (status === CONFLICT) {
        this.conflicts++;
        const next = this.advance(floor);
        if (next !== OK) return next;
        // The old order omits assignments that were fixed at its fixpoint.
        refreshAt = Math.min(refreshAt, this.nodes + 48);
        continue;
      }
      if (status !== OK) return status;

      let cursor = this.orderCursor;
      let cell = -1;
      while (cursor < this.order.length) {
        const candidate = this.order[cursor++];
        if (this.grid[candidate] < 0) {
          cell = candidate;
          break;
        }
      }
      if (!this.spend(cursor - this.orderCursor + 12, limit)) return STOP;
      this.orderCursor = cursor;
      if (cell < 0) {
        if (!this.rankCells(limit) || this.order.length === 0) return STOP;
        cell = this.order[0];
        this.orderCursor = 1;
      }
      if (!this.branch(cell)) return STOP;
    }
    // The last allowed decision may have completed the grid by propagation.
    const status = this.propagate();
    if (status === CONFLICT) this.conflicts++;
    return status === OK && this.saveFixpoint() === SOLVED ? SOLVED : STOP;
  }

  run() {
    for (let line = 0; line < this.lines; line++) this.enqueue(line);
    if (this.propagate() !== OK || this.saveFixpoint() !== OK) return;
    const rootMark = this.trail.length;

    const { callCap, workCap } = this;
    let status = STOP;
    let bestAttempt = BP_ATTEMPTS[0];
    let bestSeed = this.seed;
    for (const attempt of BP_ATTEMPTS) {
      this.callCap = Math.floor(callCap * attempt.share);
      this.workCap = Math.floor(workCap * attempt.share);
      this.workStopped = false;
      if (this.calls >= this.callCap || this.work + 12 * this.p.area > this.workCap) {
        continue;
      }
      if (this.bpTry > 0) {
        const restoreCost = 2 * this.lines + 30 * (this.trail.length - rootMark);
        if (this.work + restoreCost + 12 * this.p.area > this.workCap) continue;
        if (!this.restore(rootMark)) break;
        this.frames.length = 0;
      }

      this.damping = attempt.damping;
      const seed = this.seed;
      const previousBest = this.bestCount;
      const startBacktracks = this.bpBacktracks;
      this.bpTry++;
      status = this.decimate(this.workCap, attempt.amplitude);
      if (this.bestCount > previousBest) {
        bestAttempt = attempt;
        bestSeed = seed;
      }
      if (status !== STOP) break;

      const hitShare = this.workStopped || this.work >= this.workCap || this.calls >= this.callCap;
      if (!hitShare && this.bpBacktracks - startBacktracks < BP_RETRY_BACKTRACKS) break;
    }
    this.callCap = callCap;
    this.workCap = workCap;
    if (status === SOLVED || status === CONFLICT) return;
    this.inBP = false;

    if (this.bpTry > 1) {
      // The saved path belongs to the attempt with the most decided cells.
      const replayed = this.replayPrefix(1, rootMark);
      if (replayed !== OK) return;
      this.seed = bestSeed;
      this.damping = bestAttempt.damping;
      if (!this.resetMessages(bestAttempt.amplitude)) return;
    }

    // First search the live residual. Later windows release progressively
    // more assumptions from the best exact fixpoint and refresh the guide.
    const windows = [
      { fraction: 1, nodes: 3_200, share: 0.22 },
      { fraction: 0.78, nodes: 4_800, share: 0.24 },
      { fraction: 0.42, nodes: 6_000, share: 0.32 },
      { fraction: 0, nodes: 10_000, share: 1 }
    ];
    const dfsWork = this.workCap - this.work;
    for (let attempt = 0; attempt < windows.length; attempt++) {
      if (this.work >= this.workCap || this.calls >= this.callCap) return;
      const window = windows[attempt];
      const limit = Math.min(this.workCap, this.work + Math.floor(dfsWork * window.share));
      let floor;
      if (attempt === 0) {
        floor = Math.max(0, this.frames.length - 48);
      } else {
        this.restarts++;
        const replayed = this.replayPrefix(window.fraction, rootMark);
        if (replayed === STOP) return;
        if (replayed === CONFLICT) continue;
        floor = Math.max(0, this.frames.length - 24);
        if (!this.resetMessages(0.23 + 0.07 * attempt)) return;
      }
      const searched = this.dfs(floor, this.nodes + window.nodes, limit);
      if (searched === SOLVED || (searched === CONFLICT && floor === 0)) return;
    }
  }

  fallback() {
    const grid = this.best.slice();
    for (let r = 0; r < this.p.H; r++) {
      const start = r * this.p.W;
      const row = grid.subarray(start, start + this.p.W);
      if (!row.includes(-1)) continue;
      const choices = enumeratePlacements(this.p.clues[r], row, 1);
      if (choices.length) row.set(choices[0]);
    }
    return grid;
  }
}

export function solveBig(p, callCap, workCap) {
  const engine = new BigSolver(p, callCap, workCap);
  engine.run();
  return {
    grid: engine.solution ?? engine.fallback(),
    calls: engine.calls,
    nodes: engine.nodes,
    decided: engine.bestCount,
    work: engine.work,
    sweeps: engine.sweeps,
    fixedByBP: engine.fixedByBP,
    fixedByProp: engine.fixedByProp,
    backtracks: engine.backtracks,
    bpTry: engine.bpTry,
    // Fixation counters count assignment events, including retried branches.
    debug: `conflicts:${engine.conflicts},restarts:${engine.restarts},hits:${engine.hits},` +
      `bpLines:${engine.bpLines},bpBacktracks:${engine.bpBacktracks},work:${engine.work}`
  };
}
