// Exact nonogram line DP with reusable scratch storage.
//
// F[j,i] counts suffix placements, saturated at the requested cap.
// Deduction uses cap=1 and traverses edges on feasible DP paths.
// A difference array marks cells covered by feasible block placements.
//
// All scratch storage is shared between sequential line operations.
// The solver consumes each deduction before invoking another operation.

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

const outputViews = Array.from(
  { length: STRIDE },
  (_, n) => scratchOut.subarray(0, n)
);

const sharedResult = {
  contra: false,
  out: outputViews[0]
};

function prepare(blocks, known, cap) {
  const n = known.length;
  const k = blocks.length;

  emptyPref[0] = 0;
  filledPref[0] = 0;

  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === 0 ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === 1 ? 1 : 0);
  }

  need[k] = 0;

  for (let j = k - 1; j >= 0; j--) {
    need[j] = blocks[j] + need[j + 1] + (j + 1 < k ? 1 : 0);
  }

  if (need[0] > n) return 0;

  // No blocks remain: the suffix must contain no known filled cells.
  const base = k * STRIDE;
  const totalFilled = filledPref[n];

  for (let i = 0; i <= n; i++) {
    F[base + i] = filledPref[i] === totalFilled ? 1 : 0;
  }

  // Each row depends only on the next row and its own next position.
  // The minimum remaining clue length bounds useful starting positions.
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
            // The final block needs only an empty tail.
            count += F[next + e];
          } else if (known[e] !== 1) {
            // A nonfinal block consumes its mandatory separator.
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

  if (copy) {
    return { contra, out: out.slice() };
  }

  sharedResult.contra = contra;
  sharedResult.out = out;

  return sharedResult;
}

// Default API returns an independent output, matching the baseline.
// Hot-path callers can pass copy=false and consume the shared output
// before invoking any other line operation.
export function deduceLine(blocks, known, copy = true) {
  const n = known.length;
  const k = blocks.length;

  scratchOut.set(known, 0);

  let unknownCount = 0;

  for (let i = 0; i < n; i++) {
    if (known[i] === -1) unknownCount++;
  }

  // Completed lines need only a linear clue validation.
  if (unknownCount === 0) {
    let j = 0;
    let run = 0;

    for (let i = 0; i <= n; i++) {
      if (i < n && known[i] === 1) {
        run++;
      } else if (run !== 0) {
        if (j >= k || run !== blocks[j]) {
          return result(known, true, copy);
        }

        j++;
        run = 0;
      }
    }

    return result(known, j !== k, copy);
  }

  if (k === 0) {
    for (let i = 0; i < n; i++) {
      if (known[i] === 1) {
        return result(known, true, copy);
      }

      scratchOut[i] = 0;
    }

    return result(known, false, copy);
  }

  // Filled-cell count bounds provide cheap contradiction detection.
  // When either bound is tight, the remaining cells have fixed values.
  let required = 0;

  for (let j = 0; j < k; j++) {
    required += blocks[j];
  }

  let filled = 0;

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
        if (j >= k || run !== blocks[j]) {
          return result(known, true, copy);
        }

        j++;
        run = 0;
      }
    }

    return result(known, j !== k, copy);
  }

  if (prepare(blocks, known, 1) === 0) {
    return result(known, true, copy);
  }

  // F identifies states that can reach a valid completion.
  // Traverse forward only through those states. Every traversed edge
  // therefore belongs to at least one complete valid placement.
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

  // Every cell following a reachable final-block endpoint may be empty.
  // The earliest such endpoint covers the union of all legal tails.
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

    if (active === 0) {
      scratchOut[i] = 0;
    } else if (!canEmpty[i]) {
      scratchOut[i] = 1;
    }
  }

  return result(known, false, copy);
}

// Saturated exact count. Retained for compatibility with vD's line API.
export function countPlacements(blocks, known, cap = 33) {
  if (known.length === 0) {
    return blocks.length === 0 ? 1 : 0;
  }

  cap = Math.max(1, Math.min(255, Math.floor(cap)));

  return prepare(blocks, known, cap);
}

// Enumerate only feasible placements, using the suffix DP to prune
// impossible prefixes. Each returned pattern owns its storage.
// Enumeration order prefers filled cells at the earliest possible index.
export function enumeratePlacements(blocks, known, limit = 32) {
  const n = known.length;
  const k = blocks.length;
  const placements = [];

  if (limit <= 0 || prepare(blocks, known, 1) === 0) {
    return placements;
  }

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

      const legal = last
        ? F[next + after] !== 0
        : known[e] !== 1 && F[next + after] !== 0;

      if (legal) {
        pattern.fill(1, i, e);

        visit(j + 1, after);

        pattern.fill(0, i, e);
      }
    }

    if (placements.length >= limit) return;

    if (known[i] !== 1 && F[row + i + 1]) {
      visit(j, i + 1);
    }
  }

  visit(0, 0);

  return placements;
}
