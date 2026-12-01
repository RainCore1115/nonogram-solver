// Exact polynomial DP line deduction for nonograms.
// deduceLine(blocks, known) -> { contra, out }
//   blocks: array of positive ints (may be empty)
//   known:  Int8Array length n, -1 unknown, 0 empty, 1 filled
// Returns a NEW Int8Array with forced cells applied, or contra=true.

export function deduceLine(blocks, known) {
  const n = known.length;
  const k = blocks.length;

  // Prefix sums for O(1) emptyFree / filledFree.
  // emptyPref[i] = number of known-empty cells in [0, i)
  // filledPref[i] = number of known-filled cells in [0, i)
  const emptyPref = new Int32Array(n + 1);
  const filledPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    emptyPref[i + 1] = emptyPref[i] + (known[i] === 0 ? 1 : 0);
    filledPref[i + 1] = filledPref[i] + (known[i] === 1 ? 1 : 0);
  }
  const emptyFree = (l, r) => emptyPref[r] - emptyPref[l] === 0;
  const filledFree = (l, r) => filledPref[r] - filledPref[l] === 0;

  const canPlaceRaw = (j, s) => {
    const L = blocks[j];
    return s + L <= n && emptyFree(s, s + L);
  };

  // F[j][i]: blocks j..k-1 can be placed within cells i..n-1
  // Flat array of size (k+1)*(n+1)
  const F = new Uint8Array((k + 1) * (n + 1));
  const Fidx = (j, i) => j * (n + 1) + i;

  // Base case: j === k, must have no known-filled cells in tail.
  for (let i = 0; i <= n; i++) {
    F[Fidx(k, i)] = filledFree(i, n) ? 1 : 0;
  }

  // Fill order: i from n-1 down to 0; for each i, j from k-1 down to 0.
  // F[j][i] depends on F[j][i+1] (same j, i+1 > i) and F[j+1][e+1] (e+1 > i).
  // Since all j at i+1 are already final, and F[j+1][e+1] with e+1 > i is final,
  // iterating i descending and j descending is correct.
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let val = 0;
      // skip cell i
      if (known[i] !== 1 && F[Fidx(j, i + 1)]) val = 1;
      // place block j at i
      if (!val && canPlaceRaw(j, i)) {
        const e = i + blocks[j];
        let afterOk;
        if (e === n) afterOk = (j === k - 1);
        else afterOk = known[e] !== 1 && F[Fidx(j + 1, e + 1)] === 1;
        if (afterOk) val = 1;
      }
      F[Fidx(j, i)] = val;
    }
  }

  if (!F[Fidx(0, 0)]) {
    return { contra: true, out: new Int8Array(known) };
  }

  // B[j][i]: blocks 0..j-1 can be placed within cells 0..i-1
  const B = new Uint8Array((k + 1) * (n + 1));
  const Bidx = (j, i) => j * (n + 1) + i;

  const placeEnd = (jj, i) => {
    const L = blocks[jj];
    const s = i - L;
    if (s < 0) return false;
    if (!emptyFree(s, i)) return false;
    if (s === 0) return jj === 0;
    return known[s - 1] !== 1 && B[Bidx(jj, s - 1)] === 1;
  };

  // Fill order: i from 0..n; for each i, j from 0..k.
  for (let i = 0; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      if (j === 0) {
        B[Bidx(0, i)] = filledFree(0, i) ? 1 : 0;
        continue;
      }
      if (i === 0) {
        B[Bidx(j, 0)] = 0;
        continue;
      }
      let val = 0;
      if (known[i - 1] !== 1 && B[Bidx(j, i - 1)]) val = 1;
      if (!val && placeEnd(j - 1, i)) val = 1;
      B[Bidx(j, i)] = val;
    }
  }

  const pre = (j, s) => {
    if (s === 0) return j === 0;
    return known[s - 1] !== 1 && B[Bidx(j, s - 1)] === 1;
  };

  const possiblyFilled = (c) => {
    for (let j = 0; j < k; j++) {
      const L = blocks[j];
      const lo = Math.max(0, c - L + 1);
      const hi = c;
      for (let s = lo; s <= hi; s++) {
        if (!canPlaceRaw(j, s)) continue;
        if (!pre(j, s)) continue;
        const e = s + L;
        if (e === n) {
          if (j === k - 1) return true;
          continue;
        }
        if (known[e] !== 1 && F[Fidx(j + 1, e + 1)]) return true;
      }
    }
    return false;
  };

  const possiblyEmpty = (c) => {
    if (known[c] === 1) return false;
    for (let j = 0; j <= k; j++) {
      if (B[Bidx(j, c)] && F[Fidx(j, c + 1)]) return true;
    }
    return false;
  };

  const out = new Int8Array(known);
  for (let c = 0; c < n; c++) {
    if (known[c] !== -1) continue;
    const pf = possiblyFilled(c);
    if (!pf) {
      out[c] = 0;
    } else {
      const pe = possiblyEmpty(c);
      if (!pe) out[c] = 1;
    }
  }

  return { contra: false, out };
}
