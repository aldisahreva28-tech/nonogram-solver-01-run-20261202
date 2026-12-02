// Nonogram solver — original implementation.
// Reads every puzzle under /input/<id>/puzzle.txt and writes a solved grid to
// /output/<id>/solution.txt. Deterministic: no clock, no randomness, no network.
//
// Method: exact DP line solver (forward/backward placement tables) iterated to
// a fixed point over all rows and columns, strengthened by single-cell probing:
// tentatively setting an unknown cell to each value and propagating — a value
// that contradicts forces the other one — repeated to a fixed point, with
// re-probing limited to cells in lines that changed. Whatever probing leaves
// is finished by depth-first search branching on the most constrained line
// (fewest consistent placements -> try each placement; otherwise the unknown
// cell whose fill/empty placement split is closest to even, likelier first).
// All work is budgeted by counts, never by the clock, so two runs always
// write identical bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work budgets per puzzle (counts only — never the clock). Sized so the whole
// set stays well inside the 60 s wall: puzzles that probing + search can crack
// settle in a handful of nodes, and ones they cannot fail fast instead of
// burning the budget.
const NODE_BUDGET = 1000;
const PROBE_BUDGET = 15000;
const COUNT_CAP = 1000000;
const MAX_PLACEMENT_BRANCH = 64;

function parsePuzzle(text) {
  const raw = text.split('\n');
  while (raw.length && raw[raw.length - 1] === '') raw.pop();
  const [w, h] = raw[0].split(' ').map(Number);
  const clue = (s) => (s === '0' ? [] : s.split(' ').map(Number));
  const rows = [];
  const cols = [];
  for (let r = 0; r < h; r++) rows.push(clue(raw[1 + r]));
  for (let c = 0; c < w; c++) cols.push(clue(raw[1 + h + c]));
  return { w, h, rows, cols };
}

// Shared per-line scratch: forward/backward placement tables over
// (position, block count). Flat arrays, indexed p * (k + 1) + j.
// pc[p][j]: first j blocks placed in [0,p), cell p-1 empty (or p==0).
// po[p][j]: first j blocks placed in [0,p).
// sc[p][j]: blocks j.. placed in [p,n), cell p empty (or p==n).
// so[p][j]: blocks j.. placed in [p,n).
function lineTables(n, blocks, known) {
  const k = blocks.length;
  const W = k + 1;
  const emptyAble = new Uint8Array(n);
  const fillAble = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    emptyAble[i] = known[i] === 1 ? 0 : 1;
    fillAble[i] = known[i] === 2 ? 0 : 1;
  }
  const fillPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) fillPref[i + 1] = fillPref[i] + fillAble[i];
  const segFillable = (a, b) => fillPref[b] - fillPref[a] === b - a; // [a, b)
  const pc = new Uint8Array((n + 1) * W);
  const po = new Uint8Array((n + 1) * W);
  pc[0] = 1;
  po[0] = 1;
  for (let p = 1; p <= n; p++) {
    for (let j = 0; j <= k; j++) {
      if (emptyAble[p - 1] && po[(p - 1) * W + j]) pc[p * W + j] = 1;
      let v = pc[p * W + j];
      if (!v && j >= 1) {
        const L = blocks[j - 1];
        if (p >= L && segFillable(p - L, p)) {
          if (p - L === 0 ? j - 1 === 0 : pc[(p - L) * W + j - 1]) v = 1;
        }
      }
      po[p * W + j] = v;
    }
  }
  const sc = new Uint8Array((n + 1) * W);
  const so = new Uint8Array((n + 1) * W);
  sc[n * W + k] = 1;
  so[n * W + k] = 1;
  for (let p = n - 1; p >= 0; p--) {
    for (let j = 0; j <= k; j++) {
      if (emptyAble[p] && so[(p + 1) * W + j]) sc[p * W + j] = 1;
      let v = sc[p * W + j];
      if (!v && j < k) {
        const L = blocks[j];
        if (p + L <= n && segFillable(p, p + L)) {
          if (p + L === n ? j + 1 === k : sc[(p + L) * W + j + 1]) v = 1;
        }
      }
      so[p * W + j] = v;
    }
  }
  return { k, W, pc, po, sc, so, segFillable };
}

// Solve one line exactly. Returns { contradiction, forced } where forced marks
// cells decided by this line alone (0 = no new info, 1 filled, 2 empty).
function solveLine(n, blocks, known) {
  const { k, W, pc, po, sc, so, segFillable } = lineTables(n, blocks, known);
  if (!po[n * W + k]) return { contradiction: true, forced: null };
  const forced = new Int8Array(n);
  for (let x = 0; x < n; x++) {
    // Possibly empty: j blocks before x (open prefix), rest after x, x empty.
    let possEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (po[x * W + j] && so[(x + 1) * W + j]) { possEmpty = true; break; }
    }
    // Possibly filled: some block j covers x.
    let possFill = false;
    for (let j = 0; j < k && !possFill; j++) {
      const L = blocks[j];
      const sMin = Math.max(0, x - L + 1);
      const sMax = Math.min(x, n - L);
      for (let s = sMin; s <= sMax; s++) {
        if (!segFillable(s, s + L)) continue;
        const preOk = s === 0 ? j === 0 : pc[s * W + j];
        if (!preOk) continue;
        const e = s + L - 1;
        const postOk = e === n - 1 ? j + 1 === k : sc[(e + 1) * W + j + 1];
        if (postOk) { possFill = true; break; }
      }
    }
    if (!possFill && !possEmpty) return { contradiction: true, forced: null };
    if (possFill && !possEmpty) forced[x] = 1;
    else if (possEmpty && !possFill) forced[x] = 2;
  }
  return { contradiction: false, forced };
}

// Count placements of a line (capped) and, per cell, how many placements fill it.
// Returns { placements, fill } or { placements: 0 } on contradiction.
function countLine(n, blocks, known) {
  const k = blocks.length;
  const W = k + 1;
  const emptyAble = new Uint8Array(n);
  const fillAble = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    emptyAble[i] = known[i] === 1 ? 0 : 1;
    fillAble[i] = known[i] === 2 ? 0 : 1;
  }
  const fillPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) fillPref[i + 1] = fillPref[i] + fillAble[i];
  const segFillable = (a, b) => fillPref[b] - fillPref[a] === b - a;
  const cc = new Float64Array((n + 1) * W); // closed forward counts
  const co = new Float64Array((n + 1) * W); // open forward counts
  cc[0] = 1;
  co[0] = 1;
  for (let p = 1; p <= n; p++) {
    for (let j = 0; j <= k; j++) {
      const c = emptyAble[p - 1] ? co[(p - 1) * W + j] : 0;
      cc[p * W + j] = Math.min(COUNT_CAP, c);
      let o = cc[p * W + j];
      if (j >= 1) {
        const L = blocks[j - 1];
        if (p >= L && segFillable(p - L, p)) {
          const before = p - L === 0 ? (j - 1 === 0 ? 1 : 0) : cc[(p - L) * W + j - 1];
          o = Math.min(COUNT_CAP, o + before);
        }
      }
      co[p * W + j] = o;
    }
  }
  const cs = new Float64Array((n + 1) * W); // closed backward counts
  const os = new Float64Array((n + 1) * W); // open backward counts
  cs[n * W + k] = 1;
  os[n * W + k] = 1;
  for (let p = n - 1; p >= 0; p--) {
    for (let j = 0; j <= k; j++) {
      const c = emptyAble[p] ? os[(p + 1) * W + j] : 0;
      cs[p * W + j] = Math.min(COUNT_CAP, c);
      let o = cs[p * W + j];
      if (j < k) {
        const L = blocks[j];
        if (p + L <= n && segFillable(p, p + L)) {
          const after = p + L === n ? (j + 1 === k ? 1 : 0) : cs[(p + L) * W + j + 1];
          o = Math.min(COUNT_CAP, o + after);
        }
      }
      os[p * W + j] = o;
    }
  }
  const placements = co[n * W + k];
  if (placements === 0) return { placements: 0, fill: null };
  const fill = new Float64Array(n);
  for (let x = 0; x < n; x++) {
    if (known[x] !== 0) continue;
    let f = 0;
    for (let j = 0; j < k; j++) {
      const L = blocks[j];
      const sMin = Math.max(0, x - L + 1);
      const sMax = Math.min(x, n - L);
      for (let s = sMin; s <= sMax; s++) {
        if (!segFillable(s, s + L)) continue;
        const pre = s === 0 ? (j === 0 ? 1 : 0) : cc[s * W + j];
        if (!pre) continue;
        const e = s + L - 1;
        const post = e === n - 1 ? (j + 1 === k ? 1 : 0) : cs[(e + 1) * W + j + 1];
        if (!post) continue;
        f = Math.min(COUNT_CAP, f + pre * post);
      }
    }
    fill[x] = f;
  }
  return { placements, fill };
}

// Enumerate all placements of a line consistent with `known` (only called when
// the count is small). Each placement is an Int8Array of 1/2 per cell.
function enumPlacements(n, blocks, known) {
  const out = [];
  const cur = new Int8Array(n).fill(2);
  const rec = (bi, pos) => {
    if (bi === blocks.length) {
      for (let i = pos; i < n; i++) if (known[i] === 1) return;
      out.push(Int8Array.from(cur));
      return;
    }
    const L = blocks[bi];
    let rest = 0;
    for (let j = bi + 1; j < blocks.length; j++) rest += blocks[j] + 1;
    for (let s = pos; s + L + rest <= n; s++) {
      let ok = true;
      for (let i = pos; i < s; i++) if (known[i] === 1) { ok = false; break; }
      if (!ok) break;
      for (let i = s; i < s + L; i++) if (known[i] === 2) { ok = false; break; }
      if (!ok) continue;
      if (s + L < n && known[s + L] === 1) continue; // separator cell must be empty
      for (let i = s; i < s + L; i++) cur[i] = 1;
      for (let i = pos; i < s; i++) cur[i] = 2;
      rec(bi + 1, s + L + 1);
      for (let i = s; i < s + L; i++) cur[i] = 2;
      if (known[s] === 1) break; // a filled cell at s forces the block to cover it
    }
  };
  rec(0, 0);
  return out;
}

function solvePuzzle(puz) {
  const { w, h, rows, cols } = puz;
  const N = w * h;
  const start = new Int8Array(N); // 0 unknown, 1 filled, 2 empty
  let nodes = 0;
  let budgetOut = false;
  let probesLeft = PROBE_BUDGET;

  // Work-queue propagation. `dirty` seeds the queue with line ids whose cells
  // changed since the last fixed point (null = all lines, used at the root).
  // Returns { status, changed } with status 'solved' | 'partial' |
  // 'contradiction' and changed the indices newly set by this call.
  function propagate(grid, dirty) {
    const inQ = new Uint8Array(h + w);
    const queue = [];
    const seed = dirty ?? Array.from({ length: h + w }, (_, i) => i);
    for (const i of seed) { queue.push(i); inQ[i] = 1; }
    const changed = [];
    let unknown = 0;
    for (let i = 0; i < N; i++) if (grid[i] === 0) unknown++;
    let qi = 0;
    while (qi < queue.length) {
      const id = queue[qi++];
      inQ[id] = 0;
      let isRow;
      let blocks;
      let n;
      let line;
      if (id < h) {
        isRow = true; blocks = rows[id]; n = w;
        line = new Int8Array(w);
        for (let c = 0; c < w; c++) line[c] = grid[id * w + c];
      } else {
        isRow = false; blocks = cols[id - h]; n = h;
        line = new Int8Array(h);
        for (let r = 0; r < h; r++) line[r] = grid[r * w + (id - h)];
      }
      const res = solveLine(n, blocks, line);
      if (res.contradiction) return { status: 'contradiction', changed };
      for (let i = 0; i < n; i++) {
        const f = res.forced[i];
        if (f === 0) continue;
        const idx = isRow ? id * w + i : i * w + (id - h);
        if (grid[idx] === 0) {
          grid[idx] = f;
          changed.push(idx);
          unknown--;
          const nid = isRow ? h + i : i;
          if (!inQ[nid]) { queue.push(nid); inQ[nid] = 1; }
        } else if (grid[idx] !== f) {
          return { status: 'contradiction', changed };
        }
      }
    }
    return { status: unknown === 0 ? 'solved' : 'partial', changed };
  }

  // Line ids that must be re-solved after the given cells changed: each
  // changed cell's own line and its crossing line.
  function dirtyOf(changed, ownLine) {
    const set = new Set([ownLine]);
    for (const idx of changed) {
      const r = (idx / w) | 0;
      const c = idx % w;
      set.add(r);
      set.add(h + c);
    }
    return [...set];
  }

  // Propagate + probe to a fixed point. Probing tries both values of unknown
  // cells with trial propagations; a contradicting value forces the other.
  // Only cells in lines that changed since they were last probed are
  // (re-)probed. `dirtyLines` seeds both phases (null = all lines, root call).
  // Returns 'solved' | 'partial' | 'contradiction'; mutates grid.
  function fullSolve(grid, dirtyLines) {
    let res = propagate(grid, dirtyLines);
    if (res.status !== 'partial') return res.status;
    const inPQ = new Uint8Array(N);
    const pqueue = [];
    const enqueueLine = (id) => {
      const isRow = id < h;
      const n = isRow ? w : h;
      for (let i = 0; i < n; i++) {
        const idx = isRow ? id * w + i : i * w + (id - h);
        if (grid[idx] === 0 && !inPQ[idx]) { pqueue.push(idx); inPQ[idx] = 1; }
      }
    };
    const seedLines = dirtyLines ?? Array.from({ length: h + w }, (_, i) => i);
    for (const id of seedLines) enqueueLine(id);
    let qi = 0;
    while (qi < pqueue.length) {
      const idx = pqueue[qi++];
      inPQ[idx] = 0;
      if (grid[idx] !== 0) continue;
      if (probesLeft <= 0) break; // probe budget spent: stay partial, branch
      const r = (idx / w) | 0;
      const c = idx % w;
      let forced = 0;
      for (const v of [1, 2]) {
        if (probesLeft <= 0) break;
        probesLeft--;
        const g2 = Int8Array.from(grid);
        g2[idx] = v;
        const st = propagate(g2, [r, h + c]);
        if (st.status === 'solved') { grid.set(g2); return 'solved'; }
        if (st.status === 'contradiction') { forced = 3 - v; break; }
      }
      if (forced) {
        grid[idx] = forced;
        const st2 = propagate(grid, [r, h + c]);
        if (st2.status !== 'partial') return st2.status;
        const touched = new Set([r, h + c]);
        for (const ch of st2.changed) {
          touched.add((ch / w) | 0);
          touched.add(h + (ch % w));
        }
        for (const id of touched) enqueueLine(id);
      }
    }
    let unk = 0;
    for (let i = 0; i < N; i++) if (grid[i] === 0) unk++;
    return unk === 0 ? 'solved' : 'partial';
  }

  // The line with the fewest unknown cells (most constrained), or null.
  function pickLine(grid) {
    let bestId = -1;
    let bestUnknown = Infinity;
    for (let id = 0; id < h + w; id++) {
      const isRow = id < h;
      const n = isRow ? w : h;
      let unk = 0;
      for (let i = 0; i < n; i++) {
        const v = isRow ? grid[id * w + i] : grid[i * w + (id - h)];
        if (v === 0) unk++;
      }
      if (unk > 0 && unk < bestUnknown) { bestUnknown = unk; bestId = id; }
    }
    if (bestId === -1) return null;
    const isRow = bestId < h;
    const n = isRow ? w : h;
    const line = new Int8Array(n);
    for (let i = 0; i < n; i++) {
      line[i] = isRow ? grid[bestId * w + i] : grid[i * w + (bestId - h)];
    }
    return { id: bestId, isRow, n, line };
  }

  function dfs(grid, dirty) {
    nodes++;
    if (nodes > NODE_BUDGET) { budgetOut = true; return null; }
    const status = fullSolve(grid, dirty);
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    // Branch on the most constrained line.
    const picked = pickLine(grid);
    if (!picked) return null; // should not happen on a partial grid
    const { id: bestId, isRow, n, line } = picked;
    const blocks = isRow ? rows[bestId] : cols[bestId - h];
    const { placements, fill } = countLine(n, blocks, line);
    if (placements <= 1) return null; // determined line; fullSolve missed it
    if (placements <= MAX_PLACEMENT_BRANCH) {
      const pls = enumPlacements(n, blocks, line);
      for (const pl of pls) {
        const g2 = Int8Array.from(grid);
        const changed = [];
        for (let i = 0; i < n; i++) {
          const idx = isRow ? bestId * w + i : i * w + (bestId - h);
          if (g2[idx] === 0) { g2[idx] = pl[i]; changed.push(idx); }
        }
        const r = dfs(g2, dirtyOf(changed, bestId));
        if (r) return r;
        if (budgetOut) return null;
      }
      return null;
    }
    // Branch on the unknown cell of that line whose fill/empty split is most
    // even (most informative); try the likelier value first.
    let cell = -1;
    let bestScore = Infinity;
    let tryFilledFirst = true;
    for (let i = 0; i < n; i++) {
      if (line[i] !== 0) continue;
      const f = fill[i];
      const e = placements - f;
      const score = Math.abs(f - e);
      if (score < bestScore) {
        bestScore = score;
        cell = i;
        tryFilledFirst = f >= e;
      }
    }
    const idx = isRow ? bestId * w + cell : cell * w + (bestId - h);
    for (const v of tryFilledFirst ? [1, 2] : [2, 1]) {
      const g2 = Int8Array.from(grid);
      g2[idx] = v;
      const r = dfs(g2, dirtyOf([idx], bestId));
      if (r) return r;
      if (budgetOut) return null;
    }
    return null;
  }

  const solved = dfs(start, null);
  const grid = solved ?? start;
  // Deterministic fallback: unknowns become empty (valid format, scores 0).
  const out = [];
  for (let r = 0; r < h; r++) {
    let s = '';
    for (let c = 0; c < w; c++) s += grid[r * w + c] === 1 ? '#' : '.';
    out.push(s);
  }
  return { text: out.join('\n') + '\n', solved: !!solved, nodes };
}

function verify(puz, text) {
  const lines = text.split('\n');
  while (lines.length && lines[lines.length - 1] === '') lines.pop();
  if (lines.length !== puz.h) return false;
  const grid = lines.map((l) => l.split('').map((ch) => (ch === '#' ? 1 : 0)));
  const cluesOfLine = (arr) => {
    const out = [];
    let run = 0;
    for (const v of arr) {
      if (v) run++;
      else if (run) { out.push(run); run = 0; }
    }
    if (run) out.push(run);
    return out;
  };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < puz.h; r++) {
    if (lines[r].length !== puz.w || !eq(cluesOfLine(grid[r]), puz.rows[r])) return false;
  }
  for (let c = 0; c < puz.w; c++) {
    const col = grid.map((row) => row[c]);
    if (!eq(cluesOfLine(col), puz.cols[c])) return false;
  }
  return true;
}

for (const id of readdirSync(I).sort()) {
  const puz = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { text, solved } = solvePuzzle(puz);
  if (solved && !verify(puz, text)) throw new Error('internal: produced grid fails verification for ' + id);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), text);
}
