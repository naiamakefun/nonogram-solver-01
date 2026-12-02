// Nonogram solver. v1 (this session's builder) wrote the exact line
// solver and DFS from scratch; v2 (a later session of the same entry)
// iterates on it: iterated cell probing to a fixed point sits between
// propagation and the DFS (placement-level probing was tried and removed:
// 0 eliminations — see REPORT-nonogram-01-v2.md). Exact line solving by
// forward/backward DP over placements, to a fixed point, then
// deterministic backtracking: branch over a whole line's placements
// (single-cell branching as fallback). No clock, no randomness: every
// budget is a work counter, so two runs write identical bytes.
// One file, no dependencies, plain JavaScript in main.ts (Node 22).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function parsePuzzle(text) {
  const lines = text.split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (s) => {
    s = (s ?? '0').trim();
    return s === '0' || s === '' ? [] : s.split(/\s+/).map(Number);
  };
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

// Line solver: states are gaps G_j (0..m, j blocks done and last cell
// empty or start), H_j (block j just finished: next cell must be empty),
// and block cells B_{j,t} (1 <= t < clue[j]: t cells of block j
// consumed). The gap-to-block step consumes the block's first cell, so
// it lands on B_{j,1} (or straight in H_{j+1} for a block of length 1).
const lineCache = new Map();
function lineInfo(clue) {
  const key = clue.join(',');
  let info = lineCache.get(key);
  if (info) return info;
  const m = clue.length;
  const pref = new Int32Array(m + 1);
  for (let j = 0; j < m; j++) pref[j + 1] = pref[j] + clue[j];
  const S = m + 1 + pref[m];
  const t0 = new Int16Array(S).fill(-1);
  const t1 = new Int16Array(S).fill(-1);
  for (let j = 0; j <= m; j++) t0[j] = j;
  for (let j = 1; j <= m; j++) t0[m + j] = j;
  for (let j = 0; j < m; j++) {
    // B_{j,1} sits at base + (pref[j]-j): pref counts all cells of earlier
    // blocks, but each earlier block contributes only clue-1 B states.
    t1[j] = clue[j] === 1 ? m + 1 + j : 2 * m + 1 + pref[j] - j;
  }
  for (let j = 0; j < m; j++) {
    for (let t = 1; t < clue[j]; t++) {
      const s = 2 * m + 1 + pref[j] - j + t - 1;
      t1[s] = t + 1 < clue[j] ? s + 1 : m + 1 + j;
    }
  }
  info = { m, pref, S, t0, t1 };
  lineCache.set(key, info);
  return info;
}

const MAXN = 80, MAXS = 160;
const fwdBuf = new Uint8Array((MAXN + 1) * MAXS);
const bwdBuf = new Uint8Array((MAXN + 1) * MAXS);

// Exact per-cell forced values for one line. known: Int8Array length n
// (-1 unknown, 0 empty, 1 filled). Returns Int8Array forced (length n,
// -1 still unknown) or null when no placement is consistent.
function solveLine(clue, known, n) {
  const { m, S, t0, t1 } = lineInfo(clue);
  const fwd = fwdBuf, bwd = bwdBuf;
  fwd.fill(0, 0, (n + 1) * S);
  bwd.fill(0, 0, (n + 1) * S);
  fwd[0] = 1;
  for (let i = 0; i < n; i++) {
    const kv = known[i];
    const base = i * S, nxt = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      if (kv !== 1) { const ns = t0[s]; if (ns >= 0) fwd[nxt + ns] = 1; }
      if (kv !== 0) { const ns = t1[s]; if (ns >= 0) fwd[nxt + ns] = 1; }
    }
  }
  // Accepting: all blocks placed and the line ended in a gap (G_m), or
  // the last block ended exactly at the last cell (H_m).
  if (!fwd[n * S + m] && !fwd[n * S + 2 * m]) return null;
  bwd[n * S + m] = 1;
  bwd[n * S + 2 * m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const kv = known[i];
    const base = i * S, nxt = (i + 1) * S;
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (kv !== 1) { const ns = t0[s]; if (ns >= 0 && bwd[nxt + ns]) ok = 1; }
      if (!ok && kv !== 0) { const ns = t1[s]; if (ns >= 0 && bwd[nxt + ns]) ok = 1; }
      bwd[base + s] = ok;
    }
  }
  const forced = new Int8Array(n).fill(-1);
  for (let i = 0; i < n; i++) {
    const kv = known[i];
    if (kv >= 0) { forced[i] = kv; continue; }
    const base = i * S, nxt = (i + 1) * S;
    let can0 = 0, can1 = 0;
    for (let s = 0; s < S; s++) {
      if (!fwd[base + s]) continue;
      const n0 = t0[s], n1 = t1[s];
      if (!can0 && n0 >= 0 && bwd[nxt + n0]) can0 = 1;
      if (!can1 && n1 >= 0 && bwd[nxt + n1]) can1 = 1;
      if (can0 && can1) break;
    }
    if (!can0 && !can1) return null;
    forced[i] = can1 && !can0 ? 1 : (!can1 && can0 ? 0 : -1);
  }
  return forced;
}

// All placements of clue on a line consistent with known, up to cap+1.
// Each placement is an Int32Array of block start positions.
function enumPlacements(clue, known, n, cap) {
  const { m, pref } = lineInfo(clue);
  const out = [];
  const starts = new Int32Array(m);
  function rec(j, lo) {
    if (out.length > cap) return;
    if (j === m) {
      const from = m > 0 ? lo - 1 : 0;
      for (let c = from; c < n; c++) if (known[c] === 1) return;
      out.push(starts.slice());
      return;
    }
    if (j > 0 && known[lo - 1] === 1) return;
    const len = clue[j];
    const span = (pref[m] - pref[j]) + (m - j - 1);
    const last = n - span;
    for (let s = lo; s <= last; s++) {
      let ok = true;
      for (let c = lo; c < s; c++) if (known[c] === 1) { ok = false; break; }
      if (ok) for (let c = s; c < s + len; c++) if (known[c] === 0) { ok = false; break; }
      if (!ok) continue;
      starts[j] = s;
      rec(j + 1, s + len + 1);
      if (out.length > cap) return;
    }
  }
  rec(0, 0);
  return out;
}

function clueOf(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verifyGrid(puzzle, grid) {
  const { w, h, rows, cols } = puzzle;
  const line = new Int8Array(Math.max(w, h));
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) line[x] = grid[y * w + x];
    const got = clueOf(line.subarray(0, w));
    if (got.length !== rows[y].length || got.some((v, i) => v !== rows[y][i])) return false;
  }
  for (let x = 0; x < w; x++) {
    for (let y = 0; y < h; y++) line[y] = grid[y * w + x];
    const got = clueOf(line.subarray(0, h));
    if (got.length !== cols[x].length || got.some((v, i) => v !== cols[x][i])) return false;
  }
  return true;
}

function solveInstance(puzzle, nodeBudget) {
  const { w, h, rows, cols } = puzzle;
  const grid = new Int8Array(w * h).fill(-1);
  let unknown = w * h;
  const colTmp = new Int8Array(MAXN);
  const q = [];
  const inQ = new Uint8Array(h + w);
  function enqueue(code) { if (!inQ[code]) { inQ[code] = 1; q.push(code); } }
  function seedCell(y, x) { enqueue(y); enqueue(h + x); }
  function seedAll() { for (let i = 0; i < h + w; i++) enqueue(i); }

  // Propagate queued lines to a fixed point. Returns false on contradiction.
  function propagate() {
    let head = 0;
    while (head < q.length) {
      const code = q[head++];
      inQ[code] = 0;
      let forced;
      if (code < h) {
        forced = solveLine(rows[code], grid.subarray(code * w, (code + 1) * w), w);
        if (forced === null) { q.length = 0; inQ.fill(0); return false; }
        for (let i = 0; i < w; i++) {
          const v = forced[i];
          if (v >= 0 && grid[code * w + i] === -1) {
            grid[code * w + i] = v; unknown--;
            seedCell(code, i);
          }
        }
      } else {
        const x = code - h;
        for (let y = 0; y < h; y++) colTmp[y] = grid[y * w + x];
        forced = solveLine(cols[x], colTmp, h);
        if (forced === null) { q.length = 0; inQ.fill(0); return false; }
        for (let i = 0; i < h; i++) {
          const v = forced[i];
          if (v >= 0 && grid[i * w + x] === -1) {
            grid[i * w + x] = v; unknown--;
            seedCell(i, x);
          }
        }
      }
    }
    q.length = 0;
    return true;
  }

  // Snapshot/restore for probing trials (grid + unknown count; the
  // propagation queue is empty or cleared alongside).
  function snapshot() { return { g: grid.slice(), u: unknown }; }
  function restore(s) { grid.set(s.g); unknown = s.u; q.length = 0; inQ.fill(0); }

  // Trial: set one cell and propagate. Returns false on contradiction.
  // The grid is restored before returning.
  function trialValue(y, x, v) {
    const s = snapshot();
    grid[y * w + x] = v; unknown--;
    seedCell(y, x);
    const ok = propagate();
    restore(s);
    return ok;
  }

  // v2: cell probing to a fixed point. For every unknown cell, try both
  // values with full propagation; a contradiction in one direction fixes
  // the cell to the other value. Passes repeat until a pass fixes nothing.
  // Bounded by a trial counter, never the clock.
  function probeCells(trialBudget) {
    let trials = 0, totalFixed = 0;
    for (;;) {
      let fixedThisPass = 0;
      for (let y = 0; y < h; y++) {
        for (let x = 0; x < w; x++) {
          if (grid[y * w + x] !== -1) continue;
          if (trials + 2 > trialBudget) return { fixed: totalFixed, exhausted: true };
          trials += 2;
          if (!trialValue(y, x, 1)) {
            grid[y * w + x] = 0; unknown--; totalFixed++; fixedThisPass++;
            seedCell(y, x);
            if (!propagate()) return { fixed: totalFixed, contradiction: true };
            continue;
          }
          if (!trialValue(y, x, 0)) {
            grid[y * w + x] = 1; unknown--; totalFixed++; fixedThisPass++;
            seedCell(y, x);
            if (!propagate()) return { fixed: totalFixed, contradiction: true };
          }
        }
      }
      if (fixedThisPass === 0) return { fixed: totalFixed, exhausted: false };
    }
  }

  function lineUnknowns(isRow, idx) {
    let n = 0;
    if (isRow) for (let x = 0; x < w; x++) if (grid[idx * w + x] === -1) n++;
    else for (let y = 0; y < h; y++) if (grid[y * w + idx] === -1) n++;
    return n;
  }
  function lineKnown(isRow, idx, out) {
    if (isRow) { for (let x = 0; x < w; x++) out[x] = grid[idx * w + x]; return w; }
    for (let y = 0; y < h; y++) out[y] = grid[y * w + idx];
    return h;
  }
  function applyPlacement(isRow, idx, clue, starts) {
    const n = isRow ? w : h;
    const m = clue.length;
    const vals = new Int8Array(n).fill(0);
    for (let j = 0; j < m; j++) {
      for (let c = starts[j]; c < starts[j] + clue[j]; c++) vals[c] = 1;
    }
    const changed = [];
    for (let i = 0; i < n; i++) {
      const y = isRow ? idx : i, x = isRow ? i : idx;
      if (grid[y * w + x] === -1) {
        grid[y * w + x] = vals[i]; unknown--;
        changed.push([y, x]);
      }
    }
    return changed;
  }

  // Pick a branch: the line with the fewest placements in [2, 33], else a
  // single cell on the most constrained line. Returns null when solved.
  function chooseBranch() {
    const cands = [];
    for (let y = 0; y < h; y++) {
      const u = lineUnknowns(true, y);
      if (u > 0) cands.push([u, 0, y]);
    }
    for (let x = 0; x < w; x++) {
      const u = lineUnknowns(false, x);
      if (u > 0) cands.push([u, 1, x]);
    }
    if (cands.length === 0) return null;
    cands.sort((a, b) => (a[0] - b[0]) || (a[1] - b[1]) || (a[2] - b[2]));
    const known = new Int8Array(MAXN);
    let best = null;
    const tried = Math.min(10, cands.length);
    for (let k = 0; k < tried; k++) {
      const [, isCol, idx] = cands[k];
      const isRow = isCol === 0;
      const n = lineKnown(isRow, idx, known);
      const clue = isRow ? rows[idx] : cols[idx];
      const pls = enumPlacements(clue, known, n, 33);
      if (pls.length >= 1 && pls.length <= 33) {
        if (!best || pls.length < best.placements.length) {
          best = { isRow, idx, clue, placements: pls };
          if (pls.length <= 2) break;
        }
      }
    }
    if (best) return best;
    // Fallback: first unknown cell of the most constrained line, FILLED first.
    const [, isCol, idx] = cands[0];
    const isRow = isCol === 0;
    if (isRow) {
      for (let x = 0; x < w; x++) if (grid[idx * w + x] === -1) return { cell: [idx, x] };
    } else {
      for (let y = 0; y < h; y++) if (grid[y * w + idx] === -1) return { cell: [y, idx] };
    }
    return null;
  }

  // Iterative depth-first search (explicit stack: the recursive form
  // overflows the call stack on deep guess paths in the big tiers).
  function search(budget) {
    if (unknown === 0) return true;
    const stack = [];
    function enterLevel() {
      if (budget.nodes <= 0) return false;
      budget.nodes--;
      const br = chooseBranch();
      if (br === null) return false;
      const children = br.placements ? br.placements : [1, 0];
      stack.push({ saved: grid.slice(), savedUnknown: unknown, branch: br, children, next: 0 });
      return true;
    }
    function applyChild(br, child) {
      if (br.placements) {
        const changed = applyPlacement(br.isRow, br.idx, br.clue, child);
        for (const [y, x] of changed) seedCell(y, x);
      } else {
        const [by, bx] = br.cell;
        grid[by * w + bx] = child; unknown--;
        seedCell(by, bx);
      }
    }
    function resetTo(saved, savedUnknown) {
      grid.set(saved);
      unknown = savedUnknown;
      q.length = 0;
      inQ.fill(0);
    }
    if (!enterLevel()) return false;
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      if (top.next >= top.children.length) {
        resetTo(top.saved, top.savedUnknown);
        stack.pop();
        continue;
      }
      const child = top.children[top.next++];
      resetTo(top.saved, top.savedUnknown);
      applyChild(top.branch, child);
      if (!propagate()) continue;
      if (unknown === 0) return true;
      if (!enterLevel()) return false;
    }
    return false;
  }

  seedAll();
  if (!propagate()) return { grid: new Int8Array(w * h).fill(0), solved: false, nodes: 0 };
  const fallback = grid.slice();
  // v2 probing phase, bounded by a trial counter (never the clock): cell
  // probing to a fixed point. (Placement-level probing was implemented,
  // measured, and removed: it eliminated 0 placements on every unsolved
  // practice instance — each big-tier line holds >5000 placements — so it
  // cost time and bytes and bought nothing.) The fallback is the
  // post-probing grid: sound, and strictly more determined than the
  // pre-probing one.
  const cellProbe = probeCells(60000);
  if (cellProbe.contradiction) return { grid: fallback, solved: false, nodes: 0 };
  const postProbe = grid.slice();
  const budget = { nodes: nodeBudget };
  const ok = search(budget);
  const used = nodeBudget - budget.nodes;
  if (ok && verifyGrid(puzzle, grid)) return { grid, solved: true, nodes: used };
  return { grid: postProbe, solved: false, nodes: used };
}

function gridText(puzzle, grid) {
  const { w, h } = puzzle;
  const lines = [];
  for (let y = 0; y < h; y++) {
    let s = '';
    for (let x = 0; x < w; x++) s += grid[y * w + x] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

for (const id of readdirSync(IN).sort()) {
  let puzzle = null;
  try {
    puzzle = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
  } catch { /* input missing or malformed: leave unanswered */ }
  mkdirSync(join(OUT, id), { recursive: true });
  if (!puzzle) continue;
  const cells = puzzle.w * puzzle.h;
  // Budgets are sized so the whole set finishes far inside the 60 s wall.
  // The big tiers do not solve at any tested budget (up to 200k nodes),
  // so they get a small attempt budget and a fast fallback grid; every
  // instance must still be answered.
  const budget = cells <= 900 ? 500 : cells <= 2500 ? 1000 : 300;
  const { grid } = solveInstance(puzzle, budget);
  writeFileSync(join(OUT, id, 'solution.txt'), gridText(puzzle, grid));
}
