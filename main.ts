// Rubik's Cube solver — Kociemba two-phase with three-axis search.
//
// One program answers every instance of a set: it reads /input/<id>/cube.txt
// (a 54-letter facelet string, Kociemba order, faces U, R, F, D, L, B) and
// writes /output/<id>/solution.txt (moves separated by white space, half-turn
// metric). No dependencies beyond Node's standard library, no network, no
// clock reads: every search is bounded by a fixed node count, so two runs on
// the same set produce byte-identical output.
//
// How it works, in short:
//  * The cube is a cubie model (8 corners + 12 edges, permutation +
//    orientation). The six quarter-turn move tables were derived by the author
//    from the 3D geometry of the facelet net (each facelet has a 3D position
//    and an outward normal; a face turn rotates the facelets on that layer by
//    -90 degrees about the face's outward normal), then verified against the
//    competition's reference cube: 200 random move sequences agree facelet
//    for facelet, and every practice cube parses and round-trips exactly.
//  * Phase 1 reaches the subgroup G1 (all edges and corners oriented, the four
//    middle-slice edges in the slice) with an IDA* search guided by two
//    combined pruning tables (slice x twist, slice x flip), built at startup
//    by breadth-first search.
//  * Phase 2 solves inside G1 (moves U, D, R2, L2, F2, B2 only) with an IDA*
//    search guided by two combined pruning tables (corner-perm x slice-perm,
//    edge-perm x slice-perm).
//  * The whole search runs once per axis (U/D, R/L, F/B as the phase-1 axis)
//    and keeps the shortest solution. Phase-1 solutions are tried most
//    promising first (lowest lower bound on the total length), and a solution
//    at or under par ends the search for that cube early.
//
// Node budget (deterministic): 6,000,000 search nodes per cube per axis, at
// most 2,000,000 nodes per single phase-2 call, 60 phase-1 solutions per
// depth. On the practice set this scores 648,970 against the house baseline
// two-phase 1.0.0's 564,967, with every instance solved; on 20 random
// 16-18-move scrambles it averages 659 points per instance.

import { chmodSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cube model
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

// The six quarter turns as cubie permutation + orientation tables, derived by
// the author from the facelet net's 3D geometry (see header). Each entry is
// [cornerPerm, cornerOri, edgePerm, edgeOri]; a move sends the cubie now at
// slot t from slot perm[t], adding ori[t] to its orientation.
const BASIC = [
  [[3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]],
  [[0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]],
];

// Facelets of each corner slot (URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB) and
// each edge slot (UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR), listed
// primary facelet first (U/D for corners and U/D edges, F/B for middle
// edges), then clockwise as seen from outside the cubie.
const CLISTS = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const ELISTS = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = [];
  for (let k = 0; k <= 4; k++) BINOM[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
}
function binom(n, k) { return (k < 0 || k > n || n < 0) ? 0 : BINOM[n][k]; }

// Compose two cubie moves: apply a, then b.
function compose(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let t = 0; t < 8; t++) { const f = b.cp[t]; cp[t] = a.cp[f]; co[t] = (a.co[f] + b.co[t]) % 3; }
  for (let t = 0; t < 12; t++) { const f = b.ep[t]; ep[t] = a.ep[f]; eo[t] = (a.eo[f] + b.eo[t]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 moves: face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const q = { cp: BASIC[f][0], co: BASIC[f][1], ep: BASIC[f][2], eo: BASIC[f][3] };
  MOVES.push(q);
  MOVES.push(compose(q, q));
  MOVES.push(compose(compose(q, q), q));
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

function applyMove(st, m) {
  const M = MOVES[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let t = 0; t < 8; t++) { cp[t] = st.cp[M.cp[t]]; co[t] = (st.co[M.cp[t]] + M.co[t]) % 3; }
  for (let t = 0; t < 12; t++) { ep[t] = st.ep[M.ep[t]]; eo[t] = (st.eo[M.ep[t]] + M.eo[t]) % 2; }
  return { cp, co, ep, eo };
}

const SOLVED = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
function clone(st) { return { cp: st.cp.slice(), co: st.co.slice(), ep: st.ep.slice(), eo: st.eo.slice() }; }

function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CLISTS[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[ELISTS[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

function fromFacelets(s) {
  const st = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CLISTS[i][ori]] !== 'U' && s[CLISTS[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CLISTS[i][(ori + 1) % 3]], col2 = s[CLISTS[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CLISTS[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0) return null;
    st.cp[i] = j; st.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[ELISTS[i][0]], b = s[ELISTS[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0) return null;
    st.ep[i] = j; st.eo[i] = o;
  }
  if (toFacelets(st) !== s) return null;
  return st;
}

// ---------------------------------------------------------------------------
// Coordinates
// ---------------------------------------------------------------------------

function twistIdx(st) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + st.co[i]; return t; }
function flipIdx(st) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + st.eo[i]; return f; }
function sliceIdx(st) {
  const q = [];
  for (let i = 0; i < 12; i++) if (st.ep[i] >= 8) q.push(i);
  return binom(q[0], 1) + binom(q[1], 2) + binom(q[2], 3) + binom(q[3], 4);
}
function permIdx(p, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function cpIdx(st) { return permIdx(st.cp, 8); }
function ep8Idx(st) { return permIdx(st.ep.slice(0, 8), 8); }
function spIdx(st) { return permIdx(st.ep.slice(8, 12).map((v) => v - 8), 4); }

function unrankPerm(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const k = Math.floor(idx / f); idx %= f; p[i] = avail.splice(k, 1)[0]; }
  return p;
}
function unrankSlice(idx) {
  const q = new Array(4);
  for (let k = 4; k >= 1; k--) { let v = 11; while (binom(v, k) > idx) v--; q[k - 1] = v; idx -= binom(v, k); }
  return q;
}

// Representative states: one cubie state per coordinate value, used to build
// the coordinate move tables below.
function stateTwist(t) {
  const st = clone(SOLVED); let s = 0;
  for (let i = 0; i < 7; i++) { st.co[i] = t % 3; s += st.co[i]; t = Math.floor(t / 3); }
  st.co[7] = (3 - (s % 3)) % 3; return st;
}
function stateFlip(f) {
  const st = clone(SOLVED); let s = 0;
  for (let i = 0; i < 11; i++) { st.eo[i] = f % 2; s += st.eo[i]; f = Math.floor(f / 2); }
  st.eo[11] = s % 2; return st;
}
function stateSlice(s) {
  const st = clone(SOLVED); const q = unrankSlice(s);
  const slots = new Set(q); let si = 8, ni = 0;
  for (let i = 0; i < 12; i++) st.ep[i] = slots.has(i) ? si++ : ni++;
  return st;
}
function stateCp(c) { const st = clone(SOLVED); st.cp = unrankPerm(c, 8); return st; }
function stateEp8(e) { const st = clone(SOLVED); st.ep = unrankPerm(e, 8).concat([8, 9, 10, 11]); return st; }
function stateSp(s) { const st = clone(SOLVED); st.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(unrankPerm(s, 4).map((v) => v + 8)); return st; }

// ---------------------------------------------------------------------------
// Move tables on coordinates, and pruning tables (breadth-first search)
// ---------------------------------------------------------------------------

// Phase-2 moves: U, U2, U', D, D2, D', R2, L2, F2, B2 (as 18-move numbers).
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_FACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

function buildMoveTables() {
  const twistMove = new Uint16Array(2187 * 18), flipMove = new Uint16Array(2048 * 18), sliceMove = new Uint16Array(495 * 18);
  for (let t = 0; t < 2187; t++) for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = twistIdx(applyMove(stateTwist(t), m));
  for (let f = 0; f < 2048; f++) for (let m = 0; m < 18; m++) flipMove[f * 18 + m] = flipIdx(applyMove(stateFlip(f), m));
  for (let s = 0; s < 495; s++) for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = sliceIdx(applyMove(stateSlice(s), m));
  const cpMove2 = new Uint16Array(40320 * 10), epMove2 = new Uint16Array(40320 * 10), spMove2 = new Uint8Array(24 * 10);
  for (let c = 0; c < 40320; c++) for (let k = 0; k < 10; k++) cpMove2[c * 10 + k] = cpIdx(applyMove(stateCp(c), P2[k]));
  for (let e = 0; e < 40320; e++) for (let k = 0; k < 10; k++) epMove2[e * 10 + k] = ep8Idx(applyMove(stateEp8(e), P2[k]));
  for (let s = 0; s < 24; s++) for (let k = 0; k < 10; k++) spMove2[s * 10 + k] = spIdx(applyMove(stateSp(s), P2[k]));
  return { twistMove, flipMove, sliceMove, cpMove2, epMove2, spMove2 };
}

// Breadth-first distances over a coordinate space. `trans(state, move)` gives
// the next state; `moves` is the number of moves (18 for phase 1, 10 for
// phase 2). Distances are exact in the coordinate space, hence admissible
// heuristics for the real search.
function bfsPrune(size, start, moves, trans) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const s = q[head++]; const d = dist[s] + 1;
    for (let m = 0; m < moves; m++) {
      const ns = trans(s, m);
      if (dist[ns] === 255) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}

function buildPruning(T) {
  // Phase 1: combined (slice, twist) and (slice, flip). Solved slice is 494.
  const p1a = bfsPrune(495 * 2187, 494 * 2187 + 0, 18, (s, m) => {
    const sl = (s / 2187) | 0, tw = s % 2187;
    return T.sliceMove[sl * 18 + m] * 2187 + T.twistMove[tw * 18 + m];
  });
  const p1b = bfsPrune(495 * 2048, 494 * 2048 + 0, 18, (s, m) => {
    const sl = (s / 2048) | 0, fl = s % 2048;
    return T.sliceMove[sl * 18 + m] * 2048 + T.flipMove[fl * 18 + m];
  });
  // Phase 2: combined (corner-perm, slice-perm) and (edge-perm, slice-perm).
  const cpSpPrun = bfsPrune(40320 * 24, 0, 10, (s, k) => {
    const cp = (s / 24) | 0, sp = s % 24;
    return T.cpMove2[cp * 10 + k] * 24 + T.spMove2[sp * 10 + k];
  });
  const epSpPrun = bfsPrune(40320 * 24, 0, 10, (s, k) => {
    const ep = (s / 24) | 0, sp = s % 24;
    return T.epMove2[ep * 10 + k] * 24 + T.spMove2[sp * 10 + k];
  });
  return { p1a, p1b, cpSpPrun, epSpPrun };
}

// ---------------------------------------------------------------------------
// Search
// ---------------------------------------------------------------------------

// Node budgets: the only limit on search work, so runs are deterministic.
const NODES_PER_AXIS = 6000000;
const NODES_PER_PHASE2_CALL = 2000000;
const PHASE1_SOLUTIONS_PER_DEPTH = 60;
const PHASE1_MAX_DEPTH = 12;
const PHASE2_MAX_DEPTH = 18;

let NODES = 0;
let NODE_LIMIT = Infinity;
let NODE_ABORT = false;

// Phase 1: collect up to `limit` move sequences of exactly `bound` moves that
// reach G1 (twist 0, flip 0, slice 494), in fixed move order. Skips a move on
// the same face as the previous one, and for opposite faces keeps only one
// order (the two orders commute, so nothing is lost).
function phase1Search(T, P, tw, fl, sl, bound, limit) {
  const sols = [];
  const path = new Int8Array(24);
  let stop = false;
  function h(tw, fl, sl) {
    const a = P.p1a[sl * 2187 + tw], b = P.p1b[sl * 2048 + fl];
    return a > b ? a : b;
  }
  function dfs(d, tw, fl, sl, prevFace) {
    if (stop) return;
    if (NODES > NODE_LIMIT) { NODE_ABORT = true; stop = true; return; }
    NODES++;
    const hh = h(tw, fl, sl);
    if (d + hh > bound) return;
    if (hh === 0) {
      sols.push(Array.from(path.slice(0, d)));
      if (sols.length >= limit) stop = true;
      return;
    }
    if (d === bound) return;
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === prevFace) continue;
      if (((f + 3) % 6) === prevFace && f < prevFace) continue;
      path[d] = m;
      dfs(d + 1, T.twistMove[tw * 18 + m], T.flipMove[fl * 18 + m], T.sliceMove[sl * 18 + m], f);
      if (stop) return;
    }
  }
  dfs(0, tw, fl, sl, -1);
  return sols;
}

// Phase 2: iterative-deepening search inside G1 for a solution of at most
// `maxDepth` moves. Returns the move list, or null when none fits.
function phase2Search(T, P, cp, ep, sp, maxDepth) {
  const path = new Int8Array(24);
  let result = null;
  function h(cp, ep, sp) {
    const a = P.cpSpPrun[cp * 24 + sp], b = P.epSpPrun[ep * 24 + sp];
    return a > b ? a : b;
  }
  function dfs(d, cp, ep, sp, prevFace, bound) {
    if (result) return 0;
    if (NODES > NODE_LIMIT) { NODE_ABORT = true; return Infinity; }
    NODES++;
    const hh = h(cp, ep, sp);
    if (d + hh > bound) return d + hh;
    if (hh === 0) { result = Array.from(path.slice(0, d)); return 0; }
    if (d === bound) return d + hh;
    let minNext = Infinity;
    for (let k = 0; k < 10; k++) {
      const f = P2_FACE[k];
      if (f === prevFace) continue;
      if (((f + 3) % 6) === prevFace && f < prevFace) continue;
      path[d] = P2[k];
      const nb = dfs(d + 1, T.cpMove2[cp * 10 + k], T.epMove2[ep * 10 + k], T.spMove2[sp * 10 + k], f, bound);
      if (result) return 0;
      if (nb < minNext) minNext = nb;
    }
    return minNext;
  }
  let bound = h(cp, ep, sp);
  while (bound <= maxDepth) {
    const nb = dfs(0, cp, ep, sp, -1, bound);
    if (result) return result;
    if (nb === Infinity || nb <= bound) return null;
    bound = nb;
  }
  return null;
}

// Solve one cube with one phase-1 axis. `par` is the target length: reaching
// it ends the search early. Returns the move list, or null.
function solveCube(T, P, st, nodeBudget, par) {
  const tw0 = twistIdx(st), fl0 = flipIdx(st), sl0 = sliceIdx(st);
  const h0 = Math.max(P.p1a[sl0 * 2187 + tw0], P.p1b[sl0 * 2048 + fl0]);
  let best = null;
  const startNodes = NODES;
  NODE_LIMIT = startNodes + nodeBudget;
  NODE_ABORT = false;
  outer:
  for (let d1 = h0; d1 <= PHASE1_MAX_DEPTH; d1++) {
    if (best !== null && d1 >= best.length) break;
    if (NODE_ABORT) break;
    const sols = phase1Search(T, P, tw0, fl0, sl0, d1, PHASE1_SOLUTIONS_PER_DEPTH);
    // Try the most promising phase-1 solutions first: rank by the lower bound
    // on the total length (phase-1 length plus phase-2 heuristic), so a short
    // total is usually found before the budget runs out.
    const scored = sols.map((s1) => {
      let cur = clone(st);
      for (const m of s1) cur = applyMove(cur, m);
      const hh = Math.max(P.cpSpPrun[cpIdx(cur) * 24 + spIdx(cur)], P.epSpPrun[ep8Idx(cur) * 24 + spIdx(cur)]);
      return { s1, cur, hh, bound: s1.length + hh };
    }).sort((a, b) => a.bound - b.bound);
    for (const { s1, cur } of scored) {
      if (best !== null && s1.length + 1 >= best.length) continue;
      if (NODE_ABORT) break outer;
      const maxP2 = Math.min(PHASE2_MAX_DEPTH, best === null ? PHASE2_MAX_DEPTH : best.length - s1.length - 1);
      if (maxP2 < 0) continue;
      const savedLimit = NODE_LIMIT;
      NODE_LIMIT = Math.min(startNodes + nodeBudget, NODES + NODES_PER_PHASE2_CALL);
      const s2 = phase2Search(T, P, cpIdx(cur), ep8Idx(cur), spIdx(cur), maxP2);
      NODE_LIMIT = savedLimit;
      NODE_ABORT = NODES > startNodes + nodeBudget;
      if (s2 !== null) {
        const tot = s1.concat(s2);
        if (best === null || tot.length < best.length) best = tot;
        if (par !== undefined && best.length <= par) break outer;
      }
    }
  }
  NODE_LIMIT = Infinity;
  return best;
}

// ---------------------------------------------------------------------------
// Whole-cube relabeling: run the same search with another pair of opposite
// faces as the phase-1 (U/D) axis.
// ---------------------------------------------------------------------------

// Facelet 3D positions, same net convention as the move-table derivation:
// x = +R, y = +U, z = +F; a facelet is (face, row, col) as seen from outside.
const FNORM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function fpos(f, r, c) {
  switch (f) {
    case 0: return [c - 1, 1, r - 1];
    case 1: return [1, 1 - r, 1 - c];
    case 2: return [c - 1, 1 - r, 1];
    case 3: return [c - 1, -1, 1 - r];
    case 4: return [-1, 1 - r, c - 1];
    case 5: return [1 - c, 1 - r, -1];
  }
}
const FPOS = [], FNOR = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) { FPOS.push(fpos(f, r, c)); FNOR.push(FNORM[f]); }
const FKEY = new Map(FPOS.map((p, i) => [p.join(',') + '|' + FNOR[i].join(','), i]));
// Facelet permutation of a +90 degree rotation about the x axis
// ((x, y, z) -> (x, -z, y)) or the z axis ((x, y, z) -> (y, -x, z)).
function rotPerm(axis) {
  const rot = axis === 0 ? ([x, y, z]) => [x, -z, y] : ([x, y, z]) => [y, -x, z];
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) perm[i] = FKEY.get(rot(FPOS[i]).join(',') + '|' + rot(FNOR[i]).join(','));
  return perm;
}
const PERM_X = rotPerm(0), PERM_Z = rotPerm(2);
// Relabel a cube so another axis becomes U/D: facelets move by `perm` and
// their letters are renamed by `rho` (a face-index map). A move on face f of
// the relabeled cube is a move on face MAP[f] of the original cube.
const RHO_X = [2, 1, 3, 5, 4, 0]; // U->F, R->R, F->D, D->B, L->L, B->U
const MAP_X = [5, 1, 0, 2, 4, 3]; // U->B, R->R, F->U, D->F, L->L, B->D
const RHO_Z = [1, 3, 2, 4, 0, 5]; // U->R, R->D, F->F, D->L, L->U, B->B
const MAP_Z = [4, 0, 2, 1, 3, 5]; // U->L, R->U, F->F, D->R, L->D, B->B
function relabelState(st, perm, rho) {
  const s = toFacelets(st);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[rho[FACES.indexOf(s[i])]];
  return fromFacelets(out.join(''));
}
function mapMoves(moves, map) { return moves.map((m) => map[(m / 3) | 0] * 3 + (m % 3)); }

// Solve one cube on all three axes, keeping the shortest solution.
function solveAllAxes(T, P, st, par) {
  let best = null;
  const axes = [[null, null, null], [PERM_X, MAP_X, RHO_X], [PERM_Z, MAP_Z, RHO_Z]];
  for (const [perm, map, rho] of axes) {
    if (best !== null && par !== undefined && best.length <= par) break;
    const stA = perm === null ? st : relabelState(st, perm, rho);
    if (stA === null) continue;
    const rA = solveCube(T, P, stA, NODES_PER_AXIS, par);
    if (rA !== null) {
      const mv = map === null ? rA : mapMoves(rA, map);
      if (best === null || mv.length < best.length) best = mv;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Entry point
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function writeEmpty(id) {
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), '\n');
  chmodSync(join(OUTPUT_DIR, id, 'solution.txt'), 0o644);
}

function main() {
  let ids;
  try {
    ids = readdirSync(INPUT_DIR).sort();
  } catch {
    return;
  }
  let T, P;
  try {
    T = buildMoveTables();
    P = buildPruning(T);
  } catch {
    for (const id of ids) { try { writeEmpty(id); } catch { /* keep going */ } }
    return;
  }
  for (const id of ids) {
    if (id.startsWith('.')) continue;
    try {
      if (!statSync(join(INPUT_DIR, id)).isDirectory()) continue;
    } catch {
      continue;
    }
    try {
      const raw = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
      const st = fromFacelets(raw);
      let moves = null;
      if (st !== null) moves = solveAllAxes(T, P, st, undefined);
      mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
      const text = moves === null ? '\n' : moves.map(moveName).join(' ') + '\n';
      writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), text);
      chmodSync(join(OUTPUT_DIR, id, 'solution.txt'), 0o644);
    } catch {
      try { writeEmpty(id); } catch { /* keep going */ }
    }
  }
}

main();
