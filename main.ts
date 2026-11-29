// Rubik's Cube solver V3 — Kociemba two-phase, adaptive per-cube budget.
// Written fresh in this session. Plain JavaScript (valid erasable TS).
// Deterministic: every search is bounded by a node count, never by the clock.
// No dependencies, no network, no clock reads.
//
// Design (new in V3 vs V2):
//  - Two-stage adaptive budget: stage 1 solves every cube with a modest
//    budget over 6 orientations; stage 2 hands ALL leftover nodes to the
//    cubes whose solutions are still longest (worst first), with more
//    orientations (up to 24), deeper phase 1 (depth 14), more prefixes,
//    bigger phase-2 budgets, and midpoint re-solves (shortening).
//  - Phase 1 heuristic = max of two combined pruning tables built by BFS
//    at startup: (twist x slice) and (flip x slice).
//  - Phase 2 heuristic = max of (corner-perm x slice-perm) and
//    (UD-edge-perm x slice-perm), also BFS-built at startup.
//  - 24 whole-cube orientations ("views"): a cube is solved in a rotated
//    frame and each move is conjugated back, so a view costs no extra moves.

import { readFileSync, writeFileSync, mkdirSync, chmodSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// The six face turns as cubie permutations/orientations (competition spec:
// generator/subject/cube.mjs — the cube definition, not solver code).
// Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// Facelet positions (Kociemba order U,R,F,D,L,B, row by row), from the spec.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
// Binomial coefficients C[n][k] for n<=12.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const cnk = (n, k) => (k < 0 || k > n || n < 0 ? 0 : CNK[n][k]);

// ---- cubie cube: cp/co (8 corners), ep/eo (12 edges) --------------------
function identityCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Apply one basic face turn (face 0..5, power 0=90cw,1=180,2=270cw) in place.
function applyFace(c, face, power) {
  const b = BASIC[face];
  for (let k = 0; k <= power; k++) {
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let i = 0; i < 8; i++) { cp[i] = c.cp[b.cp[i]]; co[i] = (c.co[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { ep[i] = c.ep[b.ep[i]]; eo[i] = (c.eo[b.ep[i]] + b.eo[i]) % 2; }
    c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
  }
  return c;
}
// Apply move number m (face*3+power) in place.
function applyMove(c, m) { return applyFace(c, (m / 3) | 0, m % 3); }
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }
// Composition: result = A after B acts on positions (B first, then A).
function compose(A, B) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function cubeKey(c) {
  return c.cp.join('') + '|' + c.co.join('') + '|' + c.ep.join(',') + '|' + c.eo.join('');
}
function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }
function movesToString(moves) { return moves.map(moveName).join(' '); }

// Facelet string -> cubie cube (spec parsing), or null.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = identityCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return c;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---- coordinates ---------------------------------------------------------
// twist: base-3 digits of co[0..6]; co[7] implied. flip: bits of eo[0..10].
function twistOf(c) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + c.co[i]; return t; }
function flipOf(c) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + c.eo[i]; return f; }
// slice: which 4 of 12 positions hold slice edges (ep>=8). Ranking chosen so
// the solved cube (slice edges at positions 8..11) has index 0.
function sliceOf(c) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) pos.push(i);
  let idx = 0;
  for (let i = 0; i < 4; i++) idx += cnk(11 - pos[3 - i], i + 1);
  return idx;
}
function slicePositions(idx) {
  // Unrank: recover r[0..3] then positions.
  const r = [0, 0, 0, 0];
  let rest = idx;
  for (let i = 3; i >= 0; i--) {
    let v = i; // smallest with C(v, i+1) > rest is v+1; find largest v with C(v,i+1)<=rest
    while (cnk(v + 1, i + 1) <= rest) v++;
    r[i] = v;
    rest -= cnk(v, i + 1);
  }
  return [11 - r[3], 11 - r[2], 11 - r[1], 11 - r[0]];
}
function permIndex(p) {
  let idx = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    idx += smaller * FACT[p.length - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    p[i] = avail.splice(q, 1)[0];
  }
  return p;
}
function cornerPermOf(c) { return permIndex(c.cp); }
function udEdgePermOf(c) {
  // Relative order of the 8 UD edges (ep values 0..7) at positions 0..7.
  return permIndex(c.ep.slice(0, 8));
}
function slicePermOf(c) {
  // Order of the 4 slice edges at positions 8..11 (values 8..11 -> 0..3).
  return permIndex([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
}
// Build a cube with only the given coordinate set (rest identity).
function cubeFromTwist(t) {
  const c = identityCube();
  let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = t % 3; sum += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - (sum % 3)) % 3;
  return c;
}
function cubeFromFlip(f) {
  const c = identityCube();
  let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = f % 2; sum += c.eo[i]; f = (f / 2) | 0; }
  c.eo[11] = sum % 2;
  return c;
}
function cubeFromSlice(s) {
  const c = identityCube();
  const pos = slicePositions(s);
  const rest = [];
  for (let i = 0; i < 12; i++) if (!pos.includes(i)) rest.push(i);
  for (let k = 0; k < 4; k++) c.ep[pos[k]] = 8 + k;
  for (let k = 0; k < 8; k++) c.ep[rest[k]] = k;
  return c;
}
function cubeFromCornerPerm(idx) {
  const c = identityCube();
  c.cp = permFromIndex(idx, 8);
  return c;
}
function cubeFromUDEdgePerm(idx) {
  const c = identityCube();
  c.ep = permFromIndex(idx, 8).concat([8, 9, 10, 11]);
  return c;
}
function cubeFromSlicePerm(idx) {
  const c = identityCube();
  const p = permFromIndex(idx, 4);
  for (let k = 0; k < 4; k++) c.ep[8 + k] = 8 + p[k];
  return c;
}

// ---- move tables (built at startup by applying moves to decoded cubes) --
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of face f

function buildMoveTables() {
  const TM = new Int32Array(2187 * 18);
  const FM = new Int32Array(2048 * 18);
  const SM = new Int32Array(495 * 18);
  for (let t = 0; t < 2187; t++) {
    const base = cubeFromTwist(t);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      TM[t * 18 + m] = twistOf(c);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const base = cubeFromFlip(f);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      FM[f * 18 + m] = flipOf(c);
    }
  }
  for (let s = 0; s < 495; s++) {
    const base = cubeFromSlice(s);
    for (let m = 0; m < 18; m++) {
      const c = cloneCube(base);
      applyMove(c, m);
      SM[s * 18 + m] = sliceOf(c);
    }
  }
  const CM = new Int32Array(40320 * 10);
  const EM = new Int32Array(40320 * 10);
  const PM = new Int32Array(24 * 10);
  for (let i = 0; i < 40320; i++) {
    const base = cubeFromCornerPerm(i);
    for (let k = 0; k < 10; k++) {
      const c = cloneCube(base);
      applyMove(c, P2_MOVES[k]);
      CM[i * 10 + k] = cornerPermOf(c);
    }
  }
  for (let i = 0; i < 40320; i++) {
    const base = cubeFromUDEdgePerm(i);
    for (let k = 0; k < 10; k++) {
      const c = cloneCube(base);
      applyMove(c, P2_MOVES[k]);
      EM[i * 10 + k] = udEdgePermOf(c);
    }
  }
  for (let i = 0; i < 24; i++) {
    const base = cubeFromSlicePerm(i);
    for (let k = 0; k < 10; k++) {
      const c = cloneCube(base);
      applyMove(c, P2_MOVES[k]);
      PM[i * 10 + k] = slicePermOf(c);
    }
  }
  return { TM, FM, SM, CM, EM, PM };
}

// ---- pruning tables (BFS from solved; move-order pruning keeps true
// shortest distances: same-face repeats and swapped opposite-face pairs
// never occur on a shortest path) ----------------------------------------
function buildPruning(moveA, sizeA, moveB, sizeB, moves, moveFaces) {
  const n = sizeA * sizeB;
  const tab = new Int8Array(n).fill(-1);
  const qState = new Int32Array(n);
  const qFace = new Int8Array(n);
  let head = 0, tail = 0;
  tab[0] = 0;
  qState[tail] = 0; qFace[tail] = -1; tail++;
  while (head < tail) {
    const st = qState[head];
    const prevFace = qFace[head];
    head++;
    const d = tab[st];
    const a = (st / sizeB) | 0;
    const b = st % sizeB;
    const baseA = a * moves.length;
    const baseB = b * moves.length;
    for (let k = 0; k < moves.length; k++) {
      const face = moveFaces[k];
      if (face === prevFace) continue;
      if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
      const ns = moveA[baseA + k] * sizeB + moveB[baseB + k];
      if (tab[ns] === -1) {
        tab[ns] = d + 1;
        qState[tail] = ns; qFace[tail] = face; tail++;
      }
    }
  }
  return tab;
}

function buildPruningTables(T) {
  const faces18 = [];
  for (let m = 0; m < 18; m++) faces18.push((m / 3) | 0);
  const facesP2 = P2_MOVES.map((m) => (m / 3) | 0);
  // Phase 1: (twist x slice), (flip x slice) and (twist x flip). The three
  // projections together bound the phase-1 distance much tighter than any
  // one alone, which shrinks the IDA* tree by roughly half.
  const TS = buildPruning(T.TM, 2187, T.SM, 495, [...Array(18).keys()], faces18);
  const FS = buildPruning(T.FM, 2048, T.SM, 495, [...Array(18).keys()], faces18);
  const TF = buildPruning(T.TM, 2187, T.FM, 2048, [...Array(18).keys()], faces18);
  // Phase 2: (corner-perm x slice-perm) and (UD-edge-perm x slice-perm).
  const CS = buildPruning(T.CM, 40320, T.PM, 24, [...Array(10).keys()], facesP2);
  const ES = buildPruning(T.EM, 40320, T.PM, 24, [...Array(10).keys()], facesP2);
  return { TS, FS, TF, CS, ES };
}

// ---- whole-cube orientations ("views") ------------------------------------
// A rotation is a 3D rotation of the cube: it permutes facelet positions AND
// relabels colours by the same face map, which keeps the string a valid cube
// (centres land on centres). Solving the relabelled cube and mapping every
// move back through the inverse face map costs no extra moves: a rotation
// preserves clockwise sense, so each mapped move is still a single face move.
// (A whole-cube rotation can NOT be built from face moves: face moves never
// move the centres. That is why views are geometric, not move sequences.)
const FACE_NORM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U,R,F,D,L,B
// Per-face (right, down) unit vectors in the net's reading orientation.
const FACE_AXES = [
  [[1, 0, 0], [0, 0, 1]],   // U: right +x, down +z
  [[0, 0, -1], [0, -1, 0]], // R: right -z, down -y
  [[1, 0, 0], [0, -1, 0]],  // F: right +x, down -y
  [[1, 0, 0], [0, 0, -1]],  // D: right +x, down -z
  [[0, 0, 1], [0, -1, 0]],  // L: right +z, down -y
  [[-1, 0, 0], [0, -1, 0]], // B: right -x, down -y
];
const NORM_TO_FACE = new Map(FACE_NORM.map((n, i) => [n.join(','), i]));
function faceletPos(idx) {
  // In-face offsets are halved (sticker centres sit at +-1/2, not on the
  // shared edge) so adjacent faces' edge stickers get distinct positions.
  const f = (idx / 9) | 0, k = idx % 9, r = (k / 3) | 0, c = k % 3;
  const n = FACE_NORM[f], ax = FACE_AXES[f];
  return [
    n[0] + (c - 1) * ax[0][0] * 0.5 + (r - 1) * ax[1][0] * 0.5,
    n[1] + (c - 1) * ax[0][1] * 0.5 + (r - 1) * ax[1][1] * 0.5,
    n[2] + (c - 1) * ax[0][2] * 0.5 + (r - 1) * ax[1][2] * 0.5,
  ];
}
const POS_TO_IDX = new Map();
for (let i = 0; i < 54; i++) POS_TO_IDX.set(faceletPos(i).join(','), i);

function buildViews() {
  const views = [];
  // All 24 rotations: signed axis permutations with determinant +1.
  // M maps basis axis j to axis img[j] with sign sgn[j].
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const permSign = [1, -1, -1, 1, 1, -1];
  for (let pi = 0; pi < 6; pi++) {
    const img = perms[pi];
    for (let bits = 0; bits < 8; bits++) {
      const sgn = [bits & 1 ? -1 : 1, bits & 2 ? -1 : 1, bits & 4 ? -1 : 1];
      if (permSign[pi] * sgn[0] * sgn[1] * sgn[2] !== 1) continue;
      const applyM = (v) => {
        const w = [0, 0, 0];
        for (let j = 0; j < 3; j++) w[img[j]] += sgn[j] * v[j];
        return w;
      };
      // Face map sigma: face f -> face whose normal is M * normal(f).
      const sigma = new Array(6);
      for (let f = 0; f < 6; f++) sigma[f] = NORM_TO_FACE.get(applyM(FACE_NORM[f]).join(','));
      const invSigma = new Array(6);
      for (let f = 0; f < 6; f++) invSigma[sigma[f]] = f;
      // Position permutation: sticker at facelet i moves to newPos[i].
      const newPos = new Array(54);
      for (let i = 0; i < 54; i++) newPos[i] = POS_TO_IDX.get(applyM(faceletPos(i)).join(','));
      // Conjugation: a move on face g in the relabelled frame is a move on
      // face sigma^-1(g) in the original frame, same power.
      const conj = new Array(18);
      for (let m = 0; m < 18; m++) conj[m] = invSigma[(m / 3) | 0] * 3 + (m % 3);
      views.push({ sigma, invSigma, newPos, conj });
    }
  }
  // Relabel a facelet string through this view.
  for (const v of views) {
    v.relabel = (s) => {
      const out = new Array(54);
      for (let i = 0; i < 54; i++) out[v.newPos[i]] = FACES[v.sigma[FACES.indexOf(s[i])]];
      return out.join('');
    };
  }
  // Order: first one representative per original face sent to U (6 axes),
  // then the rest (rotations about the same axis).
  const first = [];
  const rest = [];
  const seenUp = new Set();
  for (const v of views) {
    const upFrom = v.invSigma[0];
    if (!seenUp.has(upFrom)) { seenUp.add(upFrom); first.push(v); }
    else rest.push(v);
  }
  return first.concat(rest);
}

// ---- search ---------------------------------------------------------------
let TABLES = null;
let PRUNING = null;
let VIEWS = null;

// Collect up to maxCollect phase-1 prefixes (paths to G1) of length <= maxDepth.
function p1Heuristic(t, f, s) {
  const P = PRUNING;
  const a = P.TS[t * 495 + s];
  const b = P.FS[f * 495 + s];
  const c = P.TF[t * 2048 + f];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
}

function p1Collect(t, f, s, maxDepth, maxCollect, budget, out) {
  const T = TABLES;
  function dfs(t, f, s, depth, prevFace, path) {
    if (budget.exceeded) return true;
    if (++budget.nodes > budget.limit) { budget.exceeded = true; return true; }
    if (depth + p1Heuristic(t, f, s) > maxDepth) return false;
    if (t === 0 && f === 0 && s === 0) {
      out.push(path.slice());
      return out.length >= maxCollect;
    }
    if (depth === maxDepth) return false;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
      path.push(m);
      if (dfs(T.TM[t * 18 + m], T.FM[f * 18 + m], T.SM[s * 18 + m], depth + 1, face, path)) return true;
      path.pop();
      if (budget.exceeded) return true;
    }
    return false;
  }
  dfs(t, f, s, 0, -1, []);
}

// Phase-2 IDA*: shortest completion of a G1 state within maxLen, or null.
function p2Solve(c0, e0, sp0, maxLen, budget) {
  const T = TABLES, P = PRUNING;
  const h0 = Math.max(P.CS[c0 * 24 + sp0], P.ES[e0 * 24 + sp0]);
  for (let lim = h0; lim <= maxLen; lim++) {
    const path = [];
    const ok = (function dfs(c, e, sp, depth, prevFace) {
      if (budget.exceeded) return true;
      if (++budget.nodes > budget.limit) { budget.exceeded = true; return true; }
      const h = Math.max(P.CS[c * 24 + sp], P.ES[e * 24 + sp]);
      if (depth + h > lim) return false;
      if (c === 0 && e === 0 && sp === 0) return true;
      if (depth === lim) return false;
      for (let k = 0; k < 10; k++) {
        const m = P2_MOVES[k];
        const face = (m / 3) | 0;
        if (face === prevFace) continue;
        if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) continue;
        path.push(m);
        if (dfs(T.CM[c * 10 + k], T.EM[e * 10 + k], T.PM[sp * 10 + k], depth + 1, face)) return true;
        path.pop();
        if (budget.exceeded) return true;
      }
      return false;
    })(c0, e0, sp0, 0, -1);
    if (budget.exceeded) return null;
    if (ok) return path;
  }
  return null;
}

// Merge adjacent same-face moves (e.g. U U2 -> U'); drops cancellations.
function simplify(moves) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    const q = (m % 3) + 1;
    if (out.length > 0 && ((out[out.length - 1] / 3) | 0) === f) {
      const prev = out.pop();
      const total = ((prev % 3) + 1 + q) % 4;
      if (total === 1) out.push(f * 3);
      else if (total === 2) out.push(f * 3 + 1);
      else if (total === 3) out.push(f * 3 + 2);
    } else {
      out.push(m);
    }
  }
  return out;
}

// Solve one cube in one view; returns best solution of length <= cap, or null.
// A random G1 state is ~13 phase-2 moves from solved, so short totals only
// come from the rare prefixes whose phase-2 lower bound is small: collect
// many prefixes per depth, rank them by (length + phase-2 lower bound) and
// spend the phase-2 attempts on the best-ranked ones.
function solveView(cube, view, budget, opts, cap) {
  const P = PRUNING;
  const rot = fromFacelets(view.relabel(toFacelets(cube)));
  const t0 = twistOf(rot), f0 = flipOf(rot), s0 = sliceOf(rot);
  const h0 = p1Heuristic(t0, f0, s0);
  let best = null;
  for (let d1 = h0; d1 <= opts.d1max; d1++) {
    const prefixes = [];
    p1Collect(t0, f0, s0, d1, opts.maxPrefixes, budget, prefixes);
    if (budget.exceeded) break;
    if (prefixes.length === 0) continue;
    const scored = [];
    for (const pre of prefixes) {
      const st = cloneCube(rot);
      applyMoves(st, pre);
      const c = cornerPermOf(st), e = udEdgePermOf(st), sp = slicePermOf(st);
      const h2 = Math.max(P.CS[c * 24 + sp], P.ES[e * 24 + sp]);
      scored.push({ pre, c, e, sp, h2 });
    }
    scored.sort((a, b) => (a.pre.length + a.h2) - (b.pre.length + b.h2));
    const tries = Math.min(opts.maxPhase2Tries, scored.length);
    for (let i = 0; i < tries; i++) {
      const s = scored[i];
      const lim2 = (best ? best.length - 1 : cap) - s.pre.length;
      if (lim2 < s.h2) continue;
      const attempt = { nodes: 0, limit: opts.phase2NodeCap, exceeded: false };
      const suf = p2Solve(s.c, s.e, s.sp, lim2, attempt);
      budget.nodes += attempt.nodes;
      if (attempt.exceeded) continue;
      if (budget.nodes > budget.limit) { budget.exceeded = true; break; }
      if (suf) {
        const cand = simplify(s.pre.concat(suf).map((m) => view.conj[m]));
        const chk = cloneCube(cube);
        applyMoves(chk, cand);
        if (!isSolved(chk)) continue; // conjugation safety net
        if (!best || cand.length < best.length) best = cand;
        if (best.length <= 16) return best;
      }
    }
    if (budget.exceeded) break;
    if (best && best.length <= d1 + 6) break;
  }
  return best;
}

// Solve a cube and its inverse (same budget split in half) and keep the
// shorter solution. Inverting a solution of C^-1 gives a solution of C of
// the same length, but the search on C^-1 explores a completely different
// prefix set, so the two directions routinely find different lengths
// (e.g. i010: 20 direct vs 17 via the inverse in the same budget).
function invMoveNum(m) { return ((m / 3) | 0) * 3 + (m % 3 === 0 ? 2 : m % 3 === 2 ? 0 : 1); }
function invertSeq(moves) { return simplify(moves.slice().reverse().map(invMoveNum)); }

function solveBoth(cube, viewIdxs, opts, budget, cap) {
  const half = Math.floor(budget.limit / 2);
  const b1 = { nodes: 0, limit: half, exceeded: false };
  let best = solveWithViews(cube, viewIdxs, opts, b1, cap);
  const b2 = { nodes: 0, limit: budget.limit - half, exceeded: false };
  const gotInv = solveWithViews(invertCube(cube), viewIdxs, opts, b2, cap);
  budget.nodes += b1.nodes + b2.nodes;
  if (budget.nodes > budget.limit) budget.exceeded = true;
  if (gotInv) {
    const cand = invertSeq(gotInv);
    const chk = cloneCube(cube);
    applyMoves(chk, cand);
    if (isSolved(chk) && (!best || cand.length < best.length)) best = cand;
  }
  return best;
}

// Solve one cube across a list of view indexes; best solution <= cap, or null.
// When opts.perViewNodes is set, each view gets its own node cap (fair share
// across axes); the enclosing budget still caps the total.
function solveWithViews(cube, viewIdxs, opts, budget, cap) {
  let best = null;
  for (const vi of viewIdxs) {
    if (budget.exceeded) break;
    const vb = opts.perViewNodes
      ? { nodes: 0, limit: opts.perViewNodes, exceeded: false }
      : budget;
    const got = solveView(cube, VIEWS[vi], vb, opts, best ? best.length - 1 : cap);
    if (opts.perViewNodes) {
      budget.nodes += vb.nodes;
      if (budget.nodes > budget.limit) budget.exceeded = true;
    }
    if (got && (!best || got.length < best.length)) {
      best = got;
      if (best.length <= 16) break;
    }
  }
  return best;
}

// Shortening: re-solve the cube state at a few split points of the solution,
// hoping for a shorter completion than the remaining suffix.
function shorten(cube, sol, budget) {
  let best = sol;
  for (const frac of [0.5, 0.34, 0.67]) {
    if (budget.exceeded) break;
    const cut = Math.floor(best.length * frac);
    if (cut < 2 || cut >= best.length - 1) continue;
    const mid = cloneCube(cube);
    applyMoves(mid, best.slice(0, cut));
    const target = best.length - cut - 1;
    if (target < 1) continue;
    const got = solveWithViews(mid, [0, 1, 2], { d1max: 12, maxPrefixes: 1000, maxPhase2Tries: 30, phase2NodeCap: 200000 }, budget, target);
    if (budget.exceeded) break;
    if (got) {
      const cand = simplify(best.slice(0, cut).concat(got));
      const chk = cloneCube(cube);
      applyMoves(chk, cand);
      if (isSolved(chk) && cand.length < best.length) best = cand;
    }
  }
  return best;
}

const TOTAL_NODES = 320000000;

function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  TABLES = buildMoveTables();
  PRUNING = buildPruningTables(TABLES);
  VIEWS = buildViews();
  const ids = [];
  for (let i = 1; i <= 10; i++) ids.push('i' + String(i).padStart(3, '0'));
  const cubes = ids.map((id) => fromFacelets(readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim()));
  const results = new Array(10).fill(null);
  let spent = 0;

  // Stage 1: every cube, 6 axis views with a fair per-view node share,
  // phase-1 depth <= 12, every collected prefix tried in phase 2.
  // (Full depth-12 trees are 6-10M nodes; a 2.5M cap truncated them and
  // lost the 19-move prefixes, so the per-view share is raised to 4M.)
  const stage1Per = Math.floor(TOTAL_NODES * 0.5 / 10);
  for (let i = 0; i < 10; i++) {
    const b = { nodes: 0, limit: stage1Per, exceeded: false };
    results[i] = solveBoth(cubes[i], [0, 1, 2, 3, 4, 5], { d1max: 12, maxPrefixes: 100000, maxPhase2Tries: 100000, phase2NodeCap: 200000, perViewNodes: 4000000 }, b, 22);
    spent += b.nodes;
  }

  // Stage 2: leftover nodes go to the worst cubes first (longest solution),
  // all 24 views, phase-1 depth <= 12, every prefix tried.
  const order = [...Array(10).keys()].sort((a, b) => (results[b] ? results[b].length : 99) - (results[a] ? results[a].length : 99));
  const needy = order.filter((i) => !results[i] || results[i].length > 16);
  let rem = TOTAL_NODES - spent;
  const allViews = [...Array(VIEWS.length).keys()];
  // Stage 2 uses 70% of the remainder; 30% is reserved for the depth-13
  // stage below (stage 2's share-division would otherwise eat it all).
  let pool = Math.floor(rem * 0.7);
  for (let idx = 0; idx < needy.length; idx++) {
    const i = needy[idx];
    const share = Math.floor(pool / (needy.length - idx));
    const b = { nodes: 0, limit: share, exceeded: false };
    const got = solveBoth(cubes[i], [0, 1, 2, 3, 4, 5], { d1max: 12, maxPrefixes: 100000, maxPhase2Tries: 100000, phase2NodeCap: 200000, perViewNodes: Math.max(1000000, Math.floor(share / 12)) }, b, results[i] ? results[i].length - 1 : 22);
    if (got) results[i] = got;
    spent += b.nodes;
    pool -= b.nodes;
    if (pool <= 0) break;
  }

  // Stage 2b: depth-13 phase 1 for the worst cubes with what is left
  // (a depth-13 tree yields ~50k prefixes; even a node-capped partial
  // tree adds thousands of fresh prefixes).
  rem = TOTAL_NODES - spent;
  if (rem > 0) {
    for (const i of needy.slice(0, 2)) {
      if (rem <= 0) break;
      const share = Math.floor(rem / 2);
      const b = { nodes: 0, limit: share, exceeded: false };
      const got = solveBoth(cubes[i], [0, 1, 2, 3, 4, 5], { d1max: 13, maxPrefixes: 100000, maxPhase2Tries: 100000, phase2NodeCap: 200000 }, b, results[i] ? results[i].length - 1 : 22);
      if (got) results[i] = got;
      spent += b.nodes;
      rem -= b.nodes;
    }
  }

  // Stage 3: shortening attempts on the worst cubes with what is left.
  rem = TOTAL_NODES - spent;
  if (rem > 0) {
    const b = { nodes: 0, limit: rem, exceeded: false };
    for (const i of needy.filter((j) => results[j]).slice(0, 3)) {
      if (b.exceeded) break;
      results[i] = shorten(cubes[i], results[i], b);
    }
    spent += b.nodes;
  }

  // Safety net: any cube still unsolved gets an emergency long search.
  for (let i = 0; i < 10; i++) {
    if (!results[i]) {
      const b = { nodes: 0, limit: 10000000, exceeded: false };
      results[i] = solveBoth(cubes[i], allViews, { d1max: 12, maxPrefixes: 5000, maxPhase2Tries: 100, phase2NodeCap: 200000 }, b, 24);
      spent += b.nodes;
    }
  }

  for (let i = 0; i < 10; i++) {
    const sol = results[i] || [];
    const dir = join(outDir, ids[i]);
    mkdirSync(dir, { recursive: true });
    const path = join(dir, 'solution.txt');
    writeFileSync(path, movesToString(sol) + '\n');
    chmodSync(path, 0o644);
    console.log(ids[i] + ': ' + sol.length + ' moves');
  }
  console.log('nodes: ' + spent);
}

main();
