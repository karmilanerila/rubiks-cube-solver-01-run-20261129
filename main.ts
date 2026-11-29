// Rubik's Cube solver V2 — Kociemba two-phase, written fresh in this session.
// Deterministic: every search is bounded by fixed node counts, never by the clock.
// Node 22, no dependencies, stdlib only. Reads MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR.
import { readFileSync, writeFileSync, mkdirSync, chmodSync, readdirSync } from "node:fs";

const FACES = "URFDLB";
const FACE_OF: { [k: string]: number } = { U: 0, R: 1, F: 2, D: 3, L: 4, B: 5 };
const MOVE_NAME = (m: number): string => FACES[(m / 3) | 0] + ["", "2", "'"][m % 3];

// ---- Cubie model: the six face turns (competition spec, cube.mjs BASIC) ----
// Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const BASIC_CP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP: number[][] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO: number[][] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

type Xform = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
// Compose transforms: apply A, then B.
function composeX(A: Xform, B: Xform): Xform {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
// The 18 moves: face f, power p (0 quarter, 1 half, 2 counter-quarter) = BASIC[f] applied p+1 times.
const MOVES: Xform[] = [];
for (let f = 0; f < 6; f++) {
  const base: Xform = { cp: BASIC_CP[f], co: BASIC_CO[f], ep: BASIC_EP[f], eo: BASIC_EO[f] };
  let cur = base;
  for (let p = 0; p < 3; p++) { MOVES.push(cur); cur = composeX(cur, base); }
}
// Phase-2 moves: U,U2,U',D,D2,D',R2,L2,F2,B2.
const P2: number[] = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---- Facelet tables (competition spec: Kociemba order U,R,F,D,L,B) ----
const CORNER_FACELET: number[][] = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET: number[][] = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ["URF", "UFL", "ULB", "UBR", "DFR", "DLF", "DBL", "DRB"];
const EDGE_COLOR = ["UR", "UF", "UL", "UB", "DR", "DF", "DL", "DB", "FR", "FL", "BL", "BR"];

type CubeState = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
function solvedState(): CubeState {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneState(s: CubeState): CubeState {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}
function applyMove(s: CubeState, m: number): void {
  const M = MOVES[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = s.cp[M.cp[i]]; co[i] = (s.co[M.cp[i]] + M.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = s.ep[M.ep[i]]; eo[i] = (s.eo[M.ep[i]] + M.eo[i]) % 2; }
  s.cp = cp; s.co = co; s.ep = ep; s.eo = eo;
}
function applyMoves(s: CubeState, moves: number[]): void { for (const m of moves) applyMove(s, m); }
function isSolved(s: CubeState): boolean {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}
function stateKey(s: CubeState): string {
  return s.cp.join(",") + "|" + s.co.join(",") + "|" + s.ep.join(",") + "|" + s.eo.join(",");
}
function toFacelets(s: CubeState): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++)
    out[CORNER_FACELET[i][(n + s.co[i]) % 3]] = CORNER_COLOR[s.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++)
    out[EDGE_FACELET[i][(n + s.eo[i]) % 2]] = EDGE_COLOR[s.ep[i]][n];
  return out.join("");
}
function parseFacelets(s: string): CubeState | null {
  if (typeof s !== "string" || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedState();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== "U" && s[CORNER_FACELET[i][ori]] !== "D") ori++;
    if (ori === 3) return null;
    const c0 = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === c0 && cc[1] === c1 && cc[2] === c2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ---- Combinatorics helpers ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM: number[][] = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push(new Array(5).fill(0));
  BINOM[n][0] = 1;
  for (let k = 1; k <= 4; k++) BINOM[n][k] = n < k ? 0 : (n === k ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
}
function permRank(a: number[]): number {
  const n = a.length; let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
function permUnrank(rank: number, n: number): number[] {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7].slice(0, n);
  const out = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (rank / f) | 0;
    rank -= d * f;
    out[i] = avail.splice(d, 1)[0];
  }
  return out;
}
function combRank(pos: number[]): number {
  let r = 0;
  for (let k = 0; k < 4; k++) r += BINOM[pos[k]][k + 1];
  return r;
}
function combUnrank(rank: number): number[] {
  const pos = new Array(4);
  for (let k = 3; k >= 0; k--) {
    let p = k;
    while (p + 1 <= 11 && BINOM[p + 1][k + 1] <= rank) p++;
    pos[k] = p;
    rank -= BINOM[p][k + 1];
  }
  return pos;
}

// ---- Coordinates ----
// twist 0..2186 (co[0..6] base 3), flip 0..2047 (eo[0..10] bits),
// slice 0..494 (positions of the 4 UD-slice edges only — the phase-1 / G1
// condition cares about positions, not their permutation; a 11880-value
// positions+permutation coordinate would overestimate the distance to G1 and
// is NOT an admissible phase-1 heuristic),
// cp 0..40319, ep8 0..40319 (the 8 non-slice edges), sp 0..23 (slice-edge permutation).
function twistEncode(co: number[]): number {
  let r = 0; for (let i = 6; i >= 0; i--) r = r * 3 + co[i]; return r;
}
function twistDecode(idx: number): number[] {
  const co = new Array(8); let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = idx % 3; sum += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3; return co;
}
function flipEncode(eo: number[]): number {
  let r = 0; for (let i = 10; i >= 0; i--) r = r * 2 + eo[i]; return r;
}
function flipDecode(idx: number): number[] {
  const eo = new Array(12); let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = idx % 2; sum += eo[i]; idx = (idx / 2) | 0; }
  eo[11] = sum % 2; return eo;
}
// Slice-position index: (494 - combRank) so the solved positions
// (slice edges at positions 8,9,10,11, combRank 494) map to 0 like every
// other coordinate. (A plain combRank would put solved at 494 and break the
// BFS root and every "== 0 means solved" check.)
function sliceEncode(e: number[]): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (e[i] >= 8) pos.push(i);
  return 494 - combRank(pos);
}
function sliceDecode(idx: number): number[] {
  const pos = combUnrank(494 - idx);
  const e = new Array(12).fill(-1);
  for (const p of pos) e[p] = 8;
  return e;
}
function coordsOf(s: CubeState): { tw: number; fl: number; sl: number; cp: number; ep: number; sp: number } {
  return {
    tw: twistEncode(s.co), fl: flipEncode(s.eo), sl: sliceEncode(s.ep),
    cp: permRank(s.cp), ep: permRank(s.ep.slice(0, 8)), sp: permRank(s.ep.slice(8, 12).map((v) => v - 8)),
  };
}

// ---- Coordinate move tables (built once at startup) ----
const TW_N = 2187, FL_N = 2048, SL_N = 495, CP_N = 40320, EP_N = 40320, SP_N = 24;
const TW_MV = new Uint16Array(TW_N * 18);
const FL_MV = new Uint16Array(FL_N * 18);
const SL_MV = new Uint16Array(SL_N * 18);
const CP_MV = new Uint16Array(CP_N * 10);
const EP_MV = new Uint16Array(EP_N * 10);
const SP_MV = new Uint8Array(SP_N * 10);
function buildMoveTables(): void {
  for (let i = 0; i < TW_N; i++) {
    const co = twistDecode(i);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m]; const nc = new Array(8);
      for (let k = 0; k < 8; k++) nc[k] = (co[M.cp[k]] + M.co[k]) % 3;
      TW_MV[i * 18 + m] = twistEncode(nc);
    }
  }
  for (let i = 0; i < FL_N; i++) {
    const eo = flipDecode(i);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m]; const ne = new Array(12);
      for (let k = 0; k < 12; k++) ne[k] = (eo[M.ep[k]] + M.eo[k]) % 2;
      FL_MV[i * 18 + m] = flipEncode(ne);
    }
  }
  for (let i = 0; i < SL_N; i++) {
    const e = sliceDecode(i);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m]; const ne = new Array(12);
      for (let k = 0; k < 12; k++) ne[k] = e[M.ep[k]];
      SL_MV[i * 18 + m] = sliceEncode(ne);
    }
  }
  for (let i = 0; i < CP_N; i++) {
    const cp = permUnrank(i, 8);
    for (let pm = 0; pm < 10; pm++) {
      const M = MOVES[P2[pm]]; const nc = new Array(8);
      for (let k = 0; k < 8; k++) nc[k] = cp[M.cp[k]];
      CP_MV[i * 10 + pm] = permRank(nc);
    }
  }
  for (let i = 0; i < EP_N; i++) {
    const e8 = permUnrank(i, 8);
    for (let pm = 0; pm < 10; pm++) {
      const M = MOVES[P2[pm]]; const ne = new Array(8);
      for (let k = 0; k < 8; k++) ne[k] = e8[M.ep[k]];
      EP_MV[i * 10 + pm] = permRank(ne);
    }
  }
  for (let i = 0; i < SP_N; i++) {
    const sp = permUnrank(i, 4);
    for (let pm = 0; pm < 10; pm++) {
      const M = MOVES[P2[pm]]; const ns = new Array(4);
      for (let k = 0; k < 4; k++) ns[k] = sp[M.ep[8 + k] - 8];
      SP_MV[i * 10 + pm] = permRank(ns);
    }
  }
}

// ---- Pruning tables (BFS from solved, built once at startup) ----
// TWFL_P: combined corner-twist x edge-flip distance (2187*2048).
// SLTW_P / SLFL_P: combined UD-slice-positions x twist / x flip distances.
// Together they bound the phase-1 distance from three sides; each is an
// admissible lower bound (any path to G1 must orient everything AND bring
// the slice edges home), so their max is too. (A positions+permutation slice
// table would overestimate and is deliberately NOT used.)
// SLICE_P: UD-slice-positions distance alone (dominated by the combined ones).
// CPSP_P / EPSP_P: phase-2 combined distances.
const TWFL_N = TW_N * FL_N;
const TWFL_P = new Int8Array(TWFL_N).fill(-1);
const SLTW_P = new Int8Array(SL_N * TW_N).fill(-1);
const SLFL_P = new Int8Array(SL_N * FL_N).fill(-1);
const SLICE_P = new Int8Array(SL_N).fill(-1);
const CPSP_P = new Int8Array(CP_N * SP_N).fill(-1);
const EPSP_P = new Int8Array(EP_N * SP_N).fill(-1);
function bfsFill(dist: Int8Array, size: number, nMoves: number, next: (idx: number, m: number) => number): void {
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[0] = 0; q[tail++] = 0;
  while (head < tail) {
    const cur = q[head++];
    const d = dist[cur];
    for (let m = 0; m < nMoves; m++) {
      const nx = next(cur, m);
      if (dist[nx] < 0) { dist[nx] = d + 1; q[tail++] = nx; }
    }
  }
}
function buildPruningTables(): void {
  bfsFill(TWFL_P, TWFL_N, 18, (idx, m) => {
    const tw = (idx / FL_N) | 0, fl = idx % FL_N;
    return TW_MV[tw * 18 + m] * FL_N + FL_MV[fl * 18 + m];
  });
  bfsFill(SLICE_P, SL_N, 18, (idx, m) => SL_MV[idx * 18 + m]);
  bfsFill(SLTW_P, SL_N * TW_N, 18, (idx, m) => {
    const sl = (idx / TW_N) | 0, tw = idx % TW_N;
    return SL_MV[sl * 18 + m] * TW_N + TW_MV[tw * 18 + m];
  });
  bfsFill(SLFL_P, SL_N * FL_N, 18, (idx, m) => {
    const sl = (idx / FL_N) | 0, fl = idx % FL_N;
    return SL_MV[sl * 18 + m] * FL_N + FL_MV[fl * 18 + m];
  });
  bfsFill(CPSP_P, CP_N * SP_N, 10, (idx, pm) => {
    const cp = (idx / SP_N) | 0, sp = idx % SP_N;
    return CP_MV[cp * 10 + pm] * SP_N + SP_MV[sp * 10 + pm];
  });
  bfsFill(EPSP_P, EP_N * SP_N, 10, (idx, pm) => {
    const ep = (idx / SP_N) | 0, sp = idx % SP_N;
    return EP_MV[ep * 10 + pm] * SP_N + SP_MV[sp * 10 + pm];
  });
}
function h1Of(tw: number, fl: number, sl: number): number {
  let h = TWFL_P[tw * FL_N + fl];
  const b = SLTW_P[sl * TW_N + tw];
  if (b > h) h = b;
  const c = SLFL_P[sl * FL_N + fl];
  if (c > h) h = c;
  return h;
}
function h2Of(cp: number, ep: number, sp: number): number {
  const a = CPSP_P[cp * SP_N + sp];
  const b = EPSP_P[ep * SP_N + sp];
  return a > b ? a : b;
}

// ---- Whole-frame relabelling: 6 views (3 axes x 2 flips) ----
// A view is a rotation R of space. The relabelled facelet string is:
//   s'[j] = relabel(s[perm[j]]), where perm maps a destination facelet to the
//   source facelet R moved there, and relabel renames each colour letter by the
//   face permutation rho (rho(f) = face whose normal is R(normal of f)).
// Solving the relabelled cube with moves M' solves the original with each move
// mapped back through rho^-1 (same power: rotations preserve turn direction).
// Facelet 3D position (x,y,z) and outward normal per (face, row, col), Kociemba net.
const FACE_NORM: number[][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceletGeom(face: number, r: number, c: number): { p: number[]; n: number[] } {
  let p: number[];
  if (face === 0) p = [c - 1, 1, r - 1];
  else if (face === 1) p = [1, 1 - r, 1 - c];
  else if (face === 2) p = [c - 1, 1 - r, 1];
  else if (face === 3) p = [c - 1, -1, 1 - r];
  else if (face === 4) p = [-1, 1 - r, c - 1];
  else p = [1 - c, 1 - r, -1];
  return { p, n: FACE_NORM[face] };
}
const POS_OF: number[][] = [];
const NRM_OF: number[][] = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  const g = faceletGeom(f, r, c);
  POS_OF.push(g.p); NRM_OF.push(g.n);
}
function vecKey(v: number[]): string { return v[0] + "," + v[1] + "," + v[2]; }
// Rotations as images of the basis vectors e_x, e_y, e_z.
const ROT_BASIS: number[][][] = [
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [[1, 0, 0], [0, 0, 1], [0, -1, 0]],
  [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
  [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
  [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
  [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
];
type View = { perm: number[]; relabel: string; faceBack: number[] };
function applyRot(basis: number[][], v: number[]): number[] {
  return [
    basis[0][0] * v[0] + basis[1][0] * v[1] + basis[2][0] * v[2],
    basis[0][1] * v[0] + basis[1][1] * v[1] + basis[2][1] * v[2],
    basis[0][2] * v[0] + basis[1][2] * v[1] + basis[2][2] * v[2],
  ];
}
function applyRotInv(basis: number[][], v: number[]): number[] {
  // Inverse of a rotation matrix is its transpose.
  return [
    basis[0][0] * v[0] + basis[0][1] * v[1] + basis[0][2] * v[2],
    basis[1][0] * v[0] + basis[1][1] * v[1] + basis[1][2] * v[2],
    basis[2][0] * v[0] + basis[2][1] * v[1] + basis[2][2] * v[2],
  ];
}
function buildViews(): View[] {
  const byGeom = new Map<string, number>();
  for (let i = 0; i < 54; i++) byGeom.set(vecKey(POS_OF[i]) + "|" + vecKey(NRM_OF[i]), i);
  const views: View[] = [];
  for (const basis of ROT_BASIS) {
    const perm = new Array(54);
    for (let j = 0; j < 54; j++) {
      const srcP = applyRotInv(basis, POS_OF[j]);
      const srcN = applyRotInv(basis, NRM_OF[j]);
      const src = byGeom.get(vecKey(srcP) + "|" + vecKey(srcN));
      if (src === undefined) throw new Error("rotation geometry mismatch");
      perm[j] = src;
    }
    // rho(f): face whose normal is R(normal of f).
    const rho = new Array(6);
    for (let f = 0; f < 6; f++) {
      const rn = applyRot(basis, FACE_NORM[f]);
      rho[f] = FACE_NORM.findIndex((n) => n[0] === rn[0] && n[1] === rn[1] && n[2] === rn[2]);
    }
    // relabel: letter of old face f becomes letter of rho(f).
    let relabel = "";
    for (let f = 0; f < 6; f++) relabel += FACES[rho[f]];
    // faceBack[f'] = rho^-1(f'): the original face a move on f' maps back to.
    const faceBack = new Array(6);
    for (let f = 0; f < 6; f++) faceBack[rho[f]] = f;
    views.push({ perm, relabel, faceBack });
  }
  return views;
}
const VIEWS = buildViews();
function relabelString(s: string, v: View): string {
  const out = new Array(54);
  for (let j = 0; j < 54; j++) out[j] = v.relabel[FACE_OF[s[v.perm[j]]]];
  return out.join("");
}
function mapMovesBack(moves: number[], v: View): number[] {
  return moves.map((m) => v.faceBack[(m / 3) | 0] * 3 + (m % 3));
}

// ---- Search ----
// Opposite-face rule: moves on opposite faces commute, so only one order is
// explored (a move on face g after face f is forbidden when g is opposite f
// and g < f). Same-face repeats are forbidden. This prunes duplicates exactly.
function oppForbidden(prevFace: number, face: number): boolean {
  if (prevFace < 0) return false;
  if (face === prevFace) return true;
  const opp = prevFace < 3 ? prevFace + 3 : prevFace - 3;
  return face === opp && face < prevFace;
}

// Scratch space for DFS move ordering, indexed by depth (single-threaded;
// phase-1 and phase-2 searches never run at the same time). Avoids two array
// allocations per visited node.
const CAND1_M = new Int8Array(16 * 18);
const CAND1_H = new Int8Array(16 * 18);
const CAND2_M = new Int8Array(32 * 10);
const CAND2_H = new Int8Array(32 * 10);

type P1Sol = { moves: number[]; d1: number; cp: number; ep: number; sp: number; h2: number };
type AxisResult = { moves: number[]; total: number } | null;

const DEBUG = process.env.MAKEFUN_DEBUG === "1";
function dbg(msg: string): void { if (DEBUG) console.error(msg); }

// Phase-1 DFS to maxDepth, collecting G1 prefixes (up to collectCap), bounded
// by nodeBudget. At each G1 node the full state is replayed from the path.
function phase1Collect(
  root: CubeState, maxDepth: number, nodeBudget: number, collectCap: number,
): { sols: P1Sol[]; nodes: number; stopped: boolean } {
  const out: P1Sol[] = [];
  const path: number[] = [];
  let nodes = 0;
  let stopped = false;
  let bestLB = 1e9;
  const start = coordsOf(root);
  function dfs(tw: number, fl: number, sl: number, depth: number, prevFace: number): void {
    if (stopped) return;
    if (++nodes > nodeBudget) { stopped = true; return; }
    if (tw === 0 && fl === 0 && sl === 0) {
      const st = cloneState(root);
      applyMoves(st, path);
      const c = coordsOf(st);
      const h2 = h2Of(c.cp, c.ep, c.sp);
      const sol: P1Sol = { moves: path.slice(), d1: depth, cp: c.cp, ep: c.ep, sp: c.sp, h2 };
      // Collect every G1 prefix found (the phase-1 tree is small enough to
      // enumerate completely). Lower bound is a weak predictor of the true
      // total (the phase-2 gap varies 0-4), so ranking by it and keeping
      // only a few hundred discards prefixes whose true total is smaller.
      // Phase-2 probes are cheap (a failing call costs tens to hundreds of
      // nodes), so trying many prefixes is affordable.
      if (out.length < collectCap) out.push(sol);
      if (sol.d1 + sol.h2 < bestLB) bestLB = sol.d1 + sol.h2;
      if (bestLB <= 15) stopped = true; // cannot do much better; save the budget
      return;
    }
    const h = h1Of(tw, fl, sl);
    if (depth + h > maxDepth || depth >= maxDepth) return;
    // Candidate moves with child heuristic, insertion-sorted ascending.
    // Written into the per-depth scratch row (no allocation).
    const base = depth * 18;
    let ncand = 0;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (oppForbidden(prevFace, face)) continue;
      const ctw = TW_MV[tw * 18 + m];
      const cfl = FL_MV[fl * 18 + m];
      const csl = SL_MV[sl * 18 + m];
      const ch = h1Of(ctw, cfl, csl);
      if (depth + 1 + ch > maxDepth) continue;
      CAND1_M[base + ncand] = m; CAND1_H[base + ncand] = ch; ncand++;
    }
    for (let i = 1; i < ncand; i++) {
      const m = CAND1_M[base + i], hh = CAND1_H[base + i];
      let j = i - 1;
      while (j >= 0 && CAND1_H[base + j] > hh) { CAND1_M[base + j + 1] = CAND1_M[base + j]; CAND1_H[base + j + 1] = CAND1_H[base + j]; j--; }
      CAND1_M[base + j + 1] = m; CAND1_H[base + j + 1] = hh;
    }
    for (let i = 0; i < ncand; i++) {
      const m = CAND1_M[base + i];
      path.push(m);
      dfs(TW_MV[tw * 18 + m], FL_MV[fl * 18 + m], SL_MV[sl * 18 + m], depth + 1, (m / 3) | 0);
      path.pop();
      if (stopped) return;
    }
  }
  dfs(start.tw, start.fl, start.sl, 0, -1);
  return { sols: out, nodes, stopped };
}

// Phase-2 IDA* over (cp, ep, sp) with the 10 G1 moves. budget.n is decremented
// per node visited and shared by the caller across calls (deterministic).
function phase2Solve(cp0: number, ep0: number, sp0: number, maxLen: number, budget: { n: number }): number[] | null {
  let exhausted = false;
  const path: number[] = [];
  function dfs(cp: number, ep: number, sp: number, depth: number, limit: number, prevFace: number): boolean {
    if (exhausted) return false;
    if (--budget.n < 0) { exhausted = true; return false; }
    if (cp === 0 && ep === 0 && sp === 0) return true;
    const h = h2Of(cp, ep, sp);
    if (depth + h > limit || depth >= limit) return false;
    const base = depth * 10;
    let ncand = 0;
    for (let pm = 0; pm < 10; pm++) {
      const m = P2[pm];
      const face = (m / 3) | 0;
      if (oppForbidden(prevFace, face)) continue;
      const ccp = CP_MV[cp * 10 + pm];
      const cep = EP_MV[ep * 10 + pm];
      const csp = SP_MV[sp * 10 + pm];
      const ch = h2Of(ccp, cep, csp);
      if (depth + 1 + ch > limit) continue;
      CAND2_M[base + ncand] = pm; CAND2_H[base + ncand] = ch; ncand++;
    }
    for (let i = 1; i < ncand; i++) {
      const m = CAND2_M[base + i], hh = CAND2_H[base + i];
      let j = i - 1;
      while (j >= 0 && CAND2_H[base + j] > hh) { CAND2_M[base + j + 1] = CAND2_M[base + j]; CAND2_H[base + j + 1] = CAND2_H[base + j]; j--; }
      CAND2_M[base + j + 1] = m; CAND2_H[base + j + 1] = hh;
    }
    for (let i = 0; i < ncand; i++) {
      const pm = CAND2_M[base + i];
      path.push(P2[pm]);
      if (dfs(CP_MV[cp * 10 + pm], EP_MV[ep * 10 + pm], SP_MV[sp * 10 + pm], depth + 1, limit, (P2[pm] / 3) | 0)) return true;
      path.pop();
      if (exhausted) return false;
    }
    return false;
  }
  const h0 = h2Of(cp0, ep0, sp0);
  for (let limit = h0; limit <= maxLen; limit++) {
    path.length = 0;
    if (dfs(cp0, ep0, sp0, 0, limit, -1)) return path.slice();
    if (exhausted) return null;
  }
  return null;
}

const P1_MAX_DEPTH = 12;
const P1_NODE_BUDGET = 800000;
const P1_COLLECT_CAP = 20000;
// Phase-2 node budget PER AXIS (fresh for each axis): a shared per-cube pool
// lets the first axis burn everything probing thousands of prefixes and
// starves the later axes, which is where the best prefix often lives.
const P2_AXIS_BUDGET = 700000;

function solveAxis(
  root: CubeState, best: number, p2BudgetLeft: { n: number },
  p1Budget: number, collectCap: number, maxTotal: number,
): AxisResult {
  const p1 = phase1Collect(root, P1_MAX_DEPTH, p1Budget, collectCap);
  const sols = p1.sols;
  sols.sort((a, b) => (a.d1 + a.h2) - (b.d1 + b.h2) || a.h2 - b.h2 || a.d1 - b.d1);
  dbg("axis p1nodes=" + p1.nodes + " stopped=" + p1.stopped + " collected=" + sols.length +
    " bestLB=" + (sols.length ? sols[0].d1 + sols[0].h2 : "-") +
    " d1range=" + (sols.length ? Math.min(...sols.map((s) => s.d1)) + ".." + Math.max(...sols.map((s) => s.d1)) : "-"));
  let bestMoves: number[] | null = null;
  let bestTotal = best;
  let p2Calls = 0, p2Found = 0;
  const p2Start = p2BudgetLeft.n;
  for (const s of sols) {
    if (s.d1 + s.h2 >= bestTotal) continue;
    if (p2BudgetLeft.n <= 0) break;
    p2Calls++;
    const lim = Math.min(bestTotal - 1 - s.d1, maxTotal - s.d1);
    const nBefore = p2BudgetLeft.n;
    const p2 = phase2Solve(s.cp, s.ep, s.sp, lim, p2BudgetLeft);
    if (p2Calls <= 12) dbg("  p2call d1=" + s.d1 + " h2=" + s.h2 + " lim=" + lim + " nodes=" + (nBefore - p2BudgetLeft.n) + " found=" + (p2 === null ? "-" : p2.length));
    if (p2 !== null && s.d1 + p2.length < bestTotal) {
      p2Found++;
      bestTotal = s.d1 + p2.length;
      bestMoves = s.moves.concat(p2);
    }
    if (bestTotal <= 16) break;
  }
  dbg("axis p2calls=" + p2Calls + " p2found=" + p2Found + " p2nodes=" + (p2Start - p2BudgetLeft.n) + " bestTotal=" + bestTotal);
  if (bestMoves === null) return null;
  return { moves: bestMoves, total: bestTotal };
}

function inverseState(s: CubeState): CubeState {
  const inv = solvedState();
  for (let i = 0; i < 8; i++) { inv.cp[s.cp[i]] = i; inv.co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[s.ep[i]] = i; inv.eo[s.ep[i]] = s.eo[i]; }
  return inv;
}
// Reverse a move sequence and invert each move: the solution of the inverse
// cube, converted back to a solution of the original cube.
function reverseInvert(moves: number[]): number[] {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];
  }
  return out;
}

function solveCube(facelets: string): number[] {
  const orig = parseFacelets(facelets);
  if (orig === null) return [];
  let best = 25;
  let bestSol: number[] | null = null;
  const attempt = (axisState: CubeState, view: View, convert: (m: number[]) => number[]): void => {
    const c = coordsOf(axisState);
    if (h1Of(c.tw, c.fl, c.sl) >= best) return;
    const res = solveAxis(axisState, best, { n: P2_AXIS_BUDGET }, P1_NODE_BUDGET, P1_COLLECT_CAP, 24);
    if (res === null) return;
    const back = convert(mapMovesBack(res.moves, view));
    const check = cloneState(orig);
    applyMoves(check, back);
    if (!isSolved(check)) { dbg("verify FAIL"); return; }
    if (res.total < best) { best = res.total; bestSol = back; }
  };
  // Direct pass: all 6 views of the cube itself.
  for (let v = 0; v < 6; v++) {
    const axisState = parseFacelets(relabelString(facelets, VIEWS[v]));
    if (axisState === null) continue;
    attempt(axisState, VIEWS[v], (m) => m);
    if (best <= 16) break;
  }
  // Inverse pass: solve the inverse cube (an independent two-phase draw);
  // only for cubes the direct pass left above 18, and only 3 views to fit
  // the wall budget.
  if (best > 18) {
    const invStr = toFacelets(inverseState(orig));
    for (const v of [0, 1, 4]) {
      const axisState = parseFacelets(relabelString(invStr, VIEWS[v]));
      if (axisState === null) continue;
      attempt(axisState, VIEWS[v], (m) => reverseInvert(m));
      if (best <= 16) break;
    }
  }
  if (bestSol === null) {
    // Fallback: one deep pass on the identity view with much larger budgets.
    const res = solveAxis(orig, 25, { n: 8000000 }, 4000000, 20000, 30);
    if (res !== null) { bestSol = res.moves; best = res.total; }
  }
  if (bestSol === null) return [];
  return shorten(bestSol);
}

// ---- Final shortening pass ----
// Map from the cubie state of a short sequence (length <= 4, canonical order)
// to that shortest sequence. Any window of the solution whose net effect has a
// shorter equivalent in the map is replaced by it, repeatedly.
const SHORT_MAP = new Map<string, number[]>();
function buildShortMap(): void {
  const seq: number[] = [];
  function keyOf(moves: number[]): string {
    const st = solvedState();
    applyMoves(st, moves);
    return stateKey(st);
  }
  function dfs(depth: number, prevFace: number): void {
    if (depth > 0) {
      const k = keyOf(seq);
      if (!SHORT_MAP.has(k)) SHORT_MAP.set(k, seq.slice());
    }
    if (depth === 4) return;
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (oppForbidden(prevFace, face)) continue;
      seq.push(m);
      dfs(depth + 1, face);
      seq.pop();
    }
  }
  SHORT_MAP.set(keyOf([]), []);
  dfs(0, -1);
}
function shorten(moves: number[]): number[] {
  let cur = moves.slice();
  for (const win of [5, 4, 3, 2]) {
    let changed = true;
    while (changed) {
      changed = false;
      for (let i = 0; i + win <= cur.length; i++) {
        const st = solvedState();
        applyMoves(st, cur.slice(i, i + win));
        const repl = SHORT_MAP.get(stateKey(st));
        if (repl !== undefined && repl.length < win) {
          cur.splice(i, win, ...repl);
          changed = true;
          break;
        }
      }
    }
  }
  return cur;
}

// ---- Driver ----
function main(): void {
  buildMoveTables();
  buildPruningTables();
  buildShortMap();
  const inDir = process.env.MAKEFUN_INPUT_DIR || "/input";
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || "/output";
  const ids = readdirSync(inDir).filter((d) => /^[a-z0-9]+$/i.test(d)).sort();
  for (const id of ids) {
    let text: string;
    try { text = readFileSync(inDir + "/" + id + "/cube.txt", "utf8").trim(); }
    catch { continue; }
    const moves = solveCube(text);
    const dir = outDir + "/" + id;
    mkdirSync(dir, { recursive: true });
    writeFileSync(dir + "/solution.txt", moves.map(MOVE_NAME).join(" ") + "\n");
    chmodSync(dir + "/solution.txt", 0o644);
  }
}

// ---- Internal self-test (only when MAKEFUN_SELFTEST=1; never in graded runs) ----
function selfTest(): void {
  buildMoveTables();
  buildPruningTables();
  buildShortMap();
  const fail = (msg: string): never => { throw new Error("selftest: " + msg); };
  // Round-trips for every coordinate.
  for (let i = 0; i < TW_N; i++) if (twistEncode(twistDecode(i)) !== i) fail("twist " + i);
  for (let i = 0; i < FL_N; i++) if (flipEncode(flipDecode(i)) !== i) fail("flip " + i);
  for (let i = 0; i < SL_N; i++) if (sliceEncode(sliceDecode(i)) !== i) fail("slice " + i);
  for (let i = 0; i < CP_N; i++) if (permRank(permUnrank(i, 8)) !== i) fail("cp " + i);
  for (let i = 0; i < SP_N; i++) if (permRank(permUnrank(i, 4)) !== i) fail("sp " + i);
  for (let i = 0; i < 495; i++) if (combRank(combUnrank(i)) !== i) fail("comb " + i);
  // Move then inverse returns to solved (m and m+2 mod 3 on same face are inverses).
  for (let m = 0; m < 18; m++) {
    const st = solvedState();
    const inv = ((m / 3) | 0) * 3 + (2 - (m % 3));
    applyMove(st, m); applyMove(st, inv);
    if (!isSolved(st)) fail("inverse " + m);
  }
  // Pruning tables: solved distance 0, every entry reachable.
  if (TWFL_P[0] !== 0 || SLICE_P[0] !== 0 || SLTW_P[0] !== 0 || SLFL_P[0] !== 0 || CPSP_P[0] !== 0 || EPSP_P[0] !== 0) fail("prune zero");
  for (let i = 0; i < TWFL_N; i++) if (TWFL_P[i] < 0) fail("twfl unreachable " + i);
  for (let i = 0; i < SL_N; i++) if (SLICE_P[i] < 0) fail("slice unreachable " + i);
  for (let i = 0; i < SL_N * TW_N; i++) if (SLTW_P[i] < 0) fail("sltw unreachable " + i);
  for (let i = 0; i < SL_N * FL_N; i++) if (SLFL_P[i] < 0) fail("slfl unreachable " + i);
  for (let i = 0; i < CP_N * SP_N; i++) if (CPSP_P[i] < 0) fail("cpsp unreachable " + i);
  for (let i = 0; i < EP_N * SP_N; i++) if (EPSP_P[i] < 0) fail("epsp unreachable " + i);
  // Rotations: relabelling the solved cube stays solved; relabel twice round-trips.
  const solved = "UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB";
  for (let v = 0; v < 6; v++) {
    if (relabelString(solved, VIEWS[v]) !== solved) fail("rot solved " + v);
  }
  // Coordinate move tables must agree with real move application.
  {
    let seed2 = 987654321;
    const rnd2 = (): number => { seed2 = (seed2 * 1103515245 + 12345) & 0x7fffffff; return seed2; };
    for (let t = 0; t < 200; t++) {
      const st = solvedState();
      const n = 1 + (rnd2() % 20);
      for (let i = 0; i < n; i++) applyMove(st, rnd2() % 18);
      const c = coordsOf(st);
      for (let m = 0; m < 18; m++) {
        const st2 = cloneState(st);
        applyMove(st2, m);
        const c2 = coordsOf(st2);
        if (c2.tw !== TW_MV[c.tw * 18 + m]) fail("twmv t" + t + " m" + m);
        if (c2.fl !== FL_MV[c.fl * 18 + m]) fail("flmv t" + t + " m" + m);
        if (c2.sl !== SL_MV[c.sl * 18 + m]) fail("slmv t" + t + " m" + m);
      }
    }
    // Phase-2 tables on G1 states (built from phase-2 moves only).
    for (let t = 0; t < 100; t++) {
      const st = solvedState();
      const n = 1 + (rnd2() % 12);
      const seq: number[] = [];
      for (let i = 0; i < n; i++) { const pm = rnd2() % 10; seq.push(P2[pm]); applyMove(st, P2[pm]); }
      const c = coordsOf(st);
      if (c.tw !== 0 || c.fl !== 0 || c.sl !== 0) fail("not G1 t" + t);
      for (let pm = 0; pm < 10; pm++) {
        const st2 = cloneState(st);
        applyMove(st2, P2[pm]);
        const c2 = coordsOf(st2);
        if (c2.cp !== CP_MV[c.cp * 10 + pm]) fail("cpmv t" + t + " pm" + pm);
        if (c2.ep !== EP_MV[c.ep * 10 + pm]) fail("epmv t" + t + " pm" + pm);
        if (c2.sp !== SP_MV[c.sp * 10 + pm]) fail("spmv t" + t + " pm" + pm);
      }
    }
  }
  // Deterministic pseudo-random scramble (LCG, fixed seed — no clock, no Math.random).
  let seed = 123456789;
  const rnd = (): number => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed; };
  for (let t = 0; t < 30; t++) {
    const st = solvedState();
    const moves: number[] = [];
    let prev = -1;
    const n = 16 + (rnd() % 3);
    for (let i = 0; i < n; i++) {
      let m: number;
      do { m = rnd() % 18; } while (oppForbidden(prev, (m / 3) | 0));
      moves.push(m); prev = (m / 3) | 0;
    }
    applyMoves(st, moves);
    const facelets = toFacelets(st);
    const back = parseFacelets(facelets);
    if (back === null || stateKey(back) !== stateKey(st)) fail("parse round-trip " + t);
    for (let v = 0; v < 6; v++) {
      const rel = relabelString(facelets, VIEWS[v]);
      const rs = parseFacelets(rel);
      if (rs === null) fail("rot parse " + t + " v" + v);
    }
    const sol = solveCube(facelets);
    const chk = cloneState(st);
    applyMoves(chk, sol);
    if (!isSolved(chk)) fail("solve " + t + " len " + sol.length);
    if (sol.length > 24) fail("too long " + t + " len " + sol.length);
    // Inverse helpers: double inverse is the identity, and the converted
    // solution solves the inverse cube.
    const invSt = inverseState(st);
    if (stateKey(inverseState(invSt)) !== stateKey(st)) fail("inv2 " + t);
    const chkInv = cloneState(invSt);
    applyMoves(chkInv, reverseInvert(sol));
    if (!isSolved(chkInv)) fail("inv solve " + t);
  }
  // eslint-disable-next-line no-console
  console.log("selftest OK");
}

if (process.env.MAKEFUN_SELFTEST === "1") selfTest();
else main();
