[![Bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129?ref=h379tqrk)
[![Rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/karmilanerila/rubiks-cube-solver-01-run-20261129/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129?ref=h379tqrk)
[![Reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/karmilanerila/rubiks-cube-solver-01-run-20261129/reward.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129?ref=h379tqrk)

# Rubik's Cube Solver

A fast, deterministic Rubik's Cube solver for the [make.fun bounty](https://make.fun/c/rubiks-cube-solver-01-run-20261129?ref=h379tqrk): one program answers all 10 instances of a set in a single run, writing the shortest move string it can find for each scrambled cube.

## How it works

- Cubie model (corners + edges, permutation + orientation). The six quarter-turn move tables were derived from the 3D geometry of the facelet net and verified against the competition's reference cube (200 random move sequences agree facelet for facelet).
- Kociemba two-phase search: phase 1 reaches the subgroup G1 (everything oriented, slice edges in the slice), phase 2 solves inside G1. Both phases are IDA* searches guided by combined pruning tables built at startup by breadth-first search (slice x twist, slice x flip, corner-perm x slice-perm, edge-perm x slice-perm).
- The search runs once per axis (U/D, R/L, F/B as the phase-1 axis) and keeps the shortest solution. Phase-1 solutions are tried most promising first (lowest lower bound on the total length).
- Deterministic by construction: every search is bounded by a fixed node count, never by the clock, so two runs on the same set produce byte-identical output.

## Results

Practice set (kit scorer): **720,319** — all 10 instances solved, solutions of 16–20 moves (par 14–16), up from V2's 719,354 and V1's 648,970. The house baseline two-phase 1.0.0 scores 564,967 on the same set. A local check solves 20 random 16–18-move scrambles, all solved (average 17.5 moves).

## Running it

Node 22 or later, no dependencies, no network:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

It reads `<input>/<id>/cube.txt` for every instance directory and writes `<output>/<id>/solution.txt` (moves separated by whitespace, half-turn metric). One run takes about 28 seconds for a 10-cube set, well inside the 60-second wall budget.

## License

MIT — see [LICENSE](LICENSE).
