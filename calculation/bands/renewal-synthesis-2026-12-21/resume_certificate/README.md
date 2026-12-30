# Moving W20-to-scalar regeneration attempt

**UNDECIDED. No decimal witness, Lean proof, or new all-period exclusion.**

Baseline: `taco-jpg/p196-algorithm` at `9959500fc224934d808725feff52f5175b6bdf1d`.
Completed-run manifest: `run_manifest.json`. Date: 2026-12-21 (America/Los_Angeles).

## Complete target

The rooted p8/m20 fixture comes from the first record of
`calculation/periodic/lattice-formats/p8_scc.txt`: exterior width 39,
band width 20, band sum 180. The proposed family is

`B ++ W^q ++ J ++ [8]^L ++ reverse(J) ++ reverse(W)^q ++ reverse(B)`.

The left band follows its eight-phase rows; the scalar follows
`[8,16,14,10,2,4]`. The actual overflow clock is `10` repeated. A returned
junction with nonnegative exterior displacement and nonnegative scalar-length
gain would close both reserves. W20 has an odd coefficient in every phase;
retaining a complete W20 tile supplies a nonpalindrome guard.

The missing constructive object is still an **exact returned junction**.
The fixed-mask solver produced no model. The variable-width search produced
no closed profile cycle from its selected seeds before the width caps.

## Necessary ledger: specialization of prior work

The length/mod9 bookkeeping is prior art in
`reports/digit-carry/modular-charges/two-counter-slow-cycle-charge-condition.md` and `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`.
The spatial charge formulation is in `reports/digit-carry/modular-charges/period-three-kink-crystal-mod-nine-obstruction.md`.
This directory specializes those gates; it does not claim a new general theorem.

A literal return of the chosen exterior and scalar phases has `T=24r`.
Write the W20 gain as `e` whole tiles and the scalar-length gain as `delta_L`.
The overflow count is `T/2=12r`, so

`40e + delta_L = 12r`.

Pair-coefficient sum doubles modulo 9 on every true addition. Since
`2^T=1 mod9`, `sum(W)=180`, and the scalar is 8 at return,
`8*delta_L=0 mod9`. Thus `delta_L=0 mod9` and `e=3r mod9`.
For **both** gains strictly positive the first admissible case is
`r=13, e=3, delta_L=36`, hence `T=312`. For `r<=10`, the least positive
possible `e=3` already uses the entire length budget; `r=11,12` require
`e>=6,9`, respectively. At `r=13`, `e=3` leaves 36 scalar digits.
This minimum concerns only the chosen two-counter literal-return family.
`T=240,e=3,delta_L=0` is also arithmetically admissible when one reserve
may remain constant.

`ledger.py` checks these values and the exact moving-window charge residue.
The rejected preliminary suggestion `T=96,e=1,delta_L=8` has nonzero
residue. Passing a charge gate supplies no carry-compatible junction.

## Fixed translating-window equations

`moving_scalar_seam.py` uses 312 unknown junction rows of fixed width.
The prescribed mask is `00001000001000100000100010` repeated 12 times:
five one-column advances per 26 steps, total shift 60, velocity `5/26`.
The scalar gains 156 overflow digits minus twice the seam displacement,
giving 36. Its minimum positive initial length is 1 for this mask.

At each moving cut the model fixes **both** physical carry streams to the
periodic left band and scalar right band. Each junction coefficient keeps
its normalized lower and upper digits. At overflow phases the partner is
the preceding upper digit, including the actual left-band partner at the
first junction cell. A shift pins the newly absorbed left cell to the next
W20 row and inserts the right boundary output at the end of the new junction.
Without a shift that boundary output is pinned to the next scalar.
The junction returns exactly after 312 steps, and the 60-cell displacement
restores the W20 spatial phase. These constraints are sufficient for the
stated band identities at every permitted length if a model exists.

The width-16 solve returned **UNKNOWN after 55.484 seconds**. It excludes
nothing, including width 16. The existing `MultiCounterJunction` seam
exhaustions cover stationary seams through width 12 and velocities `1/8`
or `2/8` through width 10; they do not settle this prescribed `5/26` mask.
An inspected-repository text search found no prior `T312`/`5/26` target;
this is a deduplication check, not a claim of mathematical novelty.

## Variable-width profile-cycle search

`profile_cycles.py` computes exact infinite-band interface edges, retaining
all exceptional coefficients in a finite junction. It normalizes with
absorbing-band carry tables, then trims only coefficients that exactly
match the successor bands. The junction width and signed displacement may
change at each step. A state includes the 24-phase clock/scalar position,
the cut modulo 20, and the full junction word.

A repeated complete state would give a finite cycle. The code records its
signed W20 displacement and scalar gain; an inward-moving cycle cannot be
accepted as a self-renewing exterior. This avoids prescribing a velocity
or a constant junction width.

From all 381 initial junctions of length 0, 1, or 2 at the selected phase,
the width-80 search visited 10,771 distinct states: 116 paths exceeded the
width cap and 265 merged into already explored paths. **No closed profile
cycle was found.** A path may widen beyond 80 and later return; these runs
do not exclude that behavior or larger initial junctions. The separate
base-4 complementary-band probe also found no cycle; it is a failed
candidate probe, not positive validation evidence.

`AgentN16DecimalDefect22Clock` observes an **inward** W20 defect front:
the matching exterior loses five columns per 22 steps. Its sign is
`-5/22`; that report does not supply positive regeneration at `+5/22`.
The ledger also checks `T792,e9,delta_L36`, but no physical candidate for
that arithmetic case is claimed or searched here.

## Controls and reproduction

Run from this directory. All input fixtures are local. Dependencies are
Python 3 and `z3-solver`; completed environment versions are in the manifest.

```sh
python3 ledger.py
python3 moving_scalar_seam.py --control --width 3 --timeout 10 --out local_control.json
python3 moving_scalar_seam.py --band-control --width 7 --timeout 10 --out band_control.json
python3 check_profile_edges.py
python3 moving_scalar_seam.py --width 16 --timeout 55 --out w20_scalar_t312_j16.json
python3 profile_cycles.py --max-seed 2 --width-cap 80 --state-cap 100000 --out w20_variable_profiles.json
python3 profile_cycles.py --base4-probe --max-seed 1 --width-cap 40 --state-cap 20000 --out base4_profile_probe.json
```

The identical scalar field in base 4 and the nonconstant identical-W20
field both pass SAT and independent integer checks of every local column.
They validate moving-cut, carry, spatial-phase, and overflow-lag equations;
they do not include a compatible full centre or prove decimal existence.
`check_profile_edges.py` separately constructs canonical decimal sources
at all 24 temporal and 20 spatial phases, performs 480 ordinary integer
reverse/add operations, and compares the entire successor pairword with
the variable-width edge prediction. Every edge uses a fresh source;
these are functional-correctness controls, not an orbit-survival result.
