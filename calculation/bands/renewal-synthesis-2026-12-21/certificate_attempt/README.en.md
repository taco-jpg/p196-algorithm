> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Scalar-nine exterior attempt: UNDECIDED

Baseline: `taco-jpg/p196-algorithm` commit `9959500fc224934d808725feff52f5175b6bdf1d`.
Date: 2026-12-21 (America/Los_Angeles).
Outcome: **No decimal witness, new all-time theorem, or finite-scope exclusion.**

## Target and scope

The existing `Agent6NineRailCentreRenewal` even8a core has exact 24-phase renewal under clock `1000` and port `01000101` repeated. A matching period-72 exterior would close the whole family

`B ++ 9^k ++ C ++ 9^k ++ reverse(B)`

to the identical family with `k -> k+9`. The solver explicitly retains ascending and descending carries, the leading-one overflow partner, the one-column mirror lag, the prescribed port, and exact temporal closure. This is an existence search for a complete cycle.

`Clock0001ThreeDividesR` requires an exterior period divisible by 12. The chosen port's primitive period is 8, so the complete cycle period must be divisible by 24. `ReachDiskRounds6to8` reports the relevant periods 24 and 48 unreachable in its interface graph, under its stated equivalence premise (B); the period-72 target was left open in the baseline's round-9 report. Our clock `1000` with port `01000101` is equivalent, after a one-step temporal rotation, to clock `0001` with port `10001010` (the surviving round-9 alignment 1), not the alignments already excluded for every period. The initial period-48 probe was stopped as a duplicate once that later source was found; its output is omitted.

The newer `MultiCounterJunction` all-orbit exclusions apply to the specified `BandSpec`, including its overflow clock and both wire carry streams (`LeftBandOrbit.hWireC`, `hWireD`). They rule out the known p11 nine-wire and all three known p12 nine-wires for arbitrary periods, widths, centres, and multi-band stacks. They do **not** identify every neutral-nine wire with those streams: even8a's port `01000101` has density 3/8 (even8b's complement has density 5/8), while the three p12 streams have density 1/2. No temporal rotation or repetition makes those ports equal. This attempt therefore requires a **new exterior supplying a new port**, not a larger-period reuse of an excluded p12 wire. The B34 prefix selects a finite rooted segment; it does not require an unbounded growing W9 band, so the separate W0_p12 growth no-go does not by itself settle this family. The concrete decimal no-go computations are labelled COMPUTED with Lean-verified soundness in that report, not individually kernel-checked decimal witnesses.

All fresh period-72 runs returned **UNKNOWN**: unrestricted width 32 and B34-rooted width 64 with one-hot Glucose; B34-rooted widths 64/80 with bit vectors. CaDiCaL at unrestricted width 32 and Kissat at rooted width 64 also reached external 60-second limits. A timeout excludes nothing, including within the selected width.

## Reproduce

Dependencies: Python 3, `z3-solver`, `python-sat`, and the baseline repository. Run the commands from this directory. `repo_paths.py` first honors `P196_REPO`, otherwise detects an enclosing repository or a sibling `../p196-algorithm` checkout. The saved fixtures and `validate_controls.py` require no repository discovery.

```bash
python3 validate_controls.py
python3 exterior_cnf.py --period 12 --width 56 --seconds 15 --control --fix-control --out cnf_control_fixed.json
python3 exterior_cnf.py --period 72 --width 32 --seconds 50 --core even8a --out cnf_p72_k32_even8a.json
python3 exterior_cnf.py --period 72 --width 64 --seconds 50 --core even8a --root 34 --out cnf_p72_k64_even8a_root.json
python3 exterior_sat.py --period 72 --width 64 --seconds 55 --core even8a --root --out p72_k64_even8a_root.json
python3 exterior_sat.py --period 72 --width 80 --seconds 55 --core even8b --root --out p72_k80_even8b_root.json
```

`cnf_control_fixed.json` supplies the known N12 exterior. It passed SAT; `validate_controls.py` separately checks all 672 column equations and 12 literal decimal additions. Each control edge uses a fresh cap, so this does **not** supply one continuous returning decimal orbit.

## Independent review of the uniform-band encoding

The parent script is `../whole_template_attempt/uniform_exterior_sat.py`. Review found no carry, overflow-lag, or bit-width error for its stated fixed-width format. Its digit-mismatch guard checks nonpalindromicity of each **successor**. A certificate should choose the normalized first sum as its starting seed, or separately verify a canonical initial source realization.

A small positive control was found by the solver itself:

```bash
python3 ../whole_template_attempt/uniform_exterior_sat.py --period 6 --width 13 --base 4 --clock 011001 --scalar 4 --timeout 10 --out uniform_b4_control.json
```

Result: SAT in approximately 0.432 seconds, scalar cycle `[4,2,4,2,4,2]`, band gain 3 per six steps. The saved fixture passed the parent arithmetic checker. The independent `validate_controls.py` constructs canonical base-4 integers and checks 48 literal reverse/add transitions: two full cycles at starting band lengths 1, 2, 5, 20. This validates a **base-4 control only**.

For the symbolic uniform-band argument, both band carries equal the scalar's fixed carry `c`; every band output digit therefore equals `a=(s+c) mod b`. The overflow-edge condition sets the adjacent upper digit to `a`. These conditions give the full pairword identity for every positive band length, including both parities; they are stronger than the sampled arithmetic controls. Canonical source existence uses positive outer coefficient and an even midpoint coefficient. A closed scalar cycle consists of even coefficients because every scalar update doubles a digit.

Root/prefix options select narrower constructive families. An UNSAT outcome with a root/prefix constraint would apply only to that family. No Lean build or kernel proof was produced in this lane.
