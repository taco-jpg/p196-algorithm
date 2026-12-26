# Constructive X07 pairword synthesis with independent counter exchange

**Status: no decimal Lychrel witness or all-parameter return was found.**

This tranche introduces a direct CNF encoding and resolves one new finite synthesis predicate. The selected two-mode counter-exchange formula is **solver-reported UNSAT**. This is a bounded computational outcome, not a nonexistence theorem for decimal Lychrel numbers or arbitrary X07 renewals. No Lean or independently checked UNSAT proof is claimed.

## New predicate

Read the digit-template words most significant first. The two latent words are

```text
B0(m,n) = A U^m J V^n C
B1(n,m) = D W^n E Z^m F
```

`A,C,D,F` have length 8. The band lengths are `|U|=|Z|=3`, `|V|=|W|=5`. The middle collars have `|J|=3`, `|E|=6`.

A latent word B generates the symmetric full pairword of `B ++ nineComplement(B)`. The actual source used by the model can be any legal realization of that pairword; the independent checker constructs a canonical asymmetric realization. Each subsequent ordinary integer is determined exactly by normalizing the pairword.

The selected model asks for

```text
mode0(m,n) --12 additions--> mode1(n,m)
mode1(n,m) --20 additions--> mode0(m+1,n+1)
```

Both endpoints require equality of the **complete pairword**, rather than equality of one chosen digit split. The overflow words are `(10)^6` and `(10)^10`, adding 6 and 10 digits respectively. The full cycle would increase both counters by one.

The three linked parameter points are `(4,4)`, `(4,5)`, `(5,4)`. They share every template digit. The first five pair coefficients are pinned to the existing p8 root's phase-0 and phase-4 ports:

```text
phase 0: 17, 5, 0, 2, 1
phase 4: 17, 8, 17, 13, 2
```

These port values are reused from `calculation/boundaries/periodic-lattice-centres/data/lat2.txt` at repository commit `9959500fc224934d808725feff52f5175b6bdf1d`, as documented in the related archived synthesis. They are not new exterior cycles.

There is **no** quotient residue restriction and **no** quotient ancestry restriction. Every normalized intermediate integer, including each endpoint, must have an actual mismatched mirrored digit pair. An all-even pairword is permitted when its actual digits mismatch.

Compared with the related `P196_Renewal_Search_2026-12-21.zip` model, the counters are independent, the latent band order changes from 3/5 to 5/3, the endpoints require pairword equality, and charge/ancestry conditions are absent. The earlier archive used linked diagonal sizes, literal complementary-double endpoints, and a different phase-1 band order.

## Why counter exchange is not automatically physical seam reversal

The exchanged objects are latent B-word contributions. In the folded half-pairword, `B0` has macroscopic seam locations near `8+3m` and `8+5n`. `B1` has the same two locations, with the two contributing digit bands exchanged. Thus this predicate does not automatically require one physical seam to travel across the other in a fixed number of steps.

A necessary unresolved compatibility condition is the evolution of the outer periodic cross-field

```text
9 + U[i mod 3] - V[-1-i mod 5]
```

to the corresponding `W/Z` cross-field, together with the self-overlap fields that occur in the two parameter chambers `3m < 5n` and `3m > 5n`. Those bulk constraints were not imposed separately in the completed finite formula. A valid bulk solution would still need physical finite collars, an actual full return, and a uniform pumping argument. Finite propagation assertions need explicit carry-reset hypotheses; a run of coefficient 9 can transmit an incoming carry through its full length.

## Exact encoding and controls

`pairword_cnf.py` encodes ordinary decimal normalization directly as Boolean gates. A decimal pair coefficient p lies in 0..18. Given an incoming carry c, the normalizer computes

```text
carry_out = (p+c >= 10)
digit_out = p+c-10*carry_out
```

The next pairword is obtained by folding the actual output digits, including the leading 1 precisely when the prescribed overflow occurs. This avoids variable-length multiplexing and the large bitvector expression graphs used in the previous attempt. The encoding retains the complete finite integer trajectory; it does not substitute independently chosen local ports for a physical orbit.

`check_engine.py` checks every decimal coefficient/carry case (38), every decimal digit addition/complement case (100), and the uniqueness of every normalizer output. Parallel base-2 controls cover 6 normalizer cases and 4 digit sums. The known binary family `11 0^r 10` with a complementary second half is accepted for `r=1,2,5` under its four-step clock `1010`; independent integer arithmetic verifies every step and endpoint pairword. This is an existing positive control from `reports/bands/complementary/arithmetic-conditions-paper.md`, not a new decimal result. Its canonical pairword realization can differ from the displayed complementary-double source, while their next sums coincide.

All controls passed. Their output is `engine_controls.json`.

## Completed runs: one formula, two backends

The formula contains **215,872 Boolean variables and 872,545 clauses**. Its ordered clause-stream SHA-256 is

```text
931cfc890b5194a6f97126a9622ef90373f7720f501771be4509f3cd50a60025
```

| Backend | Limit | Outcome | Measured solve time | Peak process RSS |
|---|---|---|---:|---:|
| Glucose 4 | 90-second wall-time interruption | UNKNOWN | 90.281 s | 245,168 KiB |
| CaDiCaL 1.9.5 | 200,000 conflicts; external 150-second process guard | UNSAT after 4,101 conflicts | 5.637 s | 284,524 KiB |

The CaDiCaL wrapper explicitly checks that its formula hash matches the preceding Glucose run. This resolves the same finite predicate; it is **not additional mathematical coverage**. The successful second run ended normally before either limit. No SAT witness was produced.

The UNSAT status excludes exactly this linked-grid predicate with the stated word lengths, ports, clocks, and safety conditions. Families valid only above a larger starting threshold, another ratio chamber, other collars, different clocks, different bands, or another return format remain outside its conclusion.

## Reproduction

Dependency: Python 3 and `python-sat` (the executed version was `1.9.dev27`). No Z3 dependency is needed by this tranche.

```bash
python3 check_engine.py
python3 swap_renewal.py --seconds 90 --output swap_selected_4_5.json
timeout 150s python3 cadical_swap.py --conflicts 200000 --output swap_selected_cadical_200k.json
```

Run from this directory. `completed_runs.json` records exact source hashes, configurations, commands, statuses, limits, and the distinction between finite synthesis and an all-time proof. `PUBLICATION_SCOPE.md` records two precision corrections for the preceding checkpoint.

## Remaining proof obligation

A successful finite model would still need a uniform carry/insertion proof covering the complete parameter domain, exact restoration of every finite interface, and phasewise nonpalindromicity. Equality at three linked parameter points alone would not prove an infinitely iterable return. This tranche supplies no such model or proof.
