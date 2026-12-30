# Actual N76 internal 6/12 separator exclusion

## Verified conclusion

No accepted original N76 sequence of 76 width18 seams can keep both zero-based seam coefficients 8 and 9 equal to 6 at every even phase and 12 at every odd phase. These entries are raw pair coefficients, whose allowed range is 0..18.

The Lean endpoint is `N76Construction.R6Separator.no_internal_r6_separator`. Its sole explicit premise is that every original `mwedgeOK 10 (N76AssemblyMod11.edge Q t)` check accepts for `t < 76`. Its conclusion negates `Shape Q`, which contains the width18 condition and all 152 fixed coefficients. No solver outcome, model equation, modulo11 constraint, independent carry assignment, or saved narrowed domain is an additional premise.

This result excludes the proposed internal separator family. The unrestricted N76 construction, existence of an ordinary decimal Lychrel number, and the behavior of 196 remain unresolved.

## Actual normalization and moving coordinates

`R6PhysicalClock` reads historical model column `c` at actual junction index `c-22`. Original acceptance supplies the true growth bit, both normalization carry streams, their bit bounds, their decimal digit intervals, and the raw coefficient recurrence. Every source and target index is checked before that recurrence is used.

If one historical column has consecutive values 6,12,6,12 starting at an even phase, its adjacent even-phase predecessor coefficients each belong to `{6,15}`. The intervening odd predecessor can be 12 or 17. Its actual growth-step emission is at most 16: the low digit is at most 7 and the other normalized digit is at most 9. Therefore the odd predecessor is 12 and the next even predecessor is 6.

The finite cone proof applies this implication at the actual displacement `floor(10*t/76)`. At depth `k`, it proves the clock at phases `t,t+1` whenever

```text
2*k <= t,  t + 2*k + 1 < 76,  24 <= c,
22 + displacement(t + 2*k + 1) + 8 <= c + k,
c <= 22 + displacement(t) + 9.
```

At `k=12,t=24,c=24`, those literal inequalities hold. The clock forces `P Q 24 24=6`. At that phase the known left padding is `[17,3,1]`, so the same actual junction entry is definitionally 1. Lean closes the contradiction.

The exceptional scalar-fiber mechanism already occurs in `Core/AlternatingScalarBoundary.lean`. The new proof supplies its finite affine interface, derives the premises from actual N76 normalization and edge equations, and handles the exact moving-coordinate cone. The old infinite fixed-root theorem is not assumed to apply to this moving fixture. The separate local separator normalization facts reuse the existing `AbsorbingBand.norm_replicate_absorb` theorem.

## Constructive query

The motivating query retained the original 9,776 variables, 12,616 rows and 40,072 nonzeros. Only the 152 coefficient bounds above changed. All other bounds and every row were preserved. Both saved unconditional-domain tables allowed all 152 values; that was only a preflight.

The saved left-depth6 and right-depth5 homogeneous controls did not determine the five remaining interface coefficients or establish compatible coupled carries. They contributed no extra pins.

One stock SciPy/HiGHS call reported infeasibility during presolve in 0.196 seconds, with no branch nodes, LP iterations, or candidate. Limits were 120 seconds of solver time, 180 seconds of wall/CPU time, 8 GiB address space, and one CPU. The worker finished in 1.149 seconds at 76,472 KiB peak memory. The formal exclusion above is a separate proof from original accepted-edge semantics.

| Input | SHA-256 |
| --- | --- |
| Original model | `ff1c08f1f6ee6d1d571bd7b21ff60ac7ecb58ef40d752768483ff07aa501b4b3` |
| Specialized model | `08b33e784c3bdaeabc4479a872d3c1037aeafc7080f2cd2bab9d0e85f43ea000` |
| Specification | `37c4688b995beb4541905e5d92937aaf617ddcab247f569e749bd46368406cf3` |

## Verification status

All four private modules compiled and independently passed the pinned kernel checker under 8 GiB/1200-second/one-CPU limits. Eleven explicitly printed endpoints use only the allowed standard axioms `propext`, `Classical.choice`, and `Quot.sound`; the literal outer coefficient theorem uses none. Failed elaboration attempts are preserved separately.

Only import paths changed in the public candidate. The unmodified official repository gate `python3 tools/verify.py --changed cf482bc48a9006c7468237f4442082f1fe72ed77` passed: four public builds, four independent official kernel replays and eleven registered endpoint audits. Gate duration138.211 seconds; peak child RSS1056320 KiB. One CPU,8GiB and 1200-second per-process bounds remained in force. Source hashes matched at both ends. Independent complete semantic, scope, provenance and import-only review passed.
