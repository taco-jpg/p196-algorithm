# N76BoundaryControlCoverage — actual LEFT6 carry implication

**Label: LEAN-VERIFIED.** The verified claim is an actual-carry implication for
the fixed original N76 fixture. It is not an exclusion of that fixture, a
construction of an accepted seam, or a decision of the decimal conjecture.

## Exact statement

Write `s(t)=floor(10*t/76)`. For every `t<76`, `leftSix t` is the six
coefficients of the public outer band U beginning at index `s(t)`. Assume
only that `(Q t).take 6 = leftSix t` and the original `edge Q t` is accepted by
`mwedgeOK 10`. Then its actual high carry at junction cut `s(t)` equals the
periodic U carry. The same holds at `s(t)-neutralRun t`.

These two local endpoints have **no seam-width premise**. In particular, they
do not assume width 18, a right control, separately selected carries, an
integer-model equation, a saved domain, or a solver verdict. The prefix
equality itself ensures that the six specified source coefficients exist.

`neutral_run_exact` verifies the complete preceding run of coefficient 9.
Its length is one at phases 19, 26, and 68, and zero at every other phase below 76.
It also verifies that the run fits inside the left padding and that the next
preceding coefficient is not 9. The extra cut therefore uses no truncated
subtraction. Its historical model column label is `22+s(t)-neutralRun t`;
this label is not a canonical decimal position in the full integer.

`Shape Q` records the discarded combined boundary specialization: width 18,
the saved homogeneous LEFT6 word at indices 0..5, and the saved homogeneous
RIGHT5 word at indices 13..17, for every phase below 76. The seven middle
coefficients remain free. `shape_forces_old_extra_high` derives the same
actual extra-port equality at all 76 phases from this Shape and the original
accepted edges. Width and the right word appear only in that combined
predicate; the local carry proof uses neither.

## Proof mechanism

Reverse normalization of the actual junction factors at the end of its known
left padding plus six pinned coefficients. Original acceptance bounds the
actual suffix carry by one. The finite proof evaluates both possible suffix
carries for each of the 76 phases; the known word resets them to the same U
carry. A second factorization reaches the exact extra cut, including the
three preceding neutral runs. No independent carry input is substituted for
the actual suffix normalization.

| Registered endpoint | Scope |
|---|---|
| `N76CoupledControls.control_lengths` | The public LEFT6 and RIGHT5 words have lengths 6 and 5. |
| `N76CoupledControls.neutral_run_exact` | Exact preceding neutral run and in-range subtraction. |
| `N76CoupledControls.actual_left_six_high` | Accepted edge plus LEFT6 fixes the actual seam high carry. |
| `N76CoupledControls.actual_old_extra_high` | The same premises fix the old query's precise extra high port. |
| `N76CoupledControls.shape_forces_old_extra_high` | The combined Shape supplies that equality at every phase below 76. |

## Prior controls and numerical provenance

The recovered `P196_RootedAllPhaseMod11_Continuation_2026-12-21` package already
contains `root_binary_run2/private_lean/BoundaryPathControls.lean`. That prior
certificate checks two separate homogeneous boundary paths: LEFT6 and RIGHT5.
Its source SHA-256 is
`588a0c4eb66a253d2e4b7a049a6dd0d920179c8a9d71e0b9093a6776a59c47d3`.
The corresponding saved control JSON has SHA-256
`b589ac7304e5f639a3f8f9c50b45911932a907ea114206d67ade3d8c185236cd`.
The present audit matches all 836 proposed coefficient pins to the public
fixture, reversing the stored right word into junction order. These separate
paths do not provide a common U-to-V seam.

The historical `constructive_cycle/mw_sat6.cpp` query used base 10, clock 10,
period 76, translation +10, width 18, unrotated rec0 U and V=`[10,10,4]`, with
cuts `L=22+s(t)` and `R=L+18`. It froze high carries through the inclusive cut
`L-neutralRun(t)`. Its source SHA-256 is
`1cecf16c28f2598809bd47d9cab03951adbd054826260d44688edf403ab60391`.
The saved log records a solver observation of UNSAT with 46359 variables,
252668 clauses, and 572.73 seconds. Left boundary depth 6 and right depth 5 were
processed. This numerical observation is **not** the Lean-verified claim.

The new implication shows that the proposed fixed controls already impose
the historical extra-port restriction. For duplicate-work coordination, this
choice is therefore retained as covered by the old computational scope and
was discarded without a new numerical run. The old encoder, SCC projection,
domain reductions, and complete map from physical acceptance to its retained
CNF have not been formally certified here. The original temporary DIMACS was
deleted and no checked UNSAT certificate was retained. No physical exclusion
is inferred from that historical observation.

## Verification and files

The one-module source is
[`lean/P196/Boundaries/Seam76/BoundaryControlCoverage/Coverage.lean`](../../../lean/P196/Boundaries/Seam76/BoundaryControlCoverage/Coverage.lean),
with registry
[`lean/registry.d/boundaries/seam76/boundary-control-coverage/N76BoundaryControlCoverage.json`](../../../lean/registry.d/N76BoundaryControlCoverage.json).
The source is byte-identical to the privately compiled and independently
kernel-replayed version, SHA-256
`912c94ea6a51ca8ec87ad681a789e54cb268726af3765b7bece5adb701bff293`.

Compilation exited 0 in 13.84 seconds, peak RSS 651800 KiB. Independent
`lean4checker` replay exited 0 in 4.13 seconds, peak RSS 529460 KiB. Each invocation
used one CPU, an 8 GiB address-space cap, and 1200-second CPU/wall caps. The two
finite data endpoints have no axioms; the three actual-carry endpoints use
only `propext` and `Quot.sound`. Earlier elaboration failures remain preserved
in the private verification package.

The verified implication prevents repeating this boundary choice. It leaves
the unrestricted N76 construction, a decimal Lychrel witness, and the orbit of 196
unresolved.

## Public-path gate

The unchanged repository command `python3 tools/verify.py --changed e5e92b15dc09941591e4d5683c375007a9fa9d51` completed with `ALL CHECKS PASSED`. It compiled the public module, independently replayed it with the official Lean4 checker, and audited all five registered endpoints. The gate took 91.309 seconds, peak child RSS 747856 KiB, with one CPU and an 8 GiB address-space cap. Source and registry hashes stayed unchanged through the gate.
