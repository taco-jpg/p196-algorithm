# N152CycleLift: exact two-lap N76 acceptance

**LEAN-VERIFIED, conditional on an accepted seam table.** For the original rec0/U20/V3 moving-wall fixture, acceptance of152 original edges with seam indices modulo152 implies acceptance of all456 absolute-phase edges. For every outer and inner repeat count `a,k ≥ 2`, the ordinary decimal reverse-and-add orbit returns after456 steps with repeat-count gains `(3,18)`, and its positive seed is palindrome-free at every time.

No accepted seam table is supplied. This does not establish a decimal Lychrel witness, exclude unrestricted N76 acceptance, or decide the orbit of196.

## Exact scope

The original absolute-phase `pieces` and `trims` are retained:

```lean
edge152 Q t := makeEdge (pieces t) (pieces (t + 1))
  (Q (t % 152)) (Q ((t + 1) % 152)) (trims t)
```

The main premise is `∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true`. No equality `Q76 = Q0` is assumed: phase75 targets `Q76`, while phase151 targets `Q0`. The full assembly repeats the152 seam rows three times with original absolute pieces and trims; phase455 again targets `Q0`.

The acceptance/all-time theorems have no width premise. `First152` and `Target` additionally record the width18 constructive specification, with a proved equivalence. Entries are raw pair coefficients; their bound18 is derived from actual acceptance. Optional `StrictSecondLap` is not a theorem premise or query restriction.

## Main endpoints

| Endpoint | Conclusion |
|---|---|
| `N152Audit.all456_from_first152` | Actual first152 acceptance implies all456 actual checks. |
| `N152Audit.first152_iff_target` | Width18 first152 acceptance is equivalent to width18 full456 acceptance. |
| `N152Audit.cycle152_ledger` | Length456; trim sums915/930; both minimum repeat counts2. |
| `N152Audit.full_cycle152_checked` | Full acceptance makes original `MovingWall.mwcycleOK` succeed. |
| `N152Audit.cycle152_return_from_first152` | `orbit 10 (seed Q a k) 456 = seed Q (a+3) (k+18)` for `a,k ≥ 2`. |
| `N152Audit.lychrel_from_first152` | The same premise gives `0 < seed Q a k ∧ Lychrel 10 (seed Q a k)`. |

Public `N76CycleLift.seed` and `seed_positive` are reused. They depend on `Q0`; their reuse imposes no period76 condition on later seams.

## Proof reuse

Public `N76CycleLift.localEdge_shift76_variable` already transports the exact original checker for arbitrary source/target seam lists, covering actual carries, padding rotations, unequal moving trims, and raw-list equality. Two applications give152-separated transport. The starting phase is below304, keeping both applications inside the published range below456. Modulo152 seam indices are retained, bounds come from actual acceptance, and strong induction subtracts152. Public modulo76 edge checks or repeated residues are never substituted.

An unrolled-seam chain joins consecutive original states. Structural trim-only equality identifies its length, trim sums, and minimum counts with the public N76 chain. Numeric ledger facts come from `N76CycleLift.cycle_ledger`; no literal ledger or border table is recomputed. Closure uses `pieces456 = pieces0` and `456 % 152 = 0`.

Original `MovingWall.mwchain_run` gives the ordinary return. Original `MovingWall.lychrel_of_mwcycle` gives palindrome freedom at every time. No model-row, residue, independent carry, saved domain, numerical solver, or finite-survival premise appears.

## Proved width18 residue and affine-row interface

The additional residue theorem derives the published38-entry table for each lap separately from `Width18 Q` and actual first152 acceptances. It invokes the old filter only on a proved75-edge prefix, then transports the second prefix through the existing physical76-phase theorem. Neither old modulo76 closing edge is assumed.

`N152Audit.Gates.exportedTable152` contains76 literal `(phase,residue)` rows. A kernel-checked equality ties this exact export to the imported first-lap table followed by its phase+76 copy. Every exported phase is below152 and every residue is below11.

For18 raw coefficients bounded by18, the quotient interface proves the alternating charge lies in `[-162,162]` and its Euclidean quotient by11 lies in `[-15,14]`. It proves exact equivalence between the residue and the bounded affine equation. The composed endpoint `N152Audit.Gates.first152_affine_gates` supplies one shared assignment

```lean
z t := alternatingSum (Q t) / 11
```

such that, for every exported `(t,r)`, `-16 ≤ z t`, `z t ≤ 16`, and `alternatingSum (Q t) - r - 11 * z t = 0`. Its only physical premises are actual first152 acceptance and `Width18 Q`; no residue or quotient assignment is assumed. The safe original `[-16,16]` domain matches the existing fixed-P196 numerical row format. This is a necessary constraint, not a feasibility assertion or a formal equivalence between an entire numerical model and the original checker.

## Verification and limits

All six modules compiled and independently kernel-replayed under8GiB/1200s/one-CPU limits. All32 printed endpoints were audited; only `propext`, `Classical.choice`, and `Quot.sound` occur. There is no `sorry`, `admit`, `native_decide`, new axiom, or kernel bypass. Independent semantic review checked modulo152 indexing, actual closure, ledger reuse, and final scope. Public relocation changes import paths only. The unchanged repository publication gate `python3 tools/verify.py --changed 8dde18bada34400a60fc23611bffa0b2c9592ca8` passed on the relocated form: all six modules built, all six independently kernel-replayed, and all32 endpoints passed the axiom audit. The gate took63.798 seconds with peak child RSS503128KiB under oneCPU/8GiB limits. All source and registry hashes matched before and after verification.

Constructing an accepted seam table remains a separate obligation. The N152/D20/width18 numerical query and its status are not theorem premises. Existing multi-lap seam ideas are not claimed as new; the contribution is this exact original moving-cut interface and complete modulo152 proof.

## Source map

- `lean/P196/Boundaries/Seam152/CycleLift/Target.lean`: definitions and index/displacement controls.
- `lean/P196/Boundaries/Seam152/CycleLift/Lift.lean`: imported transport, actual bounds, and 152-to456 implication.
- `lean/P196/Boundaries/Seam152/CycleLift/Assembly.lean`: original chain, ledger reuse, closure, ordinary return, and conditional positive Lychrel conclusion.
- `lean/P196/Boundaries/Seam152/CycleLift/Residues.lean`: necessary charge residues for both genuine laps.
- `lean/P196/Boundaries/Seam152/CycleLift/Quotient.lean`: exact charge and integer-quotient bounds.
- `lean/P196/Boundaries/Seam152/CycleLift/Gates.lean`: kernel-tied literal export and actual-acceptance-to-affine-row composition.

Primary dependencies are `P196.Boundaries.Seam76.AssemblyMod11.Data`, `P196.Boundaries.Seam76.CycleLift.VariableAcceptance`, `P196.Boundaries.Seam76.CycleLift.Assembly`, and `P196.Bands.MovingWall.Cert`.
