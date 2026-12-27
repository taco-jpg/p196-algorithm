# M17 boundary-fibre classifier SOURCE01

Status: source-only; independent peer and native verification pending.

## Exact finite domain

The module is `P196.UniformSixRelaxationProbe.Query22C0SeventeenBoundaryFibreClassifier`.
It imports only Lean. Rotation is `Fin 2`; phase is `Fin 4`, with physical even phase
`2 * phase.val`; fibre is `Fin 6`, in zero-based order.

The two literal tables are:
- outer last coefficient: [13,11,4,10,1,10,1,6];
- boundary inlet: [1,1,0,1,0,1,0,0].

FibreData fields are s,e,z,a,l,x,b,h,y, corresponding respectively to
A15,14; L15,14; A16,14; A17,13; L17,13; A18,13; L18,12; H18,13; A19,12.
The six complete literal rows match the reviewed DepthFourteenProfile exactly.

## Retained triples

This table is copied from the saved result, with physical phases and one-based fibre labels.

| Rotation parity | Actual even phase | Retained fibres |
|---:|---:|---|
| 0 | 0 | 3, 6 |
| 0 | 2 | 3, 6 |
| 0 | 4 | 3, 6 |
| 0 | 6 | 3 |
| 1 | 0 | 3, 6 |
| 1 | 2 | 3, 6 |
| 1 | 4 | 4, 6 |
| 1 | 6 | 6 |

All fourteen triples remain explicit in survivorTriples. The source uses zero-based
phase and fibre indices internally.

## Public API

- `fibreData : Fin 6 → FibreData`
- `outerLast : Fin 8 → Nat`
- `boundaryInlet : Fin 8 → Nat`
- `phaseAt : Fin 4 → Nat → Fin 8`
- `inletAt, outerAt : Fin 2 → Fin 4 → Nat → Nat`
- `trace : Fin 2 → Fin 4 → Fin 6 → Trace`
- `Necessary, Classified : Fin 2 → Fin 4 → Fin 6 → Prop`

The public trace retains all sixteen original field names and their exact formulas.
In particular, `trace.high32 = input.y / 10`. This is H19 at depth12. It is
not the selected zero at depth11.

Necessary unfolds to exactly these eight cuts, in saved order:

1. (input.z + inletAt rotation phase 0) / 10 = 0.
2. (input.z + 1) / 10 = 0.
3. trace.low11 = input.l.
4. input.a / 10 = 1.
5. (input.x + trace.low21) / 10 = input.b.
6. (input.x + 1) / 10 = input.b.
7. (input.y + trace.low32) / 10 = 1.
8. (trace.a42 + trace.low42) / 10 = 1.

## Theorem contracts

1. intrinsic_cuts proves cuts2,4,6 for every literal fibre.
2. classification states Necessary iff Classified for every Fin2/Fin4/Fin6 input.
3. allowed_fibres gives fibre.val=2 or3 or5 from Necessary.
4. excluded_fibres excludes fibre.val0,1,4.
5. fourth_fibre_phase gives rotation.val=1 and 2*phase.val=4 if fibre.val=3.

The finite classification and the finite intrinsic/index facts use `decide +kernel`.
A structurally recursive private finite-universal decision procedure supplies a
local computable instance; no classical decision procedure or native_decide is used.
The public corollaries apply classification, then the finite index facts.

## Physical scope

This module proves only a finite necessary-predicate classification. Root owns
the physical attachment: the same actual arrays, source-origin equality at row16,
a flat four-step origin window, the appropriate width, the original Fibre/profile,
rotation parity and actual phase must all be transported there. A retained finite
tuple is not claimed physically realizable. No unconditional margin15, whole-M17
exclusion, orbit search or P196 conclusion is claimed.

## Execution and provenance

The one saved diagnostic script and result were read by immutable Git identity.
The source tables and fourteen triples were copied from them. The author checker
compares literals and expression text; it does not execute the diagnostic, recompute
the 48 traces, test new tuples, or run Lean.

The first text-checker draft expected each JavaScript const declaration to end
in a semicolon. The saved script combines some with commas. That author-checker
assumption was corrected without changing the Lean source or saved diagnostic.
The final 88 text/data checks pass. Native elaboration, kernel verification and
audit output remain pending.
