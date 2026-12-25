# E8 tail carry-response separation

Status: **source prepared; uncompiled; independent source review pending**.

The module `P196.NeutralNineCap.EightBulkTailCarrySeparation` contains three proposed endpoints. It imports only the already accepted `P196.NeutralNineCap.EightBulkPrefixReturn`. The original615 metadata closes all99 project dependencies; no pending reference-prefix or padding module is imported.

## New mathematical interface

For a coefficient `c <= 18`, the pair `(c / 10, (c + 1) / 10)` records its response to both binary carries. The three exact classes are reset0 (`0..8`), transmission (`9`), reset1 (`10..18`).

For the SAME physical `ReturningRightCaps (304*k) R`, with `k > 0`, the proposed theorem says that **every ten-edge window contains a row whose ordered cap response list differs from the row304 steps later**. All rows are read modulo the original full304*k period. Every physical Accept condition 和 the true closing edge remain premises.

If the first four cap coefficients equal `(word t).take 4` for every row, the difference must lie in the SAME actual omitted tail. This specialization adds no reference-inlet equality; the actual full-cap carries determine every inlet 和 exit.

## Existing theorems reused

Equal ordered response lists produce equal complete carry histories for common binary inputs. The generic accepted `ten_steps_coalesce` then identifies the complete rows after ten steps, using five actual aligned odd frames. Original deterministic Accept edges propagate this equality to a phase-preserving shift. The derived same-phase closing equality supplies a real304-edge returning cap, contradicted by the already accepted `EightBulkMass.no_returning_right_caps304`.

The shorter return is derived from complete-row equality; no period shortening is assumed. The accepted First228 source supplies exact generic frame adapters only. Its228-step physical model is not imported or identified with E8.

## What remains unresolved

The theorem would exclude lap-stationary response patterns, even when coefficients vary inside each response class. It also excludes the earlier scalar-only projection example in record `c729cf8d4d77dd287dc1755e2e2ea8a67530defb`: all its coefficients lie in reset0, so its response list is constant. That earlier example was never a physical cap.

There is still no derived class-recurrence premise for arbitrary physical tails. Fixed boundary carries can conceal internal response changes. Finite signatures may repeat only after an allowed multiple of nine laps. The statement gives neither all-row reference-head rigidity, First23 alignment, a physical returning-cap witness, nor an all-width exclusion.

## Packet boundaries

- `CONTRACT.json` records exact public types, options, accepted APIs 和 remaining obligations.
- `ACTUAL615_DEPENDENCY_BINDINGS.json` preserves99 original source/object/provenance records. No object bytes were reread.
- `ORIGINAL_API_LOCATORS.json` gives exact immutable source locators.
- `STATIC_SOURCE_CHECKS.json` records text-only checks 和 exact reused proof-body regions.
- `MISSING_CLASS_RECURRENCE.json` records the sharper exclusion 和 the unresolved geometric implication.
- `history/` preserves the earlier local draft 和 its exact one-insertion inverse.

No compiler, kernel replay, predicate, graph census, helper, intake, source freeze, ref or job was invoked. No proof acceptance is claimed.
