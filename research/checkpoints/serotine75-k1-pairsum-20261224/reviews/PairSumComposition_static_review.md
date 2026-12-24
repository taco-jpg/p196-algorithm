# PairSumComposition independent static review

Status: PASS_STATIC. This is a source review, without Lean execution, kernel replay, or imported-axiom acceptance. The future composition module is excluded from the initial three-target hosted run 51658282500 at candidate 0fd6a3d. Its PairSumWord64 dependency is pending that gate.

Reviewer: parent /root/formalization_audit; independent of the root-authored composition module. This review does not provide independent review credit for the reviewer's own ClearBit draft.

## Exact reviewed inputs

| Source | SHA-256 |
| --- | --- |
| /workspace/scratch/ab94f0bcaf66/formalization/checkpoints/next-composition/PairSumComposition.lean.txt | 962ca1ad5edb5e21fa864574dfe7583a921fafe74f2d2d65fda9b8cb1eef78bc |
| /workspace/scratch/ab94f0bcaf66/formalization/lean/P196/K1MaskNormalization/PairSumWord64.lean | 62adff68deb86f14633e68c7d50649a1e9c50cffca2d8f4936eae6733df21276 |
| /workspace/scratch/52c8af797959/k1_mask/source_capsule/lean/P196/K1MaskNormalization/Word64.lean | 813a524571bd98cc2677e5c5d33248dbc340b69ea7f9a2464737a60263c40d7a |

Reference operations inspected in /workspace/scratch/52c8af797959/k1_mask/reference/kinkdfs_mask.cpp: norm at lines 43-49, pairSum at lines 51-55, 和 their use at lines 77-88. This is a semantic source comparison, not C++ compiler or ABI verification.

## Theorem-by-theorem findings

### normalizedPairSum64_sound

The fixed input coefficient/carry witnesses remain bound throughout the proof. The left normalization uses exactly p, x, cm, c; the right uses exactly q, y, cn, d. The resulting pairSum membership is exactly ((x + c) % b) + ((y + d) % b). Its two carry conjuncts retain exactly (x + c) / b in normCarry32 b p cm 和 (y + d) / b in normCarry32 b q cn. There is no existential witness substitution.

Coefficient-mask legality yields x < 2 * b - 1 和 y < 2 * b - 1 through has_index_lt. Under 2 <= b, these imply x <= 2 * b - 2 和 y <= 2 * b - 2, as required by the accepted norm64_sound interface. These are linear natural-number obligations suitable for omega.

The two norm64_bounds projections supply the exact digit-mask bounds expected by pairSum64_sound. The public norm64_bounds conclusion uses (norm64 b p cm).1, which definitionally reduces to normDigits64 b p cm. The local has predicate definitionally reduces to the raw testBit equality returned by norm64_sound. Unfolding normalizedPairSum64 at the final exact is also definitional.

### normalizedPairSum64_lt

Both accepted normalization bounds establish digit support below 2^b. The pairSum64_lt conclusion is exactly the stated next-stage coefficient support below 2^(2*b-1). The retained base assumptions 2 <= b <= 32 prevent the word operations used in the dependency from wrapping relevant support. No input mask or base assumption is weakened.

### norm_after_pairSum64_sound

The original inputs satisfy x < b 和 y < b via has_index_lt. Thus x + y <= 2*b-2. pairSum64_sound retains exactly coefficient x+y in the exact pairSum64 a z output, after which norm64_sound uses the SAME cm 和 binary carry c. The output digit 和 carry are precisely (x+y+c)%b 和 (x+y+c)/b. Parenthesization matches the root7 interface definitionally.

## Interface 和 scope checks

- The namespace P196.K1MaskNormalization.PairSum can resolve the existing parent namespace normalization constants.
- The new composition code imports the existing normalization module unchanged.
- The carries c 和 d are scalar binary witnesses. The UInt32 carry masks may encode both values; the statement does not confuse mask value 3 with a scalar carry bound.
- Pointwise soundness requires c <= 1 和 d <= 1, plus exact membership in the corresponding input masks. No additional bound on the whole input carry masks is needed by norm64_sound.
- The conjunction retains the same selected coefficient/carry witnesses. It does not assert that arbitrary output digit/carry cross-products admit a joint witness.
- The local statement does not claim completeness of normalization, window-index correctness, directional-sweep correctness, DFS exhaustion, or existence of a physical P196 trajectory. The module header states the relevant exclusions.
- Original pairSum shifts, clear-lowest-set-bit loop, accumulator, 和 word-width conditions remain the responsibility of PairSumWord64 和 its dependencies; composition introduces no alternate loop.
- No source changes or additional proofs were made during this review.

## Acceptance limit

No definite mathematical gap or Lean-interface mismatch was identified. The three new endpoints remain uncompiled source until a future gate includes this exact composition module 和 its complete dependencies. The embedded #print axioms commands are requests, not verification results. PASS_STATIC must not be reported as a successful Lean build or proof acceptance.
