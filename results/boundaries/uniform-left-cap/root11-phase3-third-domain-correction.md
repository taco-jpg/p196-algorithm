# Root pair eleven: corrected third-cell restriction

## Current corrected result and historical counterexample

[RootPairElevenPhaseThree.lean](../../../lean/P196/Boundaries/UniformCaps/UniformLeftRootThird/RootPairElevenPhaseThree.lean) and [RootPairElevenPhaseThreeCounterexample.lean](../../../lean/P196/Boundaries/UniformCaps/UniformLeftRootThird/RootPairElevenPhaseThreeCounterexample.lean) are mapped by [the five-endpoint registry](../../../lean/registry.d/boundaries/uniform-caps/uniform-left-root-third/UniformLeftRootPairElevenPhaseThree.json). The first owns `root_eleven_third_of_phase_three_domain`, `returning_left_rotation_zero_root_eleven_third_domain` and `checked_left_rotation_zero_root_eleven_third_domain`; the second owns `root_eleven_phase_three_zero_counterexample` and `proposed_root_eleven_phase_three_domain_false`.

The corrected physical implication retains original `ReturningLeftCap 0 Q`, width at least three, `tail1 (Q 0) = 11`, actual opening edges and genuine prefix carries. It restricts `tail2 (Q 0)` to `[0,2,4,6,9,11,13,15]`. This uses the original 228-row uniform cap; no spatial-three 684-row predicate is substituted.

[The earlier source review](../../../research/boundaries/uniform-caps/construction-reviews-20261224/root_pair_eleven_review.json) and [failed diagnostics](../../../research/boundaries/periodic-caps/structural-build-diagnostics-20261224/completed_51585953543/RootPairElevenPhaseThree.errors.txt) remain exact records of the invalid generic alphabet. The counterexample formalizes the local sequence below and refutes only that old universal `TwoTailStep` implication. It is not a complete physical cap, a cap-nonexistence theorem or a P196 result.

[The complete canonical structural receipt](../../../docs/audit/history/structural_cap_696a4dd_report.json) accepts both current sources in the 43-module/11-group/75-entry gate, with 43 fresh replays. Earlier pending language and the compile-only attempt that failed elsewhere remain history. No erroneous old constraint is promoted into an active cap exclusion.

## Original packet note (retained historical wording)


For the original rotation-zero returning LEFT cap, width at least three and root penultimate eleven, the corrected target domain is `[0,2,4,6,9,11,13,15]`.
The first opening equation retains its actual incoming carry: `z1 = 1 + (w0+k0)/10 + (w0+1)%10`.
The prior uncompiled alphabet `[1,3,5,7,10,12,14,16]` omitted that carry and is not retained as a theorem claim.
All three actual opening edges, their shared physical carries, the checked phase-three last-cell domain, and the complete original row checker remain in use.
The generic three-edge draft already admits the explicit local sequence `(11,2) → (2,4) → (4,8) → (4,12)` with all displayed prefix values zero; a separate Lean counterexample draft preserves this correction.
Actual failed-build diagnostics remain at f91cb4b2cc5836b7e80fdb339a73c1e9320f4ffc; corrected compilation and official replay are pending.
The local sequence is not asserted to extend to a full returning cap.
No cap or Lychrel witness is claimed, and P196 remains unresolved.
