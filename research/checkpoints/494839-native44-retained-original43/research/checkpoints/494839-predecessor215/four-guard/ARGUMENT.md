# Phase53 same-row fourth-bound guard

## Result

The new necessary guard removes exactly21 of the118 literal phase53 rows retained by source933b3a58c5fa8044f38da0c48a9c44bd28454818. The complement contains97 rows:21 with third coefficient4,41 with third coefficient5,35 with third coefficient7. These are necessary covers, not realizations.

The guard is:
```lean
q.getD 2 0 ≠ 4 ∨
  (9 ≤ q.getD 3 0 ∧ (q.getD 3 0 = 9 → 9 ≤ q.getD 4 0))
```

## Same-row proof

The accepted OuterThird53Ports.caps_fourth_obstructions is applied to the SAME original base b=0,80,160 and the SAME caps/rows. When the third coefficient is4, the fourth coefficient is at least9. If it is exactly9, the actual depth-four highCarry is1.

The boundary proof then retains the identity
```lean
highCarry (b+53) Q 4 = (Q.getD 4 0 + highCarry (b+53) Q 5) / 10
```
for Q=rows.getD(b+53)[] with width at least5. Its accessibility proof is the standard accepted normalization split, using norm_append_eq. The full actual edge and edge_partial_prefix at depth5 prove that the SAME depth-five carry is at most1. Therefore the fifth coefficient is at least9. No depth-three, depth-four and depth-five inlets are identified.

The18 direct rejected rows have third4 and fourth1,2 or8. The three boundary rejected rows are [12,10,4,9,6], [12,10,4,9,7], [12,10,4,9,8]. Literal membership proofs preserve all original row/node/context records from the saved classification. No original physical predicate is evaluated.

## Actual interfaces

caps_remaining53_retained takes capsB, the original base disjunction, width>=5 and membership in the unchanged parent remaining53. It returns membership in retained53.

caps_cover_retained53 composes the parent's214-to118 cover under its width>=6 premise.

The five entry consumers preserve the complete corresponding parent types except the theorem name and final list:
- caps_entry45_retained53
- caps_entry36_retained53
- caps_twelve_heads_retained53
- caps_forced24_code0_retained53
- caps_code3_retained53

They retain width>=15, phase27 and phase36 assumptions, exact Fin8 packed-carry equality and original source-prefix membership wherever present. No seed or code is inferred from a row match.

## Native evidence and limits

The exact OuterThird53Ports source b6669be996625336cbc19895cd15823760ab403b has SHA256 a06ba011a4ad95012b0e3cf271a2aad3c99cc69abe8235c8b5767493a7d27fab, matching the accepted-original record in94bde0aed28def17d7f73a6892972297475c6bfc. The complete original record and seven other direct foundation records are retained in NATIVE_SUPPLIER_CUSTODY.json. Historical UNCOMPILED source comments are not substituted for the later accepted-original evidence. This work performs no raw object decode/install or native execution.

All three new sources and the parent partition/reduction remain source-only/native-pending. Author comparison passes700 static checks. The comparison verifies full source/API identities, UTF8 intervals, saved literal joins, complete type deltas and accepted-source hash bindings. It does not execute Lean, the physical evaluator, an original physical guard or a recurrence.

## Other inspected suppliers

Exact accepted C4Back39bf9af3 and C13Boundarye6cb3dbf still require phase53 third6 in their applicable predecessor endpoints. Accepted OuterFourth53 also concerns third6/16. Accepted OuterJoint53To61 and Terminal53CarryDomain permit the remaining4/5/7 families.

Historical Outer53ResidualCover238990d8 omits all third4 rows but retains an unaccepted CyclicPrefixPhysical dependency and unexecuted finite obligations in the inspected source-only packet. It is not imported or adopted here.

The accepted CarryHistory remains a possible stronger temporal constraint, relating actual depth-three carries at53,55,56. Any future continuation must preserve those distinct physical carries; it must not treat them as independently chosen depth-five inlets.

## Preserved author metadata correction

The initial declaration extractor mislocated the internal let delimiter in norm_append_eq and the equation-style body of norm. Both complete source texts and full declaration spans were already correct. API_DELIMITER_CORRECTION.json retains before/after records; the final API has exact type+separator+body reconstruction. No Lean source changed.
