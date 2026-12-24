# Remaining source ancestry for the 17159 consumer

Status: UNCOMPILED. This is a complete excluded Lean source and full imported audit, not an accepted result. There are13 public endpoints. Only accepted P196.Direct196Nongrowth.OuterOneSupport is imported. No active Lean tree, ref, branch, or native job is changed by this checkpoint.

## Three intended conclusions

For every positive seed n and any supplied canonical representation of its actual orbit row:

- At times t>=2, the paired prefix(10,6,18,0) is impossible.
- At times t>=4, the paired prefix(10,6,18,9) is impossible.
- At times t>=1, the first three paired coefficients(10,15,18) are impossible.

The consumer-facing declarations are numeric_after_two_no_106180, numeric_after_four_no_106189, and numeric_after_one_no_101518 in namespace P196.Direct196Nongrowth.Prefix17159RemainingAncestry. Their argument order is exactly n,t,hn,ht,d,L,hd. Their complete intended types are stored in endpoints.json and explicitly expanded in audit/ImportedAudit.lean.txt. The first two conclusions use this module's PrefixFour; its definition is exactly4<=L and the four coefficient equalities. The last conclusion uses the established DecimalPrefixObstruction.Prefix.

Root91's separate composition7f7d791e9605d45aaa4eeb7fc9f1c22852bf1b7b consumes those three interfaces. This module does not import that composition or the separate10690 ancestry module.

## Actual mathematical work

The source factors two shared private deductions while retaining the original physical carries:

1. Output first-three(10,6,18) forces nongrowth and source first-three(5,3,9), with low carry3=0 and high carry(L-3)=0. Fourth output0 forces source fourth0; fourth output9 forces source fourth4.
2. Output first-three(5,3,9) forces nongrowth and source first-three(2,11,14), with low carry3=1 and high carry(L-3)=0. Fourth output0 is impossible. Fourth output4 forces source fourth1.

The two-step chain is therefore

    (10,6,18,0) <- (5,3,9,0),

where the final row has no admissible positive predecessor of either carry type.

The four-step chain is

    (10,6,18,9) <- (5,3,9,4) <- (2,11,14,1) <- (1,5,17,0).

The third inverse preserves the same low/high cuts and forces its growth alternative to fail. The final row must be a genuine successor at the fourth-step endpoint. Accepted canonical_output_support would give Support5 17, which contradicts17<=5+9.

For(10,15,18), the growth branch has source outer9 and the second output at most9, contradicting15. The nongrowth branch forces source outer5, source second7, low carry2=0, and high carry(L-2)=1; the third output cannot reach18.

## Width and number identity

Every four-coordinate target used above has its fourth coefficient distinct from all first three. Symmetry rules out target widths4,5,6. The target therefore has width at least7 and every hypothetical growth source has width at least6. The coordinate3 physical equations are consequently inside the source width. The three-coordinate case uses the already accepted input_width_ge_four theorem.

The private canonical_pullback proof follows the inspected10690 source2d80b995, with attribution, and is copied here to avoid adding an unaccepted module dependency. Every use starts from canonical representations of the same actual source number and its actual successor. representation_next plus canonical_columns_agree fixes both the coefficients and the width; no unrelated existential word is substituted. The exact two/four-step endpoints construct the actual intermediate orbit representations. Their shifted versions use orbit_add and orbit_positive.

## Files and verification

- sources/Prefix17159RemainingAncestry.lean.txt: complete proof source, outside the verified build.
- audit/ImportedAudit.lean.txt:13 expanded full intended-type examples and13 matching axiom prints.
- endpoints.json: exact full types, source/audit pins, provenance, status, and consumer argument order.

All proofs use ordinary Lean tactics and the accepted dependency APIs, with no holes, admits, new axioms, or native_decide. No Lean process was available while drafting. Actual strict compilation, official same-object replay, and imported type/axiom audit remain pending. The source must not receive theorem credit before those stages pass. This checkpoint itself does not prove or disprove P196.
