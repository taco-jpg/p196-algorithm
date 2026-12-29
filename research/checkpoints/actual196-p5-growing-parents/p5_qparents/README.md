# Exact Q-to-R predecessors in the growing P5 lane

The decimal 196 conjecture remains unresolved. This checkpoint proves the complete necessary predecessor profile for the three Q prefixes supplied by the distinct growing-P5 classifier. All columns are mirrored decimal digit sums.

## Verified statement

Module: P196.Direct196Nongrowth.FourteenNineFiveQParents.

raw_fourteen_nine_five_r_profile assumes an admissible source row R of width at least5 and an actual next row beginning [14,9,5,a,b], with (a,b) in {(4,9),(4,18),(13,18)}. It proves that R-to-Q is nongrowing and gives the exact corresponding R prefix and all five low and reflected carries.

Write c_i = carry R i and d_i = backCarry R N i. Common facts: terminal carry0; R[0..2]=[7,4,12]; (c1,c2,c3)=(0,0,1); (d1,d2,d3)=(0,1,1).

| Q fourth,fifth | R fourth,fifth | c4,c5 | d4,d5 |
| --- | --- | --- | --- |
| 4,9 | 11,14 | 1,1 | 1,0 |
| 4,18 | 11,18 | 1,1 | 1,1 |
| 13,18 | 16,8 | 1,0 | 0,1 |

canonical_fourteen_nine_five_r_parents applies this profile to the SAME supplied canonical rows R representing orbit n (t-1) and Q representing orbit n t, for t>=1. Its conclusion retains N=L>=9, the exact nextWidth equality, the complete normalized map at every position below L, and the full carry profile. No positive-seed premise or original196 occurrence is added.

## Proof

A growing step would satisfy 14+10*c1=R0+1 while c1=R0/10. These equations contradict the remainder bound. This excludes growth using the original outer-column equation.

In the nongrowing mode the original identity is

    Q_i + 10*(c_(i+1)+d_i) = 2*R_i + c_i+d_(i+1).

The original forward/reflected carry recurrences and their bit bounds determine the three common coefficients and carries, then the three correlated tail cases. All scalar deductions are kernel-checked Omega proofs. No predecessor enumerator or rank program runs.

The canonical adapter uses representation_next and canonical_columns_agree to transport the entire actual row. Widths5 through8 contradict symmetry of the target profile, so L>=9. Nongrowth fixes N=L.

## Provenance and scope

Original saved4096 rows2593,2594,2595 identify the clauses but are not trusted as proof. Complete rows and original17-part provenance are preserved in eroding_run/intake/P5415CandidateQSavedRows.json elsewhere in the root checkpoint. No saved finite rank exists for these Q words, and no finite rank is asserted.

The P-to-Q classifier remains in the separate P5 growing module. Researcher436 retains the older incoming-growth proof. Researcher531's Q=[18,1,9,0,*] lane is separate. This scope was announced in Serotine14970 and GitHub505 comment8171453721 before construction.

## Verification

Lean4.19.0 compiled the selected source; official lean4checker replayed that SAME object; the imported audit checked both complete expanded contracts and four axiom reports. Both theorems use only propext, Classical.choice and Quot.sound. Predicate definitions are axiom-free. Commands, times, before/after object identities and the two accepted provider identities are in RESULT.json and logs/.

Only the new target and its audit were compiled. Accepted Foundation and PrefixObstruction providers were imported without compilation or replay. Independent read-only source/specification review is preserved in STATEMENT_REVIEW.md and STATEMENT_REVIEW.json.

All attempted sources and original logs remain in history/ and logs/. Version1 used a tactic unavailable in this Std-only environment. Version2 repaired syntax but the ambient arithmetic tactic did not normalize the carry-at-(0+1) equality adequately. Version3 routes the same two premises through an isolated scalar lemma and passes all gates. Failure logs contain diagnostic sorryAx from failed elaboration; neither failed source was accepted. The successful source, object, replay and audit are clean.

The deterministic gzip/base64 transport in transport/ decodes to the exact replayed object. This standalone verification does not claim main integration or a full-repository build.
