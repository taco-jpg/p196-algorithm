# SAME fourth predecessor of the returned [9,14,10,2] growing arm

## Exact scope

The sole public theorem keeps the ten original caller parameters of the imported three-predecessor cover. Its time guard is strengthened from `3 <= k` to `4 <= k`; its width guard remains `5 <= W`. The complete original nongrowing alternative is returned unchanged. In the growing alternative, the SAME third canonical row C at time k-3 has width L, L+1=W, prefix [11,6+9z,15,9], actual upper carry z, 和 all previously supplied lower/upper cuts.

The additional conclusion supplies a canonical row E at time k-4, at the SAME width L, with a nongrowing transition into C, the complete in-range next-column equality, prefix [5,13+4z,7+10z,4+5w], lower cuts [0,0,1,z,w], 和 reflected cuts [0,1,z,0,1-z]. The variable w is explicitly the actual carry at E's lower cut4; w<=1 和 w<=z.

This is a necessary conditional cover. It asserts neither occurrence of either branch, whole-history realizability, contradiction, a terminal condition, nor a global original196 selector.

## Canonical time 和 width transport

The imported public theorem supplies its original witnesses A, B, C without selecting another history. The strengthened caller gives 0<k-3. The existing representation-next/canonical-length/value-injectivity adapter selects the actual canonical predecessor of C.

The supplied L>=4 is enough: if L=4, symmetry of C's canonical folded columns equates its first coefficient11 with its fourth coefficient9. Hence L>=5. This derives the adapter's width guard instead of introducing another caller hypothesis. The preceding predecessor width is at least4. Its actual overflow would make the emitted outer column at most10, contradicting11. Thus the transition is nongrowing and its width equals L. The new canonical time is (k-3)-1=k-4.

## Four exact nongrowing cells

For one predecessor row P of width L, write low_i=carry P i and high_i=carry P (L-i). A cell at i obeys:

- low_(i+1)=(P_i+low_i)/10;
- high_i=(P_i+high_(i+1))/10;
- output_i+10*(low_(i+1)+high_i)=2*P_i+low_i+high_(i+1).

All coefficients are at most18; all carries are binary. These equations are supplied by the copied NgCell adapter from the accepted Foundation transition identities.

The outer output11, with low0=high0=0, forces P0=5, low1=0, high1=1. Output1=6+9z then forces P1=13+4z, low2=1, high2=z. Output2=15 forces P2=7+10z, low3=z, high3=0.

The fourth output9 retains three cases:

| z | w=low4 | P3 | high4 |
|---|---|---|---|
| 0 | 0 | 4 | 1 |
| 1 | 0 | 4 | 0 |
| 1 | 1 | 9 | 0 |

Thus P3=4+5w, w<=z, high4=1-z. The valid x=9 wrap is explicitly present. No fourth-carry bit is chosen independently of the SAME predecessor.

## Proof 和 reuse boundary

Five private utility declarations are copied byte-for-byte: NgCell, ng_cell, same_canonical_columns, actual_predecessor, 和 the explicit-carry growing_outer_at_most_ten helper. The existing public three-row theorem is called once. Its proof is not duplicated.

The new scalar proofs use ordinary omega with explicit equalities/conjunction construction. The source does not simplify a residual conjunction and then invoke omega on an empty goal context. The current source uses only established Core tactics and the fixed resource options.

The 42 author checks establish source/API/provenance structure. A separate saved pure-JavaScript diagnostic checks exactly532 assignments in the four newly authored scalar implications, with eight satisfying assignments 和 no counterexample. It is neither a whole-word search nor Lean acceptance. R126 provided a complementary symbolic cell check; that check is not an independent full source review.

## Status

Paired source/full audit: 608bb617d1af5c32bf724783a01c0b849a4ee9b1. Both were fully read back before handoff. Independent source review 和 all native verification remain pending. No accepted proof, original endpoint, binary member, intake, native command, activation or Git ref was executed by this source-construction lane.
