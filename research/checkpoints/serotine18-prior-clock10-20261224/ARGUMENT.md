# Complementary prior clock10: all second-column branches

## Status and mathematical scope

The complete six-endpoint Lean draft is PriorClockTen.lean.txt, SHA256 b6fe01626edef0f0d7b74e68dfc691dc2d604ff67cd6880540cbe18a2b393fbb, 13559 bytes. It imports only the previously accepted original PrefixObstruction16c980 and Foundationca5f. No native compilation, replay, or imported audit has been performed for this new source. No P196 verdict follows.

Let P,T,R,Q be four successive canonical ordinary integers. The two supplied transitions are T growing into R and R preserving width into Q. Assume only Q0=10 and Q1 in{8,17}; Q2 and the remaining full word are unrestricted. The source proves that P->T has carry0 and derives the exact widths M=L and W=V=L+1, with L>=3. The resulting necessary second-column chains are:

| P1 | T1 | R1 | Q1 |
|---:|---:|---:|---:|
| 4 | 9 | 4 | 8 |
| 1 | 3 | 8 | 17 |
| 6 | 12 | 8 | 17 |

The corresponding outer coefficients are P0=7,T0=14,R0=5,Q0=10. These are necessary implications for one same actual history, not claims that every listed finite prefix extends to a complete history.

## Original R->Q scan

The accepted even_no_overflow_inverse at the physical outer position gives R0=5 and both inner boundary carries0 from Q0=10 and the actual zero terminal carry. For Q1=8, its second invocation gives R1=4. For Q1=17, the original backward quotient and folded emission with the same zero exterior carries give R1=8. The fixed private Fin19 times Fin2 certificate only checks this scalar specialization; it does not enumerate whole words or create independent carry states.

The short input width1 is excluded using symmetry of the complete actual Q at width2: its first two coefficients would have to agree. Thus the source width is at least2 before a source column1 is used.

## Original T->R growing scan

The accepted original overflowing outer-column equation, R0=5, and the actual terminal high quotient force T0=14 and low carry at1 equal1. The delayed high digit for coefficient R1 is (14+b) mod10, where b is the SAME carry T(L-1). The physical high transition at source column1 is b=(T1+c)/10 with c=carry T(L-2). Both b and c have the original carry bound1.

The scalar equation for R1 is therefore (T1+1) mod10+(14+b) mod10. For R1=4 it forces T1=9. For R1=8 it forces T1=3 or12. The second private certificate checks only the76 fixed combinations in Fin19 times Fin2 times Fin2 using ordinary kernel decide. Its variables are instantiated by the original actual carry functions, with no existentially chosen independent states.

If the source width were2, its actual symmetry would give T0=T1, contradicting14 against9,3,12. This supplies the stated lower bound3 without an external width hypothesis.

## The genuine previous source

A growing step always has outer output at most10, as directly encoded by the accepted next_column_overflow_outer, first carry equation, and original division/remainder identity. Thus a genuine output with outer14 cannot arise through growth. The proof leaves the predecessor width independent until this zero carry is derived.

The accepted even_no_overflow_inverse applied to the SAME previous scan then gives P0=7 and both inner carries0. The original odd emissions9 and3 force P1=4 and1 respectively; the accepted even inverse at emission12 gives P1=6. The neutral value9 is handled by its literal scalar equation; no nonnine uniqueness hypothesis is incorrectly applied.

## Canonical and actual orbit binding

Every canonical adapter constructs or compares the actual output using only the accepted representation_next and canonical_columns_agree. Equality is used only at physical positions, and carry_congr_upto transports the actual terminal carry. No off-width tails of arbitrary canonical representations are identified.

The final ordinary theorem takes explicit canonical P,T,R,Q at n,step n,step^2 n,step^3 n. The actual196 endpoint takes the corresponding literal orbit times t,t+1,t+2,t+3. Both derive the010 history, the exact width identities, and every branch of the prefix classification. Neither assumes a palindrome, a first hit, an actual future1000 segment, or a value for Q2.

## Ownership and verification

This new six-endpoint module is outside all frozen gates: the original two-zero11, original474 adapter3, core4/23, new one-nine joint4/16, and original global4. Researcher10 owns the complementary immediate-R-growth branch and global composition. Researcher93 owns its specific10810 ancestry and111000 control. Exact overlap inquiry2863 was sent before new source preparation. Root10 and researcher25 were requested to review the new complete source. Its intended-type audit independently spells out the expected head and predecessor relations for all six endpoints. Genuine strict compilation, same-object official replay, and imported axiom/type audits remain required.
