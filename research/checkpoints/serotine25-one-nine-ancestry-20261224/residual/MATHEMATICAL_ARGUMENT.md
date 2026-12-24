# Arbitrary-third residual after three nongrowth rows

Status: SOURCE ONLY. Root10 supplied the stronger argument; researcher25 formalized the exact finite, physical, 和 canonical statements in OneNineResidual.lean.txt, SHA b1a07cb7ebd7d0b0be7a6b1206356330f96b70f3307569f00f549885923c86a4. Strict compilation, official replay, 和 imported endpoint audits remain required.

## Exact hypotheses 和 conclusion

Let U→T→R→Q be three actual nextColumns updates at the same width L>=3, with all three original terminal carries zero. Assume Q(0)=10 和 Q(1) in {8,17}. There is no prescribed third label Q(2).

The additional explicit hypothesis is

`U(0)=1 → U(1)<=U(2)+2`.

This is the inequality provided by root10's separate generic canonical-successor theorem whenever U is the row of a positive actual numeric successor. This file keeps that bound explicit 和 imports only the already accepted NongrowthPrefix module; it does not assume an unverified numeric predecessor exists.

The proposed conclusion is

`U(0)=1, Q(1)=8, Q(2)=18, U(1)=6, U(2)=4`.

## Original carry derivation

The common first column fixes R(0)=5, T(0)=2, U(0)=1, with the original next interfaces0,1,0. These are reused from the prior accepted inverse-cell argument.

For Q(1)=8, the next coefficients become R(1)=4,T(1)=12,U(1)=6, with cut-two states0,2,0. For Q(1)=17 they become8,14,7, with cut-two states1,2,0. The last two of those states are identical in both cases.

Write u=U(2), t=T(2), 和 let cU,cT be the SAME inward high-carry bits in the respective Local witnesses. Their high-carry guards give u+cU<10 和 t+cT<10. The U emission gives t=2u+cU. Hence u<=4, regardless of Q(2).

The explicit predecessor inequality therefore excludes U(1)=7. It leaves U(1)=6 和 u=4, so Q(1)=8 and the R cut-two state is0. Consequently t is8 or9.

Let r=R(2), with its original inward high bit cR. The R guard gives r+cR<10, hence r<=9. The T emission is

`r=(t+1)%10+(t+cT)%10`.

If t=8 this is at least17, impossible. Thus t=9. Its own guard forces cT=0, so r=9. The R guard then forces cR=0, and its emission is Q(2)=9+9=18.

Every symbol 和 high bit in this derivation comes from an existing Local witness. The proof does not enumerate a new graph, choose independent interfaces, or reconstruct an actual word from local possibility.

## Lean organization 和 retained ancestry

Private third_small formalizes u<=4 directly from the two original high-carry guards. Private third_residual formalizes the equality case, retaining r=t=9 和 u=4. Public triple_prefix_residual combines those with the reused first-two-column interfaces.

The physical theorem constructs the same nine actual_column_local witnesses as the accepted NongrowthPrefix consumer, sharing cuts0 through3 on U,T,R. The canonical theorem applies the physical result to the supplied complete canonical row, retaining the predecessor inequality as an explicit implication.

The earlier six-case source d971d726 remains unchanged at21268a10639a9246ef5f771329195886920f1a76, along with its complete cases, argument, 和 accepted-dependency intake. Researcher18's independent source review2070 is saved beside that original source. The new argument removes its restriction Q(2) in {7,8,16}; those cases become incompatible with the explicit predecessor inequality because the remaining target is18. The original source attempt is preserved, not relabeled as natively accepted.

The exact imported NongrowthPrefix sourcea7be9212 和 objectb594b66a passed original run51657819813 with strict compile, SAME-object official replay, 和 five imported audits. The accepted packet4d8b5cec 和 independently matched report/raw-log intake remain the dependency source of record. No accepted proof is recompiled during source preparation.

## P196 connection 和 limits

The arbitrary-third residual would force the original pre-growth prefix to10,8,18 in the relevant coherent ancestry. Its first two post-growth interior coefficients are then9,17 under the existing original overflow emission. Root10 owns the remaining full1000 relation for that residual and the final actual-history composition.

This source by itself gives a conditional prefix theorem. It does not establish that every possible first-palindrome history has the assumed carry pattern, 和 it does not settle P196.
