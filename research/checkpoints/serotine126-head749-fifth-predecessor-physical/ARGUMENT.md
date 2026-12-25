# Same-history head749 fourth/fifth physical filter

Status: SOURCE_ONLY_INDEPENDENT_REVIEW_NATIVE_PENDING. The physical source and audit are paired at 6281a7807bc8183fe0b9395b090962c328417cc9. Both arithmetic interfaces bind root's exact673bcc1382bd4cac4e66d4f41023bf9f8de07cb4 source, independently reviewed at1a61a21b44208332a520e70a742a5858da2f5ae9. No tuple enumeration is performed here.

## Public contract

The endpoint takes the same six arguments as Head749: an admissible initial pair word s of width L, and the head (7,4,9) of its actual third iterate. It concludes two implications on that SAME third row Q:
1. If Q[3] is 2,4,6,or8, then Q[4]<Q[3] or Q[4]=9.
2. If Q[3]=9, then Q[4]>=6.

There is no supplied initial width, fourth or fifth coefficient, first-hit condition, terminal condition, or original196 membership. The public type is459 UTF-8 bytes and is repeated literally in the imported audit. The public proof has no omega tactic.

## Existing predecessor data

Set V=iterPairs s L 1, R=iterPairs s L 2, Q=iterPairs s L 3. Head74 support and FourthIncoming recover the actual nongrowing R→Q edge with R head(3,12). Head312 supplies V head(12,18), carry(V)=1, width(V)=L and width(R)=L+1. Head749 supplies R[2]=9, carry R(width(R)-3)=0, and either V[2]=0 or V[2]=9 with carry V(width(V)-3)=1. No old endpoint is reproved.

## Width is derived

The existing R width lower bound is5. If width(R)=5, its third coefficient9 is central and contradicts Admissible's even-center condition. The low carries computed from R head(3,12,9) are0,1,1 at positions1,2,3. If width(R)=6, the returned zero cut at width-minus3 is that same carry at3, contradiction. Thus width(R)>=7, and width(V)=L>=6. Indices2,3,4 therefore lie inside their stated rows. The width contradiction is a private helper, with no new public premise.

## Exact growing equations and shared cut

The first scalar call uses x=V[3], y=V[4], b=carry V(width(V)-4), t=V[2], z=R[3], w=R[4].

The actual high transition gives carry V(width(V)-3)=(x+b)/10. Hence Head749 gives exactly t=0 or (t=9 and (x+b)/10=1), using the same b. The low carries are carry V3=(t+1)/10 and carry V4=(x+(t+1)/10)/10. Delayed emission at indices3 and4 then gives the two equations of growing_adjacent_column_bounds. Its coefficient bound x<=18 and b<=1 come from actual admissibility and carry_bounded.

The actual R high transition gives (z+carry R(width(R)-4))/10=0, so z<=9. This supplies the final scalar premise. The conclusion z<=w+1 and w<=z+10 is retained for the second call.

## Exact nongrowing equations and shared cut

The second scalar call uses r=R[3], w=R[4], e=carry R(width(R)-5), p=Q[3], q=Q[4]. The actual high transition gives carry R(width(R)-4)=(w+e)/10. Substituting this into the preceding zero high quotient gives (r+(w+e)/10)/10=0.

The low inlet at R3 is1, and carry R4=(r+1)/10. The nongrowing emissions yield:
p=(r+1)%10+(r+(w+e)/10)%10,
q=(w+(r+1)/10)%10+(w+e)%10.

All three uses of e refer to the identical actual cut. The bounds r<=9,w<=18,e<=1 are physical consequences. The second scalar result is the public conclusion with Q's exact coefficient aliases.

## API and normalization

Every width-minus expression is normalized by the official Lean4.19 Nat.sub_sub theorem with its explicit symbolic width and literal indices. No arithmetic tactic is asked to identify distinct opaque carry atoms. The source uses the unchanged accepted Foundation folded_carry_transition, folded_delay_update, folded_emission_overflow, folded_emission_no_overflow, iterPairs_admissible, and carry_bounded APIs.

The two new scalar endpoints remain root-owned. Their first exact contract is six Nat parameters and six premises; the second is five Nat parameters and eight premises. Physical applications supply12 and13 explicit arguments respectively. The old Head74, FourthIncoming, Head312, and Head749 providers retain their genuine source/review statuses; no acceptance is inferred from their source presence.

## Scope

This endpoint is a local necessary condition on an actual shared predecessor history. Intersecting it with the existing111 necessary cover is a separate root-owned composition. No saved-table membership, claimed34-count, enumeration result, or branch realization is a premise here. Native proof and runtime success remain untested.
