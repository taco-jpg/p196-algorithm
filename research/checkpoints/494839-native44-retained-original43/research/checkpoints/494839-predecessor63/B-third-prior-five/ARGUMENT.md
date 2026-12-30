# Third B history: original20/21/22 predecessor restriction

Status: complete source only; independent review, compilation, official replay and endpoint audit pending.

## Exact scope and three surviving profiles

For original caps and each independent offset b=0,80,160, write Qs=rows[b+s] and Hs(k)=highCarry(b+s,Qs,k). The public endpoint retains the existing three original observations:
Q31.take5=[8,10,10,9,13],
Q27.take5=[14,13,6,8,11],
Q25.take5=[8,12,10,7,12].

It returns one of these paired histories:
- Q22.take5=[18,11,6,13,8], Q21.take5=[9,5,13,6,4], H21(5)=0.
- Q22.take5=[18,11,6,13,17], Q21.take5=[9,5,13,6,8], H21(5)=1.
- Q22.take5=[18,11,15,4,8], Q21.take5=[9,5,17,11,13], H21(5)=1.

This removes two original22 third/fourth combinations and one fifth alternative. It is a necessary-history theorem, not an existence or whole-B exclusion claim. It adds no width premise and uses only the accepted width>=6 bound in its new actual-row argument.

## Starting data and exact provenance

The source-reviewed BThirdSixOnly endpoint3c082 gives the SAME actual23.take6=[16,11,8,10,12,12]. The public wrapper projects its five-prefix and applies the new private actual-row lemma.

The accepted Terminal20To22Profile7784 gives actual20 second15/third9/H20(3)=0, actual21 second5/H21(2)=1 and actual22 second11. Accepted bulk-head data supplies heads20/21/22=12/9/18 at all three offsets. These are the original rows, not independently chosen solutions.

Nine complete helper declarations are copied with exact identities: eight from3c082, plus caps_edge from11e038 through its exact reviewedba0079 copy. The accepted MovingNineTail bb385 public regular theorem is imported directly. The source-reviewed3c082 dependency and this new module remain uncompiled/unreplayed.

## Initial original22 product domains

Write the SAME source22 five-prefix as [18,11,q,r,s]. The exact stationary22 depth5 edge into actual23[16,11,8,10,12] gives q=6 or15, r=4 or13, s=8 or17. The copied phase22_eight_ten_twelve_domains lemma leaves all four q/r combinations and all fifth choices available initially.

There is no pairing assumption between q and r. The later exclusions use the original20 and21 rows linked to these exact observations.

## Original21 inverses

Write Q21.take5=[9,5,z,u,v]. Actual H21(2)=1 and the original21 depth3 edge give
z%10+(z+H21(3))%10=q,
(z+H21(3))/10=1.
Thus (q,z,H21(3))=(6,13,0) or(15,17,1).

The original21 depth4 edge and actual recurrence give
(u+1)%10+(u+H21(4))%10=r,
(u+H21(4))/10=H21(3).
The four correlated possibilities are:
(q,r,z,u,H21(3),H21(4)) =
(6,4,13,1,0,1),
(6,13,13,6,0,0),
(15,4,17,11,1,1),
(15,13,17,16,1,0).

After the first pair is excluded, the original21 depth5 edge gives:
- u6/H21(4)0: s8 implies v4/H21(5)0; s17 implies v8/H21(5)1.
- u11/H21(4)1: s8 implies v13/H21(5)1; s17 implies v18/H21(5)0.
- u16/H21(4)0: s8 implies v3/H21(5)1; s17 implies v8/H21(5)0.

The two high-carry depths are never identified. Each inverse splits its actual bounded quotient or bit and retains the coefficient9 crossing before applying the target value.

## Original20 excludes the (q,r)=(6,4) pair

Write Q20.take6=[12,15,9,p,x,y]. The SAME moving20 depth4 edge into Q21.take3 and H20(3)=0 give
(p+1)%10+(9+(p+H20(4))/10)%10=z,
(p+H20(4))/10=0.
Therefore z13 forces p3, while z17 forces p7.

In the (q,r)=(6,4) branch, z13 and u1 are required. The SAME moving20 depth5 fourth-output equation becomes
x%10+(3+(x+H20(5))/10)%10=u.
The actual quotient is0 or1, so the second addend is3 or4 and u>=3. This contradicts u1. No tail theorem is needed for this cut.

## Original20 excludes the (q,r)=(15,13) pair

This branch requires z17,u16, so p7. The SAME moving20 depth5 equation gives
x%10+(7+(x+H20(5))/10)%10=16.
It leaves (x9,H20(5)0) or x18.

The SAME21 fifth inverse gives v3/H21(5)1 or v8/H21(5)0. The SAME moving20 depth6 equation, rewritten only by its actual high-carry recurrence, is
(y+x/10)%10+(x+H20(5))%10=v,
H20(5)=(y+H20(6))/10.

For x9/H20(5)0, the second addend is9, contradicting v3/8. For x18 it is8 or9. Equality with v3/8 forces v8, H20(5)0, y9 and H20(6)0. The SAME21 fifth inverse consequently supplies actual H21(5)=0.

The full original20 edge therefore has:
Q20.take6=[12,15,9,7,18,9],
Q20[5]=9,
L20(6)=1,
H20(6)=0,
actual H21(5)=0.
The low carry is computed from the exact original leftLow(b+20,cut(b+20))=1; it is not an inlet premise. At each offset, clock(b+20)=1 and advance(b+20)=1. The accepted moving_nine_tail_impossible API applies at d6 to the full edgeB width (b+20) Q20 Q21 and yields False. WidthSix supplies d<=width. This is a width-independent obstruction.

## Final fifth restriction in the (q,r)=(15,4) pair

This remaining high-third pair has z17,u11,p7. The original20 depth5 equation gives x4 or13. Its SAME depth6 fifth-output equation has a low addend at most9 and high addend at most5:
v=(y+x/10)%10+(x+H20(5))%10<=14.
The original21 inverse's s17/v18 alternative is excluded. Only s8,v13,H21(5)=1 survives.

The other pair (q,r)=(6,13) retains both fifth8/17 alternatives, with their exact original21 fifth/carry pairs. The final source reconstructs the actual take5 lists and keeps the histories correlated.

## Verification boundary

All source reads, complete helper comparisons, lexical checks and metadata hashes are source-only operations. No compiler, proof evaluator, solver, census, official replay, endpoint axiom audit, archive intake, cache installation, ledger write or ref mutation was performed. Accepted foundations are reused; no accepted proof is independently reproved. The pending3c082 closure must compile and replay before this module can receive native acceptance.
