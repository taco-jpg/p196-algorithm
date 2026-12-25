# Third B arm: paired original23/24 seventh histories

Status: complete source only; independent review, compilation, official replay and endpoint axiom audit pending.

## Exact public scope

Let Qs=rows[b+s] and Hs(k)=highCarry(b+s,Qs,k), with original capsB and b independently 0,80,160. Assume only the original prefixes Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,8,11], and Q25.take5=[8,12,10,7,12].

The endpoint fixes Q23.take7=[16,11,8,10,12,12,10]. It retains exactly two necessary paired histories:
- Q25[5]=7, Q24.take7=[14,3,18,1,6,6,1], H23(7)=0;
- Q25[5]=8, Q24.take7=[14,3,18,1,6,6,2], H23(7)=1.

No additional width or carry premise is used. The endpoint does not exclude the whole B arm and does not assert H26(6).

## Existing source-reviewed histories

The unchanged 6b4c sixth-history theorem supplies width>=7 and Q25[5]=7 or8. The unchanged 3c082 sixth-only theorem supplies Q24.take6=[14,3,18,1,6,6], Q23.take6=[16,11,8,10,12,12], and H23(6)=1. Both sources have independent source review, not canonical acceptance.

The accepted Terminal20To22Profile fixes Q22[1]=11. Accepted bulk-head data fixes Q22[0]=18. All subsequent partial edges are projections of the same original rows; the phase22 depth5,depth6,depth7 suffix carries remain distinct.

## Same22 bound and equality gate

Write Q22.take7=[18,11,q,r,s,f,g]. Its depth5 projection to Q23.take5=[16,11,8,10,12] gives q in{6,15}, r in{4,13}, s in{8,17}. All four q/r combinations remain in the proof. The copied phase22_eight_ten_twelve_domains declaration supplies this independent product of necessary domains; no discarded earlier correlation is used.

The same depth6 projection, with target sixth12, gives f in{4,13}. At depth7, with c=H22(7), the target seventh V satisfies
V=(g+L)%10+(f+(g+c)/10)%10,
where L=(f+(s+(r+(q+1)/10)/10)/10)/10. The entire first modulo term is retained and bounded by9. Since g<=18 and c<=1, the actual quotient is0 or1. If f=4, the high contribution is4 or5; if f=13, it is3 or4. Thus V<=14.

Equality V=14 forces f=4,g=9,c=1. This follows from the same exact scalar equation after explicit bounded-quotient splitting and the retained q/r/s cases. It is not an independently chosen inlet.

If the actual target carry H23(7) were1, the full original22→23 edge would satisfy:
- clock(b+22)=1 and advance(b+22)=0;
- source index6 is9;
- H22(7)=1;
- lowCarry(b+22,Q22,7)=0;
- actual H23(7)=1.

The low carry is computed from original leftLow(b+22,cut(b+22))=1 and the actual source prefix [18,11,q,r,s,4,9], for every retained q/r/s combination. The accepted stationary_nine_tail_dual_impossible theorem at depth7 contradicts those same-row facts. Since the actual target carry is at most1, V=14 therefore implies H23(7)=0. The proof uses the full original edge and supplies no free source or target inlet.

## Same23/24 composition

Let v=Q23[6], c=H23(7), w=Q24[6], d=H24(7), and U=Q25[5]. The SAME23 recurrence and the already-known H23(6)=1 give (v+c)/10=1. The actual stationary23 output is
w=(v+1)%10+(v+c)%10.
The actual moving24 depth7 crop into the same Q25 sixth coefficient is
U=w%10+(6+(w+d)/10)%10.

The moving equation with U7/8 gives respectively w1/10 or w2/11. The exact stationary equation, v<=14, the actual quotient1, and the equality gate above then give:
- U7,w1: v10,c0;
- U7,w10: v14,c1, forbidden by the equality gate;
- U8,w2: v10,c1;
- U8,w11: v15,c0, forbidden by v<=14.

The coefficient9/carry1 wrap is retained in the original scalar equations; it is excluded only by these target domains. The public adapter reconstructs the two original seven-prefixes from the same row observations and exact actual carries.

## Provenance and verification limits

Nine complete copied declarations are identified byte-for-byte in HELPER_IDENTITY.json: eight from unchanged 3c082, and caps_edge from 11e038. Five new scalar lemmas, one private actual22/23 gate and one public actual23/24 adapter are authored here. The earlier actual22 adapter structure is credited separately without claiming identity.

The seven direct imports are pinned in MANIFEST.json. PrefixWindowCaps, ExceptionalHead, JointPhysical, StationaryNineTail and the actual accepted Light6 Terminal20To22Profile are accepted foundations. The two direct B-third research imports remain source-reviewed and uncompiled.

Only source text, SHA256, exact declaration identity, metadata and immutable Git-blob readbacks are checked here. No compiler, proof evaluator, solver, census, replay, archive, cache, ledger or ref action occurred. No P196 decision or whole-B exclusion is claimed.
