# Original24 third18: fourth-coordinate upper bound

Status: COMPLETE_SOURCE_INDEPENDENT_REVIEW_PENDING_UNCOMPILED_UNREPLAYED.

The theorem assumes only original `capsB width rows=true`, independent offset `b=0 or80 or160`, and actual24 third18. It proves actual24 fourth<=13. The original width-six theorem supplies every depth3/4 projection; no extra width or suffix-carry premise is imposed.

## Exact original-row interfaces

The current `Terminal24SecondThree` source cc2d5cac74162ab026032000ed4dcffebcf4cd8c gives actual23 second11, actualH23(2)=0 and actual24 second3. The repaired `Terminal20To22Profile` source7784d42b11e7cf1a89b3a24655dcfbd6bd8538a7 gives actual22 second11. Both research dependencies remain explicitly canonical-pending.

Set Q_s to the actual row at b+s, a(s,i)=Q_s.getD(i,0), and c(s,k)=highCarry(b+s,Q_s,k). These symbols refer to the same full rows at every depth.

## Phase23 third inverse

The actual23 depth3 edge has source[16,11,z], target[14,3,18] and actual inlet c=c(23,3). Its third equation is
`(z+1)%10+(z+c)%10=18`.
The actual high-carry recurrence at depth2, together with c(23,2)=0, gives `(z+c)/10=0`. With z<=18 and c<=1, z+c<10. The z9/c0 wrap produces9 rather than18. Otherwise both remainders are unwrapped and 2z+1+c=18, forcing z8/c1.

Thus the same actual23 third is8 and actualH23(3)=1.

## Phase22 bounds the actual23 fourth

Write q=a(22,2), r=a(22,3), c=c(22,4), and W=a(23,3). The actual22 depth4 edge has source[18,11,q,r] and target[16,11,8,W]. Its third and fourth equations are
`(q+1)%10+(11+(q+(r+c)/10)/10)%10=8`
and
`(r+(q+1)/10)%10+(q+(r+c)/10)%10=W`.

Every source digit is<=18 and the actual inlet is<=1. Splitting only the two bounded quotient bits forces q6 or15. The fourth high summand is then<=7, while the low summand is<10, so W<=16. This argument does not choose the actual22 depth4 inlet.

## Phase23 bounds the actual24 fourth

Let w=a(23,3), c=c(23,4), V=a(24,3). The actual23 depth4 source is[16,11,8,w] and target[14,3,18,V]. Its fourth equation reduces to
`w%10+(w+c)%10=V`.
The actual high-carry recurrence at depth3 and the previously derived actualH23(3)=1 give `(w+c)/10=1`.

We already have w<=16 and c<=1. The w9/c1 wrap gives V9. Otherwise 10<=w<=16, so V=2w+c-20<=13. The theorem follows in both cases.

## Scope and provenance

Six copied helper declarations are recorded byte-for-byte in HELPER_IDENTITY.json. Three new private scalar lemmas and the complete original-row public adapter are retained in the Lean source. There is no finite census, solver, native invocation, replay, assumed fixed inlet, new axiom or full-P196 decision. The packet is excluded research material; it changes no frozen8/light6 selection, compiler gate, registry in an active tree, cache, ledger or ref.
