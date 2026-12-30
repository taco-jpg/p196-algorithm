# Original22 [18,11,15,6] fifth bound

Status: complete source; independent review, native compilation, official replay and endpoint audit pending.

## Statement and original-row notation

For original caps and independently b=0,80,160, assume the actual row at b+22 begins [18,11,15,6]. Its fifth coefficient is at most12. No additional width, selected carry or later-row premise is used.

Let a_s(i) be zero-based coefficient i of original row b+s, and H_s(k) its full original highCarry at depth k. The accepted WidthSix endpoint supplies width>=6. The existing Terminal20To22Profile theorem supplies a20(1)=15, a20(2)=9, H20(3)=0, a21(1)=5, H21(2)=1 and a22(1)=11. Accepted head data gives heads20/21=12/9. Its exact repaired source7784 is bound in the descriptor; this packet does not upgrade its canonical status.

## Same21 inverse

Put z=a21(2), c3=H21(3). The actual stationary depth3 equation is z%10+(z+c3)%10=15. The original carry recurrence and H21(2)=1 give (z+c3)/10=1. The valid z=9,c3=1 crossing emits9, so cannot give15. Otherwise explicit remainders yield2z+c3=35, hence z=17,c3=1.

Put w=a21(3), c4=H21(4). Actual stationary depth4 gives (w+1)%10+(w+c4)%10=6, and H21(3)=1 forces (w+c4)/10=1. The w=9,c4=1 crossing emits0. Otherwise2w+c4=25, hence w=12,c4=1. These are the same original21 carries, not selected inlets.

## Same moving20 bounds the next coefficient

Let r=a20(3). The actual moving depth4 equation is
(r+1)%10+(9+(r+H20(4))/10)%10=17.
H20(3)=0 fixes the displayed quotient to0. The r=9 crossing emits9; the remaining equation fixes r=7.

Let p=a20(4). Actual moving depth5 now gives
p%10+(7+(p+H20(5))/10)%10=12.
Splitting the already-bounded quotient into0/1 gives p=5 or14.

At moving depth6 put v=a20(5), c6=H20(6), and let l be the actual lower carry entering v. Its last target V=a21(4) is
(v+l)%10+(p+(v+c6)/10)%10.
The first digit is at most9. For p=5, the second is5 or6; for p=14, it is4 or5. Hence V<=15. The remaining tail and c6 are arbitrary within the original partial-edge bounds.

## Return to the same stationary21 edge

Actual stationary depth5 gives
a22(4)=(V+1)%10+(V+H21(5))%10,
using the already-fixed third/fourth21=17/12. H21(4)=1 gives (V+H21(5))/10=1.

The valid V=9,H21(5)=1 crossing emits0 and is retained. Otherwise10<=V<=15, and the output is2V+H21(5)-19<=12.

## Physical and verification scope

The adapter uses actual stationary21 depths3/4/5 and moving20 depths4/5/6, whose target lengths are3/4/5. Depths and actual source rows remain distinct. Offset splits only evaluate the closed original head ports at0/80/160.

Seven structural helpers are copied exactly from bfb5 with full identities; its public mathematical bound is not imported. Six scalar lemmas and one original-caps adapter are new.

The result excludes a later predecessor prefix[18,11,15,6,16] if that prefix is established. It is not a full fourth12-arm exclusion or a P196 decision. No compiler, solver, census, cache, ledger, ref or frozen-cohort mutation was performed.
