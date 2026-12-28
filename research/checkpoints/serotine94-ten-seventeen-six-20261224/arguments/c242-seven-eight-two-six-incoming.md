# The surviving C1 predecessor on the same s->r edge

## Two complete interfaces

The full9 physical_seven_eight_two_six_incoming takes s,r,LS,LR,D,haS,sr,bitD,prefixR. The target is exactly [7,8,2+4*D], with D<=1. It retains every caller input, derives target admissibility, LR>=5 and LS>=4, and returns both complete carry modes.

The full10 bzero_seven_eight_two_six_incoming consumes the whole existing BZeroFiveOlderIncomingData on s->r->q->p. It retains that entire record and adds, only under its existing conclusion-side q.high1=1 guard, the new incoming cover on the SAME supplied s->r edge with D=q.high2. There is no added caller guard, word, clock, width or edge.

## Nongrowing row

The literal existing head7 scalar forces s0=3, low1=0, high1=1. The literal existing output8 scalar then forces s1=14, low2=1, high2=0.

The only new third scalar uses
0=(X+H)/10 and 2+4*D=(X+1)%10+(X+H)%10.
The quotient gives X+H<10. Away from the possible low carry at X=9, the sum is2X+1+H; the X=9 boundary emits9 and cannot equal2 or6. Parity and the bit bounds force H=1 and X=2*D, with low3=0.
Thus the nongrowing source is [3,14,2*D], with low carries(0,1,0), reflected carries(1,0,1), and equal source/target widths.

Both D0 and D1 are retained. This packet does not infer an incoming edge into s or discard the nongrowing case.

## Growing row

The existing literal growing-head scalar gives s0=16 and low1=1. The source uses the accepted overflow-interior equations, retaining their actual reflected indices.

At the second column the equation reduces to s1+high1=1+10*low2. The unchanged reflected_bit_matches helper gives high1=low2 and s1=1+9*low2.

At the third column the same equation reduces to s2+high2=1+4*D+10*low3. Applying that identical helper at N=1+4*D<=5 gives high2=low3 and s2=1+4*D+9*low3.
The growing source is therefore [16,1+9*low2,1+4*D+9*low3], with width LR=LS+1. Both low2/low3 bits and the free reflected third bit remain explicit.

The four existing private blocks are retained byte-for-byte from their pinned sources. They are provenance for this new proof, not additional imports or new native acceptance claims.

## Complete older packet retained

The root incoming profile says r=[7,3+5*C,12-10*C+4*D]. In its C=1 guard this is exactly[7,8,2+4*D]. The consumer obtains haS and sr from the same whole B0 parent and D<=1 from the same incoming record. It calls the new full9 once and returns the original data as its first field.

The root's separate fourth constraint is not imported or altered. All C0 sibling information remains in the retained parent. No new unconditional exclusion is asserted.

## Bounded reuse and next interface gap

A bounded scan of69 retained complete source modules found no matching public [7,8,2/6] incoming theorem. The existing GrowingSevenEightEightIncoming public endpoint requires third8 and does not supply this target. Its general private reflected_bit_matches proof is reused literally instead.

There is a useful already-proved private source obligation in aa191aef FourteenSixteenSeventeenFourOlderGrowth:
physical_two_older_no_three_fourteen takes c,d,e, their widths, haD,haE, dc,ed,4<=LC,c0=3,c1=14 and returns False. It concerns any third coefficient. It cannot be called from this module because it is private. A statement-preserving public wrapper and an explicit import-context selection would permit later reuse.

In the canonical attachment, sPrev is at K-16 and the retained K>=19 permits genuine predecessors at K-17 and K-18. Those additional canonical choices and the private-to-public interface are not part of this packet. Therefore the present result keeps both nongrowing and growing modes.

## Scope and status

The generic source alone has the three unchanged original foundation/prefix/physical imports in a 4-node/4-edge closure. The complete paired consumer has8 nodes/10 project edges plusStd. All six inherited root records remain literal; no dependency or audit is replaced.

Both full9/full10 sources are source-only and require genuine independent review and native verification. The root first-profile and its B0 donor retain their own pending review/native boundaries. No original endpoint, native run, ref, controller, archive or occurrence claim is involved.
