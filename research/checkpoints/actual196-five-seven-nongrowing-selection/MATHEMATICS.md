# Actual nongrowing F selection

## Status

SOURCE_ONLY_UNCOMPILED. Two complete Lean endpoints and a full imported audit are retained. The author checker passes 59/0; this is structural and bounded scalar verification, not Lean compilation. The source core is actual3bacaea0543239b464fd0732aaec20a3604c5b0a; all four core files were read back completely after quota recovery. Native compilation and genuine review remain pending.

## Exact selected row

Let s=1-h-b, with h,b,c,j,q binary and
b<=c, h+b<=1, s+c<=1, j<=s, s<=q<=s+c.
Consider a canonical actual orbit row at clock k and width W>=5 with prefix

    [2,13,10+h+3b,1+3c+8s+2j+5q].

The growing incoming case cannot have second output13: growing head2 fixes source head11 and low carry1, so the next output is at most9+2=11.

The same actual nongrowing predecessor has width W and prefix

    [1,6,15+b,Phi],  Phi=10+c+3q+j-7s,

with low carries [0,0,0,1,h+b] and reflected carries
[0,0,1,h+b,2s+c-q]. The scalar division equations retain all carry bits; no projected row is asserted to occur in the actual orbit.

The already saved actual high-third bound applies to that SAME canonical predecessor. Its third-column bound gives b=0. Its extremal fourth bound Phi<=9 gives h=0. The retained parameter guards then give c=0 and q=1. Consequently the SAME actual predecessor is

    [1,6,15,6+j],  j<=1,

at clock k-1, with low carries [0,0,0,1,0] and reflected carries [0,0,1,0,1]. Both j=0 and j=1 remain in this endpoint.

## Full original B history

The second endpoint consumes the complete FiveSevenSharedFamilyIncoming parent directly. The entire 23120-byte parent type is preserved by exactly two reversible insertions.

1. In the v0/u0=1/uZ=1 arm, the SAME nZ at k-13 must grow. Its retained nongrowing alternative would instantiate h=1 in the first endpoint, contradicting h=0. All prior witnesses, joins, widths, carry lists and the original alternative remain in the expanded type.
2. In the guarded v1 nongrowing/bE=0/uH=1 arm, the SAME nH nongrowing alternative has bH=cH=0 and its own qNH=1. It gains the SAME actual zH at k-14, width NH, full map back to nH, prefix [1,6,15,6+jMH] and both complete carry lists. The growing alternative is unchanged.

The insertions are 41 and944 bytes. Their inverse recovers the complete original parent type, not a projected summary. The parent strict clocks and its suffix containing p,q,r are returned directly.

## Significance and remaining question

This selects the actual nongrowing incoming branches uniformly in width. Among the five retained F forms, [5,7,7,9], [5,7,3,4] and [5,7,3,9] cannot have this actual nongrowing continuation. The [5,7,2,9] and [5,7,2,14] boundary forms still survive this selection. No return to the earlier B or3/10/14 family has been established by this packet.

The next retained obligation is the complete actual incoming history of [1,6,15,6+j]. It must be analyzed using its full carry history and actual clocks. Any further exclusion is outside the two statements in this packet.

## Dependencies

- FiveSevenSharedFamilyIncoming: source b99661d39680d9f7d4b8eac2ee52aab2ef57ae08, final875a9cc57a88a62a0ffc94ef84864b2c9822d3db, source45031/audit25656. Source-only, native pending.
- OneSixHighThirdIncomingBound: source4752fac4016e45aad500d10cc0aeb0f637393463, finalc6e51c9d41612baf5bf9678fbf8305e192dd3400, source8698/audit980. Source-only, native pending.
- Eleven private utility declarations are literal reuse from the retained full parent source. Their accepted Foundation/PrefixObstruction interfaces are retained whole in the reproducible input.

No original logs, object payloads, native workflows, refs, or main-tree files were accessed or changed.

## Failed later universal-cut attempt

The later nine-step universal NG-F contradiction was rejected before publication by two exact omitted wrap alternatives. The full attempted source and audit, scalar checker/results, complete physical counterexamples, and precise conditional clocks/ports are retained under research/. They are excluded from the intended source/audit pair and from any accepted Lean tree. No theorem in that failed draft is credited as established. The valid selector source/audit are unchanged.

The complete physical words[5,2,9,18,9,2,5] and[2,11,9,1,10,1,9,11,2] satisfy Admissible and realize the two omitted alternatives. Closed Lean versions use decide/norm_num, without native_decide. These are local physical witnesses only, not orbit196 occurrence claims. Their Lean versions remain uncompiled.
