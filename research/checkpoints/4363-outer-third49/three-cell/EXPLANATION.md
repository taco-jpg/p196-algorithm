# Three-cell phase49 obstruction
Status: preliminary argument; revised Lean source 和 official replay pending.

For an original cap of width>=3, fix b in{0,80,160} 和 assume the actual
phase49+b prefix is[10,6,2]. All carries below are actual binary suffix exits;
unknown rows at different offsets are not identified.

The first two edges give[0,13,4+c], then[6,4,8+c]. If c=1, accepted
OuterThird51.caps_outer_third_ne_nine contradicts the third coefficient9.

For c=0, the next two prefixes are[13,8,16+A] 和[12,15+A], where A is
the actual inlet at51+b. With the actual binary inlet B at53+b 和 D=2A+B,
the next two prefixes are[5,11+D] 和[7,7+D]. Here0<=D<=3.

Let C be the actual high inlet at55+b. The known next head14 forces
(7+D+C)/10=0. Therefore the phase56+b second coefficient is
\[
E=14+2D+C,\qquad 14\le E\le18.
\]
At moving56+b, head14 sends low carry1 into E; E sends high carry1 back.
The next head is
\[
(E+1)\bmod10+(14+1)\bmod10=E-4\ge10,
\]
contradicting the known phase57+b head8.

The revised finite checker checks the full eight-edge relation directly,
with prefix lengths3,3,3,3,2,2,2,2,1. It retains every partialEdgeB condition,
known head, high exit 和 consumed exterior cell. The actual consumer uses
edge_partial_prefix on each original source row 和 its exact omitted suffix,
including width3. Each offset receives its own closed check.

No cap witness or P196 verdict follows. Global third2 exclusion additionally
uses the existing Forward49 table to force the full prefix[10,6,2].
That downstream composition belongs to494839.
