# outer third9 fails at phases51,131,211

Status: explanation of the already Lean-verified theorem, not a new result.

Canonical publication: dd106cd8c8873e38494b5f844541bc37a31ba803.
Endpoint: W20ScalarT240.OuterThird51.caps_outer_third_ne_nine.
Source:721f187bbdb3cd23337a328bdb2890904f0b407d.
Gate:51566307244/job159373692972, one fresh actual-consumer replay,
one unchanged finite replay key, two standard-axiom endpoint audits.

Assume the original capsB predicate at width at least3. Fix an actual
offset b in{0,80,160}; all words 和 carries below belong to that particular
offset. The known heads at51+b through56+b are6,13,12,5,7,14.
No equality between the three laps of unknown rows is used.

If the observed source starts[6,y,9], let c be its actual high carry from
the omitted suffix. It is binary. The next known head13 forces y+c<=9.
The phase52 prefix is then
[13, 2*y+c, 18-9*c].

Write a=2*y+c 和 z=18-9*c. If d is the actual binary inward high carry at
phase52, the next known head12 imposes
((a+1)%10)+3+floor((a+floor((z+d)/10))/10)=12.
Together with the preceding bound, this leaves(c,y)=(0,4) or(1,8).
Their phase53 prefixes are respectively[12,17] 和[12,7+d].
The required phase54 head5 excludes the second branch, whose head would4.

For the remaining[12,17], let e be the actual binary high inlet into its
second displayed coefficient. The next two observed prefixes are
[5,15+e] 和[7,11+e].
At phase55 the second coefficient is at least10. Its actual high
normalization therefore sends carry1 into head7, regardless of the deeper
tail. The low inlet 和 clock are both0, so the next head is7+(7+1)=15.
This contradicts the established phase56 head14.

The finite theorem checks the exact original partialEdgeB relation;
the actual consumer obtains every partial edge from edge_partial_prefix
using the same full source row 和 its actual omitted suffix. Width3 is
included: an empty omitted suffix contributes the prescribed scalar inlet.
This argument concerns outer column2, not the suffix-indexed thirdDigit.
