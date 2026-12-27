# Full four-column incoming extension for [2,1,2,6]

Status: SOURCE_ONLY_NOT_RUN. This is a necessary SAME-row restriction, not an original196 occurrence or global exclusion.

Take one admissible p at width L>=4, whose four emitted column sums are2,1,2,6. Write low_i=carry p i and high_i=carry p(L-i). Public Foundation transition equations supply all low/high quotients from this SAME row.

If total carry is1, the outer equation and actual overflow quotient force p0=11,low1=1. The second equation forces p1=9,low2=1,high1=high2=0. The third equation would be2+10*((p2+1)/10)=p2+10, impossible for0<=p2<=18. Thus the edge is nongrowing.

The four nongrowing equations successively force:
| Column | Source entry | Low carry after column | Reflected carry after column |
|---|---:|---:|---:|
|0|1|low1=0|high1=0|
|1|0|low2=0|high2=1|
|2|11|low3=1|high3=0|
|3|2|low4=0|high4=1|

At the third column, the high2 quotient is essential: without high2=1, an unrelated low-carry scalar branch could remain. At the outer growing column, actual overflow is also essential: the outer equation alone admits p0=1 and low1=0. The selected growing_head explicitly retains1=(p0+high1)/10 and high1<=1.

The public full8 theorem retains the complete caller before its ports. Width4 is supplied before every column3 or reflected-column transition. No carry or row is replaced by a separately chosen existential witness. The existing private incoming_two_one wrapper was not imported as a theorem under its different head16[16,9,9] hypotheses.

All seven scalar subclaims have corresponding private Lean proofs by omega. A small complete check of their stated bounded arithmetic domains corroborates the rows above; it is not a prefix query, orbit computation or replacement for Lean compilation. No fixed table query or native execution was performed.
