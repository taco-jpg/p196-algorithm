# Oldest sb branch: four physical incoming edges

Status: analytic source investigation; Lean formalization is authorized but not yet complete.

The actual260 source1ae8fe8f27a509ce19ee44650ca6d1bda3c43083 retains the SAME
canonical s at t−25, proves sa=0, and supplies four canonical predecessors
through t−29. Under sb=1, set c=sc and d=sd. Its first five coefficients
are [10,4,15,6+9c,4+9d], with c,d actual carry bits. The proposed next
conclusion is sb=1 ⇒ sc=sd=0; no original18 premise is added.

## Saved data

The sole inspected graph is fcbbd2d5a8183bcdd2a1ff07a1dc82cfa5e701f9,
2,655,685 bytes, SHA256 ca523eecf0ede94689a821444fe2f7a8dc16d417c210d01921408d3207f224dd.
Only its recorded root entries, depth4 counts and edges were read.
Neither stored inversion algorithm was executed. The four surviving
sa0/sb1 masks are2,18,34,50, all with sc=sd=0. Nonempty local frontiers
do not establish admissible completions or actual196 occurrence.

## Physical derivation

For a row q of width L, write low_j=carry q j and high_j=carry q(L−j).
Admissibility gives coefficients≤18, actual carry bits≤1, and
high_j=(q_j+high_(j+1))/10. Nongrowing output is the sum of the two
ordinary remainders at the same coefficient. Growing output at j≥1 is
(q_j+low_j)%10+(q_(j−1)+high_j)%10.

Name the supplied physical edges w→v→u→q→s. A growing q→s with output10,4
would force q0=9,q1=14,low2=1. Its third output is then at most9+5=14,
contradicting15. The first edge is therefore nongrowing. The public
growing_five_two_impossible forces u→q nongrowing. Since u begins2,11,
the public two_incoming_two_eleven_clock forces v→u nongrowing and
w→v growing, on these same supplied rows.

The first five cell equations give:

| Row | Coefficients0..4 | Lower cuts0..5 | Reflected cuts0..5 |
| --- | --- | --- | --- |
| q | [5,2,7,13+4c,1+10c+5d] | [0,0,0,0,1,c] | [0,0,0,1,c,1−d] |
| u | [2,11,3,6+2c,10+5c+3d] | [0,0,1,0,0,1] | [0,1,0,0,1,1−d] |
| v | [1,5,11,12+c,v4] | [0,0,0,1,1,1] | [0,0,1,1,1,h5] |

In particular 2*v4+h5=29+5c+3d. The correlated last cell is:

| c | d | v3 | v4 | h5 |
| --- | --- | --- | --- | --- |
| 0 | 0 | 12 | 14 | 1 |
| 0 | 1 | 12 | 16 | 0 |
| 1 | 0 | 13 | 17 | 0 |
| 1 | 1 | 13 | 18 | 1 |

For the final growing w→v, the output1,5,11 gives
w0=10, w1=4+9a, w2=7+9b, where a,b are actual correlated cuts.
With z=carry w(W−3), the actual equation v3=12+c gives
w3=5+c+9z. Therefore the delayed contribution at output4 is
(w3+carry w(W−4))%10=5+c−z+carry w(W−4)≤6+c.
Adding the ordinary remainder≤9 yields v4≤15+c.
For c=1 this contradicts v4≥17; for c=0,d=1 it contradicts v4=16.
Thus c=d=0. Later se,sf remain unselected.

## Reuse and limits

The public five/two supplier is source25137efc804f29b5b1fdb1571764fd975dac8db3.
The public two-incoming clock is source5207a3b59edc247497c92b80195729de356335ed.
The private growing10/4/15 arithmetic exists in source5a1a6c085e30c0696057cfddf27d599ae3760c67.
Its public theorem has an additional fourth9w hypothesis and cannot be
silently applied to6+9c. No exact public output[1,5,11,12+c] fifth≤15+c
theorem was found among the held60 sources and owner82 nine-plan.
A new proof should reuse the public suppliers and derive only these cells.

Target width≥6 suffices, including the last growing predecessor's five
physical positions. Actual260 already provides S≥22. Current Gaps owns
the distinct mask48 branch. No native/provider/ref action, new census,
global branch selection, or occurrence claim accompanies this note.
