# Two exact incoming steps from the Task51 return port

## Verification status

The complete Lean source and imported expanded-type audit are provided. They are uncompiled and have no independent whole-module approval yet. The two statements are conditional claims about the actual orbit of 196, not assertions that these local rows occur. P196 remains unresolved. No previously accepted proof or scalar census was rerun.

## First preceding row

Assume an actual canonical width-W row at clock k has column prefix [2,6,15,10], with W at least five. Its actual canonical predecessor is selected through the existing representation and canonical uniqueness APIs, retaining the complete next-column join.

A growing predecessor would have first input 11, first low carry 1, second input 4+9a and second low carry a, with a a binary reflected carry. The delayed contribution to output column two is (4+9a+b) mod 10, at most five. The other residue is at most nine, so output 15 is impossible. The same actual predecessor therefore has width W and is nongrowing.

The four paired-cell equations force [1,3,7,15], low carries [0,0,0,0,1] and reflected carries [0,0,0,1,0]. The reflected vector is ordered from carry W down to carry (W-4). This is the actual row at k-1, not a newly chosen local witness.

## Its preceding row

The actual [1,3,7,15] row cannot have a nongrowing predecessor, by the accepted outer-column lower bound. Its SAME growing predecessor has width L with L+1=W. The head fixes input 10 and first low carry 1. The next two equations give inputs 2+9a and 5+9b. The fourth output 15 then forces b=0, the next reflected carry c=1, input three equal to 9, and the next reflected carry t=1.

The resulting prefix is [10,2+9a,5,9], low carries [0,1,a,0,0], reflected carries [1,a,0,1,1]. Both a=0 and a=1 remain. No argument in this packet removes either branch.

## Width overlap

The full Admissible symmetry and center constraints exclude L=4,5,6 by the contradictory pairs 10=9, 2+9a=9 and 5=9. At L=7 the center input 9 violates evenness. At L=8 carry four would be both the low value 0 and the reflected value 1. Thus L is at least nine and W is at least ten. The proof retains the actual carry array throughout these coincidences.

## Complete actual history

The first public endpoint exposes the growing predecessor of actual [1,3,7,15]. The second composes it with the forced nongrowing predecessor of actual [2,6,15,10], preserving both canonical witnesses at literal clocks k-1 and (k-1)-1, both admissibility statements, both nextWidth equations, both full column joins and all four carry vectors. Strict clock descent is explicit. The only Lean imports are the already accepted Foundation and PrefixObstruction modules; Task51 supplies the upstream context but is not an import.
