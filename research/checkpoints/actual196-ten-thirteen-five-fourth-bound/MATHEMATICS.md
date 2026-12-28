# Actual [10,13,5] fourth column is at most8

SOURCE_ONLY_UNCOMPILED. The complete new Lean statement is
`TenThirteenFiveFourthBound.actual196_ten_thirteen_five_fourth_le_eight`.
It assumes a supplied Canonical row of orbit196, width W>=5, 和 exterior columns [10,13,5]. It concludes columnSum d W 3<=8, without an exact fourth-column hypothesis. The imported expanded audit supplies all eight callers 和 the full212-byte raw type.

## Same-history contradiction

Suppose the target fourth U>=9. Each incoming theorem explicitly excludes its growing branch, selects the nongrowing alternative of the SAME actual canonical predecessor, 和 retains its complete nextWidth equality 和 pointwise nextColumns join. Consequently every selected row has the same width W.

| Actual clock | First three columns | Fourth lower bound | Low carry ports | Reflected carry ports |
|---|---|---:|---|---|
| k-1 | [5,6,12] | 14 | [0,0,0,1,a] | [0,0,1,1,b] |
| (k-1)-1 | [2,13,5] | 17 | [0,0,1,0,a] | [0,1,0,1,b] |
| ((k-1)-1)-1 | [1,6,12] | 18 | [0,0,0,1,a] | [0,0,1,1,b] |

The a 和 b in each row refer to that row's own fourth-cell carries. They are not identified across rows. The source returns both carry prefixes 和 the entire NgCell containing the last two carries, their bounds, both quotients, 和 the emitted fourth-column equation. The proof keeps every such field when destructuring the three predecessors.

The final SAME actual row has [1,6,12] 和 fourth>=18. The already source-reviewed theorem
`ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen`
bounds its fourth by17, giving a contradiction. No local profile is asserted to occur in orbit196.

## Growing branches

The first incoming growing branch would have outer10 和 second13, excluded by the existing paired emission calculation. The second would have exterior [5,6,12]; its growing head 和 second force the third emission to be at most11. The third would have outer2 和 second13, excluded by its growing second-emission bound. These complete private proofs are literal reuse from Root's source52b3, without new credit.

## The fourth-cell inequalities retain the wrap cases

An NgCell x lo hi y a b contains
x<=18, a<=1, b<=1, a=(x+lo)/10, hi=(x+b)/10,
和 y+10(a+hi)=2x+lo+b.

All three cells have hi=1. Thus x>=9. At x=9, b=1. If lo=1, a=1 和 y=0; if lo=0, a=0 和 y=9. These are retained states of the original cell. Each is excluded only by its specific displayed lower bound. For x>=10, a=1, giving y+20=2x+lo+b.

| lo | Required output | Derived source |
|---:|---:|---:|
| 1 | y>=9 | x>=14 |
| 0 | y>=14 | x>=17 |
| 1 | y>=17 | x>=18 |

The new Lean scalar proofs destructure the whole NgCell 和 use omega. The independent scalar evidence retains all original local cells before filtering the lower bounds; it finds10,4,2 qualifying states with minima14,17,18. This is a check of three isolated equations, not a profile graph or an orbit census.

Native117 independently checked precisely these inequalities by direct algebra, including both x9 wrap behaviors. That consultation is preserved in AUTHOR_INPUTS, is not a full source review, 和 is not counted as native verification.

## Dependencies and scope

Twenty utility/scalar declarations are literal reuse from Root's29118-byte ZeroArmHighSecondChainObstruction source52b3f378. The three first-three incoming proof bodies are likewise retained literally up to the new fourth-cell inequality. This extends Root's exact U=11 theorem; that old case is not recredited.

The terminal actual bound is the complete13037-byte ZeroArmIncomingObstructions source7dbeb94d, authorfinala0bb935d, genuinefinal5aac3f0e. The complete source, audit, API 和 genuine report are retained in the author input. That supplier remains native-pending. The direct Foundation 和 PrefixObstruction inputs are the accepted whole sources; no existing native object is replayed.

The new source18622B 和 audit816B were published at a71ec0faa4d563a8025881a135d0abe25ed6022e before the author packet was sealed. The author checker passes61/0; its count is separate from genuine source/API review 和 compilation. The parent038aded preserves Native117's completed genuine Task19 review, but Task19 is not an import of this module.

## Unresolved research

This bound is uniform in width, but it is not a proof of P196 or a complete B-frontier exclusion. A prospective application concerns the growing predecessors of the retained [1,5,9,10] 和 [1,5,9,14] return ports. That complete continuation 和 its SAME-history attachment still require their own source. No occurrence or new global exclusion is asserted here.
