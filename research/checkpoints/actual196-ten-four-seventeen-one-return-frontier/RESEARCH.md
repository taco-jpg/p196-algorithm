# Task39 — actual [10,4,17,1] four-step frontier

P196 remains **UNDECIDED**. The complete Lean source and full imported audits are present, but neither endpoint has yet been compiled. Source/API checks are not native acceptance.

## Exact statement

For an actual canonical decimal reverse-and-add iterate of196 with width W≥5 and folded exterior [10,4,17,1], the candidate theorem derives W≥9 and retains this complete predecessor history:

| Row | Actual clock | Width | Exterior | Low carries | High carries |
|---|---|---|---|---|---|
| p | k−1 | W | [5,2,8,10] | [0,0,0,0,1] | [0,0,0,1,1] |
| q | (k−1)−1 | W | [2,11,3,15] | [0,0,1,0,1] | [0,1,0,1,0] |
| r | ((k−1)−1)−1 | W | [1,5,11,17] | [0,0,0,1,1] | [0,0,1,1,0] |
| s | (((k−1)−1)−1)−1 | W−1 | [10,4+9a,7,9] | [0,1,a,0,0] | [1,a,0,1,1] |

Here a≤1. Every row retains its SAME canonical witness, admissibility, nextWidth equality, complete column join and full five-entry low/high carry vectors. Every predecessor clock is proved strictly smaller using that same actual row. The first three steps are nongrowing; the final step grows.

## The new terminal calculation

Incoming [1,5,11,17] must grow because a nongrowing exterior cannot begin with1. The preserved scalar calculations give source columns10,4+9a,7+9b. Write c and t for the next reflected carries. The fourth equation is

`17 = (x+b)%10 + (7+9*b+c)%10`, with `c = (x+t)/10`.

Explicit binary cases for b,c,t force b=0,c=1,x=9,t=1. Thus the same source has [10,4+9a,7,9], low[0,1,a,0,0] and high[1,a,0,1,1]. There is no discarded carry wrap in this equation.

The source width L cannot be4,5 or6: symmetry would respectively equate9 with10, with4+9a, or with7. It cannot be7 because the middle column would be9, while a middle column sum is even. Therefore L≥8 and W=L+1≥9.

## The three earlier actual rows

The initial growing alternative is ruled out by the already reviewed private [10,4,17] calculation; its third column cannot reach17. The fixed nongrowing cell equations give [5,2,8,10]. The reviewed five-two helper excludes growth in the next row; its exact cells give [2,11,3,15]. The reviewed two-eleven-small-third helper at third3 excludes the next growth; its cells give [1,5,11,17].

Each composition applies the predecessor theorem once, transports all four columns through the same full join, proves L=W, and then uses that same p, q or r in the next application. No independent local witness replaces an actual row.

## Reuse and verification boundary

Twenty-one private declarations are literal source reuse: nineteen from Root Task36's complete source and two scalar helpers from Task37. Task36 has an independent whole source/API review150+33/0; Task37 has author-only source checks, with whole genuine review and native compilation pending in the historical snapshot used here. The donor modules are not Lean imports. This complete module imports only the accepted Foundation and Prefix modules, so its minimum new native closure is one module/two endpoints.

The full author reproducer checks74 source/API/origin properties. Five bounded scalar checks cover the four fixed NgCell equations and the new fourth equality; twelve point checks bind the declared profile vectors to those equations. These are ordinary bounded arithmetic checks, not an orbit or graph census, and they are not Lean acceptance.

Both final a choices remain. This resolves no global P196 obligation by itself; it sharpens the remaining Task35 b=1,c=0 actual-history branch. Future exclusions must apply to SAME s at the preserved exact clock and width.
