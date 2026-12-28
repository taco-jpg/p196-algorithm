# Independent mathematical review: TenThirteenFiveEvenIncoming

Status: SOURCE_API_PASS_NATIVE_PENDING. The source remains uncompiled.

## Result under review

For an actual canonical orbit196 row of width W >= 5 with prefix [10,13,5,2j], j <= 1, the source preserves this actual history:

[10,13,5,2j] <- NG [5,6,12,9+j] <- NG [2,13,5,9+5u+j] <- NG [1,6,12,14+2u+j].

The clocks are k, k-1, k-2, k-3. Every predecessor has width W, a canonical orbit196 witness, admissibility, carry0, exact nextWidth, 和 a join for every column. The shared parameters obey j <= u <= 1. These are necessary incoming restrictions; the statement does not assert occurrence of a locally admissible model.

## New fourth-column equations

The source uses the exact nongrowing cell equations

a = (x+lo)/10, hi = (x+b)/10,
y + 10(a+hi) = 2x + lo + b,

with x <= 18 和 a,b <= 1.

For lo=hi=1 和 y=2j, the high division gives x+b >= 10. Since b <= 1, x >= 9, hence a=1. The emission equation becomes 2x = 2j+19-b. Its parity forces b=1, giving x=9+j.

For lo=0, hi=1 和 y=9+j, the emission equation becomes 2x=19+j+10a-b. Parity gives b=1-j, hence x=9+5a+j. The combination j=1,a=0 would force x=10 while a=x/10=0, so j<=a. Thus both j=0 wraps remain: (j,a,x,b)=(0,0,9,1) 和 (0,1,14,1). The j=1 case is (1,1,15,0).

For lo=hi=1 和 y=9+5u+j, high division again forces a=1. The emission equation becomes 2x=28+5u+j-b. Under j<=u<=1, the three allowed parameter pairs give:

| j | u | x | a | b |
|---:|---:|---:|---:|---:|
| 0 | 0 | 14 | 1 | 0 |
| 0 | 1 | 16 | 1 | 1 |
| 1 | 1 | 17 | 1 | 0 |

These agree with x=14+2u+j 和 b=u-j. This table records the proof's case consequences, not a newly executed scalar census.

## Growing alternatives

The nineteen reused helper declarations are literal in their existing genuine donor sources.

For output head10, the growing-head equations force source head9, low carry0, reflected carry1. The next output13 would equal p1 mod10, contradicting its bound9.

For output prefix[5,6], the growing head is14. The second-cell equations give p1=1+9a with a a reflected carry bit, 和 low carry2=a. The other contribution to the next output is at most2; its first contribution is at most9. Consequently an output third coordinate at least12 is impossible.

For output prefix[2,13], the growing head is11. The reflected contribution to the second coordinate is at most2; the other remainder is at most9. Their sum cannot be13. These exclusions do not assume a fourth coordinate.

## Complete private profiles

The first profile uses the four nongrowing transitions to obtain [5,6,12,9+j], low carries[0,0,0,1,1], reflected carries[0,0,1,1,1].

The second profile defines u as the SAME predecessor row's carry at4. It obtains [2,13,5,9+5u+j], low[0,0,1,0,u], reflected[0,1,0,1,1-j]. It retains both wraps through j<=u.

The third profile consumes those same j,u values. Its output is [1,6,12,14+2u+j], low[0,0,0,1,1], reflected[0,0,1,1,u-j]. All subtractions are protected by j<=u<=1. The source explicitly normalizes the reflected indices to L-4.

## Actual clock, width, 和 witness transport

The accepted canonical decimal-length theorem identifies the width of the supplied canonical representation with the width in numeric196_width_bounds. Its upper inequality yields 2W<=k+7. At W>=5 this supplies positive clock, so actual_predecessor applies without an extra caller clock premise.

That utility returns a canonical predecessor at k-1, an admissible column function, a width L>=4, nextWidth=L or L+1, 和 an all-column transition join. Each private profile proves carry0. The literal nextWidth definition therefore gives L=W. Substitution transports the canonical witness, every carry equality, 和 the full join together.

The composite consumes the exact p witness from its first public theorem to construct q, then consumes that exact q to construct r. Four Nat.sub_sub normalizations establish the canonical clocks k-2/k-3 和 their strict predecessor inequalities. No separate existential history or replacement digit function is used.

## API 和 custody

Four complete source types equal the four imported audit types byte-for-byte:944,986,991,2392 raw UTF-8 bytes. Their explicit caller counts are11,11,14,11. The standard genuine report preserves all four full/raw public/expanded maps.

Source 和 audit originate at0e0d2a9fb96afce5e31337e160dc0285c36d332e. Documentary binding1e7ccd989fb1252c62d9f511b4e2a69a73aef99f 和 finalc3ec83f5402f5a08d25d7ec3560e0739dfdafed3 do not change these bodies.

Current94 source/API checks are independently reproducible. Root's author59 is separately attributed. No Lean execution, original acquisition, opaque payload read, accepted-proof replay, workflow action, ref mutation, or new scalar census occurred.
