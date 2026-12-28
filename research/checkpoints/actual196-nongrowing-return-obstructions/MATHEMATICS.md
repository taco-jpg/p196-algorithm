# Actual nongrowing return obstructions

**SOURCE_ONLY_UNCOMPILED.** Five complete Lean proof bodies 和 five fully expanded imported callers are preserved. The author checker is a source/scalar check, not Lean acceptance.

## Statements

1. `admissible_one_five_twelve_fourth_ge_seven`: for one Admissible source of width at least4 whose output begins [1,5,12], the fourth output is at least7.
2. `no_admissible_into_eleven_eighteen`: an Admissible source of width at least2 cannot output first two columns [11,18].
3. `actual196_one_five_twelve_fourth_ge_seven`: the first bound is transported to one supplied Canonical actual196 row of width at least5.
4. `actual196_eleven_eighteen_impossible`: the second obstruction is transported to one supplied Canonical actual196 row of width at least5.
5. `actual196_two_eleven_nine_incoming`: an actual196 row at clock k, width W>=5, with first three columns [2,11,9], has a SAME nongrowing canonical predecessor at k-1, width W. Its first four columns are [1,5,9+5*s,x], with all scalar bounds, full next-column map, exact nextWidth, strict clock, 和 both first-four carry histories.

The exact five raw type lengths are197/147/211/165/1125 bytes; explicit caller counts are7/6/8/7/8. All four public/expanded type maps are retained in API_BINDINGS.json.

## The [1,5,12] lower bound

Head1 excludes the nongrowing width arm through the accepted no-overflow outer bound. In the growing arm the same source begins10, with first low carry1.

Let a,b,c be its reflected carries at L-1,L-2,L-3. The second output5 gives source second4+9*a 和 low second carrya. The third output12 then gives source third8+9*b 和 low third carryb. The fourth output is therefore
`(source_fourth+b)%10 + (8+9*b+c)%10`.

For binary b,c the reflected remainder is respectively8,9,7,8. The other remainder is nonnegative. This proves the lower7 without discarding either carry value.

This improves the previously saved terminal-zero contradiction: fourth4 is also excluded, while fourth9 is retained. The complete corrected return chain itself remains a separate proof obligation.

## The [11,18] obstruction

For a nongrowing input, the head11 cell forces source head5, first low carry0, 和 first reflected carry1. A second cell with output18 would require
`18+10*(a+1)=2*x+b`,
`a=x/10`, 和 `1=(x+b)/10`, with x<=18 和 binary a,b. These conditions are inconsistent.

For a growing input, the head11 cell forces source head10 和 first low carry0. Its second output is
`source_second%10 + (10+first_reflected_carry)%10 <= 10`.
It cannot equal18.

## Why the final reduction needs the actual clock

The target [2,11,9] cannot have width5 because its central column9 would be odd. Thus W>=6.

Select its actual canonical predecessor p at k-1, with exact width L, Admissible folded columns, nextWidth=W, 和 the full column join. If this step grows, then L+1=W 和 L>=5. The growing head2 gives source head11; the second output11 forces source second18. The previously proved actual [11,18] obstruction applies to this SAME p at k-1. A merely local source row would not justify that invocation.

Consequently the step is nongrowing, so L=W. Its first two source columns are1,5, with low carries0,0 和 reflected carries0,1. The third cell retains both possibilities:
- source third9, low third carry0, reflected third carry1;
- source third14, low third carry1, reflected third carry1.

Let s be that low third carry, x the fourth source column, a its low fourth carry, 和 b its reflected fourth carry. The complete exported fourth-cell constraints are
`a=(x+s)/10`,
`1=(x+b)/10`,
`target_fourth+10*(a+1)=2*x+s+b`.

The same source histories are low[0,0,0,s,a] 和 reflected[0,0,1,1,b]. All four variables stay correlated with p; no independently selected predecessor is substituted.

## Relationship to the failed universal cut

The parent checkpoint5c78da373ed40398655f943c1e1e8d0f5e50add1 preserves the failed universal-cut draft, its two omitted-wrap scalar cases, 和 full physical witnesses. That draft is excluded. This module does not import it or consume its false unique-row conclusions.

Two valid private scalar proofs are copied from that saved draft, with complete source supplied for provenance. Their direct proof bodies 和 the new strengthened bound are checked as source here. The twelve utility proofs are literal copies of the fully read Root7dbeb94 source; the earlier one-five second-cell scalar is copied from Rootcd275. These donor modules are not imported.

Only Foundation 和 PrefixObstruction are direct imports. No current native cohort, workflow, ref, original log, or object custody changes.

## Remaining scope

This packet gives a usable actual-clock reduction for the surviving [2,11,9] ports, but does not close a finite induction family. The s=1 source branch 和 the correlated fourth cell must be analyzed without erasing either wrap. The surviving [1,5,12,9] port also remains open. No profile occurrence in orbit196 is asserted.

Author61/0 covers exact source/audit/type/caller bindings, literal donors, paired-cell formulas, the two third9/14 alternatives, 和 all38 fourth-cell states satisfying the displayed quotient conditions. No graph census or Lean execution was performed.
