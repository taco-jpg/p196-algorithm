# SAME-history actual-clock frontier

Status: **SOURCE_ONLY_UNCOMPILED**. The three complete Lean proof terms and their expanded imported examples are saved. No compiler or checker of Lean proof objects ran in this lane. P196 remains unresolved.

## New reduction

Write B for an actual canonical row with folded prefix [2,14,14,c], c<=1. The existing full parent selects actual rows p, q, r at clocks k-1, k-2 and k-3, with r prefix [9,16,3+9*v,6+9*h]. Its complete minimal-width statement is retained.

### The v=0 arm

The parent gives h=1. Applied to the SAME r, the new first endpoint supplies the following actual history:

| Row | Clock relative to B | Width | Folded prefix | Growth into next row | Low carries through cut4 | Reflected carries through cut4 |
|---|---:|---:|---|---:|---|---|
| r | k-3 | W-2 | [9,16,3,15] | 1 | inherited | inherited |
| a0 | k-4 | W-2 | [4,18,1,7] | 0 | [0,0,1,0,0] | [0,1,0,0,1] |
| b0 | k-5 | W-2 | [2,9,0,13] | 0 | [0,0,0,0,1] | [0,0,0,1,1] |
| c0 | k-6 | W-2 | [1,4,10,6] | 0 | [0,0,0,1,0] | [0,0,1,0,0] |
| e0 | k-7 | W-3 | [10,3+9*u0,16,9], u0<=1 | 1 | [0,1,u0,1,1] | [1,u0,1,0,0] |

Every row is canonical for orbit196 at the displayed clock. Each has admissibility, an exact nextWidth identity and an all-column nextColumns equality into the immediately newer retained row. These are actual historical witnesses, not locally feasible projected rows.

The first three inverse prefix calculations already occur privately in the v0 width source. This work exposes their complete arbitrary-width actual chain, retains their carry arrays and extends it to the fourth older growing frontier. It does not count those reused elementary prefix calculations as independent new discoveries.

For the oldest incoming row, outer1 forces growth and source outer10. Its second is3+9*u0. The third is7+9*b; output fourth6 forces b=1 and reflected third carry0. This then forces source fourth9, low fourth carry1 and reflected fourth carry0. The old width proof used the last mismatch only at width8; this endpoint records the full arbitrary-width profile instead.

### The v=1 nongrowing arm

The existing parent gives the SAME a@(k-4), with width L=W-2 and prefix [4,18,5,13+4*h]. The new second endpoint supplies:

| Row | Clock relative to B | Width | Folded prefix | Growth | Low carries through cut4 | Reflected carries through cut4 |
|---|---:|---:|---|---:|---|---|
| a | k-4 | L | [4,18,5,13+4*h] | 0 | inherited | inherited |
| b1 | k-5 | L | [2,9,2,16+2*h] | 0 | [0,0,0,0,1] | [0,0,0,1,1] |
| c1 | k-6 | L | [1,4,11,7+h] | 0 | [0,0,0,1,0] | [0,0,1,0,1] |

Both growing alternatives are excluded by exact incoming equations, uniformly in width. An output [4,18,...] cannot grow: source outer13 makes its second emitted folded value too small. An output [2,9,2,...] cannot grow because the first two emitted values force its third to be at least6. Nongrowing scalar equations then give the unique displayed prefixes and carry arrays.

### The retained v=1 growing arm

It is preserved literally, including all bounds and minimal-width conditions. Its SAME a@(k-4) has widthL=W-3 and prefix [18,7+9*b,5+9*b,1+9*z-h]. The outer parent bit t and this arm's inner bit t remain distinct binders. Neither this arm nor its positive-clock hypothesis is removed.

## Exact endpoints

1. `actual196_nine_sixteen_three_fifteen_clock_frontier`, nine explicit callers, complete raw type3184B: arbitrary actual [9,16,3,15] at k/W with W>=5 gives the four older rows and k-4<k.
2. `actual196_four_eighteen_five_clock_frontier`, eleven explicit callers, complete raw type1668B: arbitrary actual [4,18,5,13+4*h] with h<=1 and W>=5 gives the two older rows and k-2<k.
3. `actual196_two_fourteen_fourteen_same_history_clock_frontier`, nine explicit callers, complete raw type9251B: extends the complete current minimal-width parent by the v0 four-step history and v1 nongrowing two-step history, attached to the SAME retained witnesses.

Undoing exactly the two type-extension frames restores the complete4440B parent type byte for byte. The added content is4811B. The full p/q/r suffix and the growing v1 arm are literal. The original minimal-width clauses are retained. The older widths and absolute clocks are normalized only by Nat.sub_sub and numeral reduction.

## Why this does not close induction

The inspected3/10/14 continuation has a u=0/e=1 arm whose a7=1 subcase reaches SAME B@(k-7). The fourth-small property used here is provided by the repaired SmallFourthIncoming module, which remains native pending in the frozen continuation. Accepted NongrowingSelection alone supplies the nongrowing r7 arm without that fourth-small refinement.

A return in the other direction is missing. The exact unresolved frontiers are:
- the growing [10,3+9*u0,16,9] row at B clock k-7/widthW-3, with the complete four-row forward history above;
- the nongrowing [1,4,11,7+h] row at k-6/widthW-2, with its complete two-row forward history into the retained v1 nongrowing a;
- the original growing [18,7+9*b,5+9*b,1+9*z-h] row at k-4/widthW-3, with all parent constraints.

For a direct induction excluding B, the still-unproved obligation is: every actual B history has an actual B row at some j<k. An earlier3/10/14 row alone is insufficient: either its complete branch data must force the known return arm, or every other branch of the proposed finite family must also have a strictly earlier member. No such closure is asserted here.

The prefix/carry equations were examined for only a bounded number of immediate inverse layers. They did not supply that return and were not promoted into actual196 occurrences. No unbounded relaxed graph expansion or new finite-width certificate was performed.

## Verification and provenance

The supplied author checker validates complete type transport, literal parent retention, full imported examples, dependency text pins and the exhaustive finite scalar alternatives for eight specified four-column inputs. These are source/API and finite-equation checks, not Lean elaboration or proof-object verification.

Seventeen utility/scalar declarations are literal reuse from the pinned v0 width source. Its private visibility necessitates local reuse. The three v0 inverse lemmas extend their old conclusions with complete carries; the growing frontier adapts the old width-eight contradiction proof to its full profile. The two v1 nongrowing inverse lemmas and the three actual-history endpoints are the new source work.

A volatile tool runtime reset interrupted assembly. The first two full endpoints were recovered and remotely checkpointed atcc8f312c03ec1514c379de30a27ef634419ebaf9 before completion of the full parent. That historical checkpoint is intentionally marked partial. The current source completes the claimed reduction; the mathematical return obligation remains open.

This is authorship following the separately sealed independent reviews. No self-review is presented as genuine independence. No original evidence acquisition, native process, ref mutation, workflow action or fixed7 scope change occurred.
