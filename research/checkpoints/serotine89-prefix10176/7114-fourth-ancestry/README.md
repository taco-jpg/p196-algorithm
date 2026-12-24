# Growing predecessor fourth-column constraints

Status: **source-only, uncompiled**. Native invocation count: 0. The two endpoints 和 their complete imported type audit are saved beside this note. The sole direct import is accepted PhysicalTransport, original source blob `fa2367d6e8d02d4acb5a703be2ccc028b67414ec`.

## One physical growth edge

`physical_growth_fourth_cases` assumes width `L >= 4`, admissible B prefix `(12,7,9)`, its actual growth edge to C prefix `(3,10,16)`, 和 `16 <= C 3`. Its conclusions fix `carry B (L-2) = carry B (L-3) = 0`, `C 3 = B 3 + 9`, `B 3` in `{7,8,9}`, 和 `B 3 = 9 -> carry B (L-4) = 0`.

The source proof uses C's third physical output to fix the first high carry. C's fourth output excludes a high carry of one at `L-3`; the accepted high transition bounds `B 3 + carry B (L-4)` by nine. All quantities refer to the same B row.

## One additional physical nongrowth edge

`physical_nongrowth_growth_fourth_cases` attaches A prefix `(6,3,9)` through the same actual nongrowth A→B edge. B admissibility is propagated from A with the accepted transport theorem. The conclusion fixes `carry A (L-3) = 1` 和 gives these necessary cases:

| A 3 | B 3 | C 3 | carry A (L-4) |
|---|---|---|---|
| 13 | 7 | 16 | 1 |
| 14 | 8 | 17 | 0 |
| 9 | 9 | 18 | 1 |
| 14 | 9 | 18 | 1 |

Existing head classifications remain explicit hypotheses. No case is asserted realizable; no independent predecessor witness or all-time exclusion is introduced. P196 remains unresolved. The audit repeats both full headers 和 supplies all 10/14 named binders. Independent static peer review 和 actual strict compilation/replay/imported audit remain pending.
