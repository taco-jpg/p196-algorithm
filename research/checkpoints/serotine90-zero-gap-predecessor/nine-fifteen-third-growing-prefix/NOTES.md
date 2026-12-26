# Third outer-five growth placement: necessary nine-ending prefix

Status: **SOURCE_ONLY_NATIVE_PENDING**. Complete ordinary Lean sources, full unspecialized APIs/audits, all bounded scalar work 和 whole-file inverses are saved. No Lean/native process or accepted-proof replay was run.

## New result

The generic source `b1edad9fd8763a54738a1ddf3be52974620cb835` defines
`ZeroGapOuterFiveThirdGrowth.third_growth_nine_prefix`, with32 explicit arguments 和28 output fields.

It retains seven SAME rows `u,t,s,r,q,a,b`, widths
`U,U+1,U+1,U+1,U+1,U+2,U+2`, all seven admissibility hypotheses 和 all six complete finite joins. The six supplied outgoing clocks are G/NG/NG/NG/G/NG. The source does not need an additional clock hypothesis on b. It assumes `4≤U`, heads10/1/2/5/10/1/2, 和 b's entries1..3 equal4/17/14.

The necessary coefficient profiles are:

| Row | Entries0..3 |
|---|---|
|a|1,2,8,17|
|q|10,10,7,9|
|r|5,5,3,9|
|s|2,12,11,9|
|t|1,6,5,9|
|u|10, then5 or14, then0 or9, then9 or18|

The theorem also preserves these actual low/reflected cut4 pairs:

| Row | low cut4 | reflected cut(width−4) |
|---|---|---|
|a|1|0|
|q|0|1|
|r|0|1|
|s|1|0|
|t|0|1|

These are necessary conditions for supplied full physical rows. The statement does not assert that every combination of the displayed u alternatives extends to a row.

## Exact actual-orbit attachment

The actual source `e4adf0fc8781591f732172e6093cf87d21656dbd` defines
`ZeroGapActualNineFifteenThirdGrowthNinePrefix.actual196_residual_third_growth_nine_prefix`, with the same original12 caller inputs as the preceding actual support.

It calls the source-reviewed parent
`actual196_residual_outer_five_two_growth_places`
from `a9c0408dc9dc4928558a988eae2da317598cec3e` once, with all12 original inputs. All85 returned witness/fact bindings are retained literally, including:

- age77, the actual canonical p row 和 full residual110 target;
- the SAME r/q/a/b rows at k−4..k−1, all representations, admissibility, finite joins, pair values 和 predecessor support;
- the complete growing-b result 和 nongrowing-b clock/head result;
- the SAME u/t/s rows at k−7..k−5, all representations, admissibility, lower width bounds, complete joins, numeric steps 和 pair values;
- the original three-way outer-five split, the earlier p3-four conditional result 和 the stronger two-growth-placement disjunction.

One new implication is appended:

`bNG → p1=9 → sNG → p3=9 → [the28 necessary profile/carry facts]`.

Under these guards, the parent's two-placement result internally selects tNG/head1/uG/head10. It supplies the width equations; the earlier nongrowing-b result supplies rNG/qG/aNG 和 heads5/10/1/2. The full SecondPredecessorSupport, together with p1=9 和 p3=9, selects b's2/4/17/14 profile. Thus no new caller age, ancestor, clock, fixed-word or actual-entry premise is required.

The generic theorem is applied with the exact retained seven rows 和 all six retained joins. Its width expressions U+1/U+2 are transported back to the original actual widths T/S/R/Q/A/B. The supplied `4≤U` is an existing parent fact, so every growing emission at index3 is interior even at the smallest permitted U.

The p3=4 case remains in the preserved parent result. No universal p3-nine assertion or exclusion of all nongrowing-b histories is made.

## Mathematical derivation

The ending nongrowing a→b edge first forces a1=2, a2=8 和 a3=17, with its actual reflected cuts. The growing q→a edge gives q1∈{1,10} 和 q2∈{7,16}. If q2=16, the delayed reflected term at column3 is at most7, so a3≤16, contradicting a3=17. Therefore q2=7; its next growing emission forces q3=9 和 the stated q carry cuts.

Suppose q1=1. The three preceding nongrowing rows then force:
r1/2/3=0/13/14,
s1/2/3=10/6/7,
t1/2/3=5/3/3.
The growing u→t edge at column1 gives u1=4 or13. Column2 output3 excludes4 和 forces u1=13, u2=9 和 the reflected cut at U−3 equal0. At column3, the delayed reflected term is then9. It cannot contribute to t3=3. This eliminates q1=1.

With q1=10, the same exact nongrowing equations give r1/2=5/3, s1/2=12/11 和 t1/2=6/5. The u edge gives u1=5 or14. Its column2 equations imply either u2=0, or u2=9 with reflected cut at U−3 equal1. In either case the column3 output t3 is at most10. The possible r/s/t column3 equations, with q3=9, then force all three coefficients r3=s3=t3=9. The last u equation gives u3=9 or18. The ten low/reflected cut4 facts follow from the SAME physical recurrences.

All of these arguments are present in the complete Lean body, using ordinary `omega` on actual bounded quotient/modulus equations. The proof uses no centre meeting or future output beyond the stated b prefix.

## Bounded computation 和 its precise limit

The bounded scalar-construction program is
`209ae1c5e01689bef605b33d97a122356e54e94f`;
its complete actual output is
`aa35853eebc50c3eecbc820d1ab90e32ffb6bbb1`.

It reconstructs only columns0..3 under the six specified clocks 和 heads, starting with b2/4/17/14. The successive compatible local prefix counts are1,2,3,4,5,8 across a,q,r,s,t,u. All eight final local configurations satisfy every coefficient 和 cut fact in the generic statement.

There are five distinct u coefficient prefixes:
10/5/0/9,
10/5/0/18,
10/14/0/9,
10/14/0/18,
10/14/9/18.
Different final reflected bits account for the eight complete local configurations. This exact local list remains computational evidence; the public Lean theorem states the28 necessary consequences, not a converse or a full eight-case classification.

No symmetric-width completion, centre parity completion, target census, actual196 occurrence or full physical countermodel is inferred from these eight scalar configurations. The saved old graph 和 existing fixed controls were not rerun.

## Source/API integrity 和 reproducible checks

The generic private `ng_cell` 和 `g_cell` bodies are byte-exact ordinary specializations already present in the source-reviewed53bd module. Their accepted mathematical foundations remain the public Foundation carry/delay/emission identities. The new module imports Foundation directly; it uses no private-constant resolver or meta command.

The full APIs are `38688acd31bacc39136b5bb9b91131f60620eb1d` (generic32) 和 `c18e0956269064947f5c0fa8cccb0457f31a99e7` (actual12). The full audits are `d6c512877db3e0c80d8082d33a1c0988e50f87f1` 和 `dc361ebd553f9ccf046409a1ef776c2c9dd82990`. Each audit reproduces the entire literal statement 和 applies every input in order.

Complete inverse `3326cefc99d5dd85927604048a186847a4216ca8` includes all eight new source/API/audit/computational files, plus the separate exact parent-header rename/append inverse 和 all85 retained bindings. All whole-file forward/reverse identities were checked.

The executable author verifier is `edb29b0215bc06cfa8d23768d30eb0444703d6cf`; its38 passing source/interface/inverse/scalar checks are `b3edc5357a5c9de00fcd88e2e7934bb45f65a53f`. It verifies all28 facts on every saved scalar configuration, the32/12 unspecialized interfaces, the full caller/header preservation, all85 retained actual bindings, exact joins/width transports 和 ordinary-source restrictions.

All saved blobs were fetched back exactly. This is author verification, not independent source acceptance or native Lean acceptance. The preceding actual parent is source-peer reviewed at `1d25ebcd1d0cb6d5326a6616855a6c99d9559a6d`; no new acceptance is inferred from that record.

## Research significance

This is a new restriction in the remaining third growth placement. CG confirmed that the existing outer5/2/1 support gives only the placement split 和 complete actual ancestry, not these column1..3 profiles. The immediate-sG14 control remains disjoint. The present result supplies a much narrower actual-row starting profile for further work on the sNG/tNG/uG branch while retaining the original p3-four alternative 和 leaving full-width realizability explicit.

The frozen native inventory remains untouched. No controller, provider log, binary artifact, workflow, ref or accepted object was acquired or changed. P196 remains unresolved.
