# Width-three exceptional-pair structure

**Status: UNCOMPILED source candidate.** No Lean invocation, object generation, official replay, or axiom audit has been performed for this module. Independent source review is separate from acceptance. This follow-on remains outside the frozen three-target SCC recovery bundle.

The parent reports ownership of `p196-adb-transparent-third-exceptional-alternation`, fence `1`, claim event `1308`. The bounded novelty review is `review/exceptional_pair_width3_novelty_review_v2.json`; its finding is limited to the inspected owned sources.

## Scope

The physical endpoints retain the original `NeutralNineCap.TransparentCycle.Cycle m Q`, positive `m`, initial head zero, coefficient bounds at every original row `t < 4*m`, 和 the actual final edge back to row zero. The principal structural statements require `(Q 0).length ≥ 3`; the last corollary requires exact length `3`.

The imported mathematical module is only `P196.NeutralNineCap.TransparentThirdCycle`. `Lean.PrivateName` exposes the already-used private rank conversion. The accepted original `third_pair`, `rankTwo`, `keep1`, actual `TransparentStep`, 和 actual clock definitions are reused. There is no fourth-coordinate hypothesis, pending SCC import, new dynamics, graph enumeration, or copied finite certificate.

## Eight proposed public endpoints

All endpoints use namespace `NeutralNineCap.TransparentThirdExceptionalPairs`.

| Endpoint | Proposed result |
|---|---|
| `pair_exceptional_inverse` | Symbolic exact inverse for targets `(4,9)` 和 `(10,8)` before retained-source filtering, with the original guard present. |
| `exceptional_target_cases` | An exceptional target has the opposite exceptional retained source, with the original intermediate pair 和 suffix-carry values. |
| `cycle_third_pair_transition` | Exposes the actual two-edge third-column transition at width at least three, including same-row suffix carries 和 the modulo closing target. |
| `cycle_exceptional_target_cases` | Applies the exact classification to physical rows, retaining their odd-row coefficients 和 actual suffix carries. |
| `cycle_exceptional_pair_dichotomy` | Every even pair avoids the exceptional set, or every even pair belongs to it. |
| `cycle_exceptional_pair_alternation` | The exceptional branch strictly alternates `(4,9)` 和 `(10,8)`, with either initial orientation, across the complete `2*m` even-row walk. |
| `width_three_exceptional_exit` | Either exceptional source of exact length three has actual forward exit zero when its incoming carry is one. |
| `cycle_width_three_nonexceptional` | At exact length three, the original phase-zero exit clock excludes both exceptional pairs at every even row. |

## Symbolic inverse

For `rankTwo a`, `x ≤ 18`, 和 binary `r,s`, write `b = pairB a x r` 和 `y = pairY a x r`. Direct algebra gives

\[
1\le b\le7,\qquad y\le17,\qquad
d=2b+1+\lfloor(y+s)/10\rfloor,\qquad
z=(y\bmod10)+((y+s)\bmod10).
\]

The quotient is at most one. Thus an even exceptional target determines `b` 和 this quotient. The exact inverse is:

| Target | Raw source/carry condition |
|---|---|
| `(4,9)` | `a = 10`, `x = 8` or `x = 17`, 和 `s = 1`; `r` remains binary. |
| `(10,8)` | `a = 4`, `x = 9`, `r = 1`, 和 `s = 0`. |

The accepted original `hasIn 10` definition excludes `x = 17` from `keep1`. The retained physical cases therefore become:

| Even source | Intermediate odd pair | Even target | Actual suffix carries |
|---|---|---|---|
| `(4,9)` | `(4,14)` | `(10,8)` | `r = 1`, `s = 0` |
| `(10,8)` | `(1,9)` | `(4,9)` | `r ≤ 1`, `s = 1` |

These are symbolic consequences of original equations. No saved graph or classification output is a proof dependency. The guard remains explicit in the local statements even though the rank-two bounds imply the stronger bound `b + floor((y+s)/10) ≤ 8`.

## Full return before alternation

Exceptional TARGET membership forces exceptional SOURCE membership. An exceptional source alone does not force an exceptional successor along an arbitrary open path.

The proof sets `F j = Q ((2*j) % (4*m))`, retains `F (2*m) = F 0`, 和 propagates membership backward along every one of the `2*m` original two-edge segments. A generic bounded backward-induction lemma yields all-or-none membership. Only after that closure argument does the opposite-pair classification give forward strict alternation. A separate parity induction states the two possible orientations.

The resulting first-three-entry itinerary, as a consequence of the proposed statements plus the accepted head formulas, is

\[
[0,4,9]\;\to\;[10,4,14]\;\to\;[0,10,8]\;\to\;[10,1,9]
\]

or the same projected itinerary shifted by two rows. This displayed consequence is not a separate checked endpoint. It asserts no period for complete rows or suffixes.

## Exact width three

The original forward constraint in `TransparentStep g 1 c [0,a,x] Z` gives

\[
c=\left\lfloor\frac{x+\lfloor a/10\rfloor}{10}\right\rfloor.
\]

Both exceptional sources have forward exit zero. The original clocks at `t = 0` require incoming carry one 和 exit one, so an exact-width-three cycle cannot start at either exceptional pair. The complete-cycle dichotomy then excludes the exceptional set at every even row.

Empty suffixes do **not** have a universally zero reverse carry: `hiDigits [] k` preserves its supplied boundary carry. The proof retains `1 - exitClock t` in every actual suffix expression. The exact-width-three corollary excludes only the exceptional branch, not the ordinary branch or all cycles of that width.

## Preservation 和 validation status

The first attempted pending-SCC-import draft write was aborted before dispatch; no such source file was created. The first successfully written candidate already uses the symbolic accepted-Third-only route. Its six-endpoint core is preserved as `history/TransparentThirdExceptionalPairs.core_v1.lean.txt`. The later exact-width-three addition is recorded by `history/core_v1_to_width3.diff`.

`SOURCE_PINS.json` records original dependency sources 和 private-name targets. `PUBLIC_API.json` records exact public headers. `SOURCE_MANIFEST.json` 和 `FREEZE.json` bind the candidate artifacts. The metadata distinguishes source review from execution, native acceptance, registry integration, 和 canonical publication.

No original SCC source, graph evidence, controller, native object, recovery plan, or historical failure record was changed. There is no assertion of physical realization, global 196 behavior, or unrestricted reverse-add dynamics.
