# Independent statement review: first-three exclusions

Reviewer role: `/root/research_intake`, independent static specification reviewer for researcher530. Author role: `/root/lean_environment`. This role attribution binds the sources below; it is not a cryptographic signature.

**Verdict: accepted.** Incoming modes, short widths, actual-source carries, supplied numeric targets, positive seeds, and original ages are preserved. No specification problem was found. Reviewer Lean/provider/checker, inverse-search, and numeric-orbit executions: zero.

## Exact sources

| Source under `sources/P196/Direct196Nongrowth/` | Bytes | SHA256 |
| --- | ---: | --- |
| `FirstThreePrefixPredecessors.lean` | 7423 | `4b99afb4de32ca2dfc40598ca2d7d0c933b34ce478af049a28ccb4d8960e1dd1` |
| `FirstThreePrefixExclusion.lean` | 3718 | `b283c4f8be6665cae0315c111a8006e9e060e8aa9615c9e0e9e35904b3b253b5` |

Namespaces: `P196.Direct196Nongrowth.FirstThreePrefixPredecessors` and `P196.Direct196Nongrowth.FirstThreePrefixExclusion`.

## Raw predecessor implications

`raw_fourteen_nine_five_inverse` assumes only a supplied admissible full source and its exact actual output prefix `[14,9,5]`. It covers both terminal carry modes. Growth would force the first decimal output digit13, contradicting its bound9. Nongrowth then forces the same source prefix `[7,4,12]`, low carries001, and reflected carries011 through index3. The existing even nongrowing inverse is applied to the same actual source at its first column.

`raw_growing_five_four_fifteen_inverse` assumes the supplied admissible source, explicit terminal carry1, and only output prefix `[5,4,15]`. It forces that same source to begin `[14,9,5]`, with low carries110 and reflected carries00 at indices1–2. Reflected carry3 is not fixed by its conclusion. Neither endpoint has a fourth/fifth-column condition or restricts the input to the earlier five-column profile alternatives.

Both endpoints derive `N≥4` from the accepted actual-output prefix/symmetry API before accessing the first three columns and carry3. No short width or alternate mode is omitted.

## Numeric compositions and ages

`numeric_after_four_no_fourteen_nine_five` retains the supplied canonical current digits/width, with explicit `0<n` and `4≤t`. Its predecessor is canonically represented at the exact age `t-1`; canonical next-step representation and `represented_prefix_iff` transfer the supplied target prefix to the actual source update. The new raw inverse produces `[7,4,12]` on that predecessor at age `t-1≥3`, contradicting the accepted `numeric_after_three_no_seven_four_twelve` endpoint. That provider has only the first-three prefix hypothesis, so the new result does not inherit a hidden five-column tail restriction.

`numeric_after_five_no_five_four_fifteen` retains the supplied current row, positive seed, and `5≤t`. Its numeric contract has no additional growth assumption. It reuses researcher436's accepted `five_four_fifteen_incoming_growing` theorem, whose public contract needs only age≥3 and the first-three coefficients `[5,4,15]` on the same supplied adjacent rows. Its actual growth equality, exact next width, and full column map justify the raw growing inverse. The resulting `[14,9,5]` belongs to the actual predecessor at age `t-1≥4`, where the new age4 exclusion applies.

Both predecessor clocks are guarded by their stated age bounds. The `prefix_transport` call converts index bounds using the returned exact `nextWidth=L` equality and the same full map. No saturating subtraction is used as an unguarded predecessor. Auxiliary initial/predecessor witnesses do not replace the supplied current target representation.

`decimal196_after_five_no_five_four_fifteen` specializes the positive seed to196 while preserving the caller's full canonical digits and width. Its specialization uses only positivity of196; it performs no orbit replay.

## Scope and observed evidence

The `[14,9,5]` exclusion applies to every positive-seed orbit at age≥4. The `[5,4,15]` exclusion applies at age≥5. These statements impose no fourth/fifth coefficient restriction. Earlier ages of arbitrary seeds are not excluded by these endpoints; an all-age literal196 result requires the separately checked early196 width/parity result.

Observed successful receipts: `raw03.json` exit0 in3.7067470449983375s; `numeric01.json` exit0 in6.83479533100035s; `checker02.json` exit0 in8.015082283993252s. The checker names both modules and records unchanged object identities. Current source axiom logs contain only `propext`, `Classical.choice`, and `Quot.sound` for all five endpoints. The stable source hashes match this review. Earlier failed/killed attempts remain historical records; this review binds the successful stable revisions.

The imported expanded audit belongs to the author's separate verification record. This review inspected the source contracts and existing compile/replay evidence without repeating any stage. The results establish their exact prefix exclusions; they do not decide P196.
