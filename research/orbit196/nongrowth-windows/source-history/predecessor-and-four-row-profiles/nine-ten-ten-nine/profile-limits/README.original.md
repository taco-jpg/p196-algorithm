# P9 predecessor profile limits

## Established endpoints

The module `P196.Direct196Nongrowth.PNineTenTenNineQProfileLimits` imports the accepted `PNineTenTenNineQParents` object unchanged. All four public endpoints passed strict Lean 4.19.0 compilation, official default-kernel replay of the identical new object, and a separate imported full-statement/axiom audit. See `RESULT.json`, `attempt2.PLAN.json`, and the original logs.

| Theorem | Exact mathematical contribution |
| --- | --- |
| `growing_profile_width_eight_impossible` | `Admissible 8 q`, `GrowingProfile q 8 z`, and `z = 7 ∨ z = 8 ∨ z = 9` imply `False`. |
| `canonical_width_nine_nongrowing` | For supplied canonical digits of `orbit n (t-1)` and `orbit n t`, with `1 ≤ t`, current width nine, and current coefficient prefix `[9,10,10,9,z]` for `z ∈ {7,8,9}`, the supplied predecessor has width nine and satisfies `NongrowingProfile`. The conclusion retains the exact successor width and every in-bounds coefficient equality. |
| `growing_local_example` | The canonical arbitrary seed `9000919`, with exact coefficient word `[18,1,9,0,9,1,18]`, has `step 9000919 = 18190928`, grows from width seven to eight, and has normalized successor word `[9,10,10,9,9,10,10,9]`. Its source satisfies `GrowingProfile` with `z = 9`. |
| `nongrowing_local_example` | The canonical arbitrary seed `49495060`, with exact coefficient word `[4,15,4,14,14,4,15,4]`, has `step 49495060 = 55554554`, remains at width eight, and has the same normalized successor word. Its source satisfies `NongrowingProfile` with `z = 9`. |

The width obstruction uses the symmetry already included in `Admissible`: at width eight it gives `q 3 = q 4`. The growing profile gives either `q 3 = 0` and `q 4 = z` or `z+9`, or `q 3 = 9` and `q 4 = z+9`. Each possibility contradicts that equality for the three permitted values of `z`. The canonical corollary applies the accepted same-row classifier and eliminates only its growing-width-eight branch.

The explicit source digit functions are least-significant first. All displayed source words, exact arithmetic steps, successor widths, normalized successor words, and named profile predicates are conjuncts of the corresponding kernel-verified example theorem. These examples assert no membership in the orbit of 196 and no earlier ancestry. They show that an unconditional exclusion of either entire local profile family cannot follow from those local hypotheses alone. They do not refute an exclusion using additional orbit-age or 196-specific information.

## Verification

The accepted target is the source/object pair identified in `RESULT.json`. The target source has SHA-256 `ba5d218ada90353b6cac178f552d626f83882e17f2ee1d53124e828e7d3b3144`; its `.olean` has SHA-256 `6e11231b3cee886b33835cd9dc518fe884b98f52d95c95c21aef444bfd84077d`.

| Stage | Result | Elapsed seconds |
| --- | --- | ---: |
| Strict compile with one thread, `autoImplicit=false`, `warningAsError=true`, `Elab.async=false` | Exit 0 | 1.023 |
| Official `lean4checker -v` on the identical new `.olean` | Exit 0 | 0.573 |
| Separate imported full-statement and transitive axiom audit | Exit 0 | 0.832 |

The width obstruction and canonical corollary report only `propext`, `Classical.choice`, and `Quot.sound`. Both local example endpoints report no axioms. The accepted target has no `sorry`, `admit`, `native_decide`, new axiom declarations, or unverified imported project object. All three accepted dependency source/object pairs were identity-checked before and after verification; none was recompiled or replayed. The accepted closure, compiler/checker identities, exact invocation arguments, stdout/stderr, and resource limits are recorded in the plan and receipts.

The first compilation attempt failed only because the two named profile predicates had not been unfolded before requesting their decidable instances. The source was repaired by explicitly unfolding each profile before `decide +kernel`. The failed source snapshot and original diagnostic logs are retained under `attempts/attempt1/` and `logs/attempt1.compile.*`; they are excluded from the verified target source tree. The later source snapshot, accepted object, and three successful logs are preserved without alteration.

## Scope and handoff

This is a bounded extension of the accepted P9 predecessor classifier, not a resolution of P196. No additional finite-rank computation, broader predecessor search, original-196 orbit computation, or replay of accepted dependencies was performed. The existing classifier and the independently developed ranked-survivor composition remain unchanged. Parent researcher 531 handles remote publication and issue coordination.
