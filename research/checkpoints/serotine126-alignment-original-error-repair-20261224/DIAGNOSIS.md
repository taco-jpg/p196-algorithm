# Original alignment compile failure: exact source repair

Status: complete proposed repair; native verification pending.

The actual original first compile failed with exit 1 after 39.88508637 seconds. Its full 3400-byte log is retained unchanged at the original carrier commit 76be53fdf80c0859f5b39c5a4ca755e87c2c3308. There were nine omega errors, at original source locations 62:39, 65:39, 77:39, 90:2, 99:39, 112:2, 127:39, 129:27, 132:39. No target object was produced, no module was completed, 和 the inverse module was never executed. The failed compile's sorryAx reports are not accepted theorem evidence.

## Cause

The private generic high_cut 和 nongrowth_at helpers expose a cut written L - (i + 1). At a literal application, the inferred local type can still contain carry q (L - (2 + 1)) or carry q (L - (1 + 1)). The original omega diagnostics explicitly treated these as separate opaque atoms from the existing carry q (L - 3) 和 carry q (L - 2) bounds. The missing connection was literal index normalization, not a new carry assumption.

## Exact repair

Eight local bindings now state their full expected types with literal cut indices before invoking the same helper:
- one nongrowth emission at index 1;
- two nongrowth emissions at index 2 that are consumed by omega;
- one high-cut equation at index 1;
- four high-cut equations at index 2.

The proof terms are the original helper applications. Their type conversion uses only the definitional equalities 1+1=2 和 2+1=3. No row, carry, width, hypothesis, bound, or conclusion is changed. Two other nongrowth index-two applications were already consumed by successful rw steps; they remain byte-identical. The exact eight replacements reconstruct the complete repaired source.

The generic helper definitions, complete tail beginning at iter_width_ge, both full public theorem types, both public proof bodies, both axiom queries, original full imported audit, imports, heartbeat settings, 和 inverse source are unchanged. The repair adds 553 bytes.

## Verification boundary

SOURCE_DELTA.json contains every changed span 和 its exact old/new text. AUTHOR_REVIEW.json contains the nine-error mapping, full unchanged public headers, source/audit identities, original failure identities, 和 actual static checks. The full source is stored, not only a patch.

No new Lean invocation, provider execution, official replay, ref update, workflow edit, active Lean edit, or registry update occurred. Root95 owns independent review 和 the separately authorized same two-module/three-endpoint retry. The repaired source must pass its strict compile, official same-object replay, 和 full imported audit before any new theorem is accepted. Original failure evidence remains unchanged.
