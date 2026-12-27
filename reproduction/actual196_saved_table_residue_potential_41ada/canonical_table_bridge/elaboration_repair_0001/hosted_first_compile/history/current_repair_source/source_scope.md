# Canonical table bridge: three-site elaboration repair 1

This is an uncompiled source repair of the exact 13,142-byte source used by
run 52132670072, job 161202952564, attempt 1. That original and its decoder
are permanently closed. The actual compiler returned 1 after 2.823276996
seconds; no target object or official verification was produced.

The source changes three proof bodies only:

1. `word_middle` uses the direct `simp` proof suggested by the actual Lean
   unnecessary-simpa diagnostic. Fatal warnings remain enabled.
2. `word_fold` unfolds the target and explicitly rewrites its half-width and
   center before applying the existing pair equality. This directly changes
   the dependent `Fin (width / 2)` index to the proved pair-list length.
3. `completed_path_mod9_canonical` proves the needed optional-append sum
   equality locally by list induction. Its base case exposes the empty
   append/sum, explicitly rewrites `Nat.zero_add`, and then reuses
   `option_sum_getD`; its successor case uses `List.cons_append`,
   `List.sum_cons`, and `Nat.add_assoc`. It then applies the existing saved
   residue theorem unchanged. The unavailable `List.sum_append` name is
   removed.

All 20 declaration headers, all definitions, the sole import, optional
center values, table mapping, and four endpoint statements/print commands
are byte-identical. No global declaration or assumption is added. The
saved 872-edge and 251-terminal residue checks are not recomputed, and the
14 accepted source/object dependency pairs remain unchanged.

The desired statement is still that a completed literal saved-table path
from initial state 0 or 1 derives canonical readiness and the exact
`Core.stepWord` output, with the optional terminal extra appended once and
the optional center preserved. The residue consequence reuses the same
completed path. This source does not establish an invariant witness or a
P196 result.

The repair remains UNCOMPILED. Source inspection does not establish that
the new proof terms elaborate. Root must independently review this delta
and authorize a distinct changed-source attempt. Proposed limits remain
120 seconds for compilation, 120 seconds for same-object kernel checking,
60 seconds for a fresh four-endpoint audit, 8 GiB, one Lean thread, stack
262144, and fatal warnings. No accepted import may be recompiled.

The first three-site draft at `bb48180ddd26f3d00eb79523515c95eb67c6fb5e`
is preserved. Root's source-only nil-base finding and this one-site refinement
are retained in `history/`; no compiler was invoked for either draft.
