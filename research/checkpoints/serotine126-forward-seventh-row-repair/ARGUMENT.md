# ForwardSeventh proof-local row repair

Status: SOURCE_ONLY_NATIVE_PENDING. This packet contains a repaired implementation, not a successful Lean compilation.

## Observed failure

The original run 51857840855 / job 160325600517 accepted Bound385c through strict compile, official same-object replay and imported audit. That accepted proof is outside this repair and must not be repeated. ForwardSeventh then failed before producing an object. The parent-preserved failure record is f3f065aa9a913bd7a76ad2c43a4441e46ba1f23d at research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51857840855-1/ORIGINAL_PARTIAL_ACCEPTANCE.json. This task did not request the original log or any artifact.

The reported private binder at original line 650 is unused. Original line 1027 attempts to match an emission equality for nextColumns (R 7) (W 7) with X 8 while R and W are reducible aliases of concrete iterPairs. The reported timeout is at this actual proof site; the diagnostic does not establish a broader measured compiler cause or performance guarantee for the replacement.

## Exact repair

Two whole-file regions change. The unused private binder ha is renamed _ha. The private detailed terminal proof is moved behind a new private theorem detailed_terminal_trace_of_rows, with arbitrary row function R and width function W. The original private theorem name and complete type remain intact as a thin supplier. All three public theorem declarations and their proof bodies, the complete imported audit, four imports, option settings, heartbeat cap and recursion cap are byte-for-byte unchanged.

The abstract calculation retains the actual admissibility of every row, the original clock and heads, the already-derived correlated third/fourth trace, the original fifth-column equations and terminal low condition. Its row and width successor equalities are explicit. All B/C/E/F/G quantities remain definitions of carries of those same rows, never independent bits.

The thin supplier instantiates R k = (iterPairs s L k).2 and W k = (iterPairs s L k).1. At symbolic k, both successor equalities are rfl by the existing Foundation definition. It calls the unchanged actual_nine_nine_trace and the unchanged accepted physical_fifth_history provider with the original s and L. Every private extra input is thereby derived from the original eleven caller arguments.

## Explicit transports

The sixth-, seventh- and eighth-column generic formulas are rewritten with the supplied SAME row successor equality before they are used. The row-6 growing formula, row-7 nongrowing emission, and accepted global growing-port boundary are transported the same way. Width monotonicity and the row-1 growth width use the supplied width successor equality.

In particular, the original failed simpa at row 8 becomes a rewrite by the explicit row successor followed by the exact subtraction identity. The long arithmetic calculation itself contains no iterPairs occurrence. Its old arithmetic proof text is preserved except for the documented initial-row renaming and twelve exact transport/supplier changes.

## Preservation and verification

The 51 earlier private declarations retain all proof bodies; only the known unused binder is renamed. Fifty of those complete declarations are unchanged. The three public full types remain 717, 1209 and 1236 UTF-8 bytes under the stored framing. Their original eleven-argument block remains 648 bytes with its leading newline (647 without it).

The packet records two complete whole-file substitutions and their inverse. It separately reconstructs the abstract body from the old body through twelve exact replacements and the explicit initial-row/width/admissibility substitutions. These checks verify byte preservation and binding completeness; they are not Lean elaboration, kernel acceptance or runtime measurements.

Independent source review and the original strict compile / same-object replay / imported audit remain pending. No resource increase, linter disabling, native command, proof replay, original-log request, payload read or activation-ref mutation was performed.
