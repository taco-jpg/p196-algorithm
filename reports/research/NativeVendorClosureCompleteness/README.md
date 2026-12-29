# Native vendor closure witness completeness

Status: canonical compilation, complete source-bound kernel checks, and all nine owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

The native state enumeration has INIT plus44 regular states. Its INIT view contains both canonical initial states; each regular view is a singleton. The no-overflow delay0 becomes the canonical signed sentinel-1. Slot0 is E and slot(v+1) is C_v, represented by canonical coefficient2v.

Finite kernel checks establish the native row correspondence and the original458 active source/letter pairs,872 arcs,46 short finishes and205 long finishes. The already proved canonical Horn witness is then interpreted as native Rc and X predicates, preserving every input-link, edge-link and terminal clause family.

The exact recorded SAT variable identifiers, finite DIMACS instance and native proof remain separate obligations. No solver is run by this gate, and P196 remains unresolved.

## Exact registered scope

The [registry](../../../lean/registry.d/NativeVendorClosureCompleteness.json) maps nine endpoints to [NativeVendorRows.lean](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorRows.lean) and [NativeVendorWitness.lean](../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeVendorWitness.lean). The [original receipt](verification.json) records two selected modules, two fresh official replays, zero accepted-unchanged keys and nine endpoint audits at source `94fdb0bb7d964404f78698f1a36d32187fbef5c6`, changed against `696a4dd23f2105cf35316b542ea4966293a0efa6`.

| Module | Registered endpoints in `Agent104.DFASafety.NativeVendor` |
| --- | --- |
| NativeVendorRows | `native_views_mem`, `native_step_rows_sound`, `native_finish_rows_sound`, `native_table_counts` |
| NativeVendorWitness | `native_start`, `native_input_link`, `native_edge_link`, `native_terminal_link`, `closed_native_closure_witness` |

The finite checks quantify over 45 states, 19 input letters and 11 terminal slots. Row soundness is native-to-canonical; a converse enumeration theorem is not asserted. The absent center is distinct from a zero center. The native `Rc` predicate requires the canonical relation at every source view, including both INIT branches. `X` records an actual original DFA transition predecessor. A canonical Horn witness satisfies the native initial, input, edge and terminal rows.

For arbitrary original `DFA N`, the final theorem assumes only `Closed M` and supplies propositional `rc` and `x` satisfying `NativeClosureRows M rc x`. No `Safe`, seed-acceptance or fixed-state-count premise is required. This forward semantic implication supplies neither numerical CNF identifiers nor Boolean reification of the native predicates, encoder equivalence, solver-certificate transfer, a native refutation, an actual closed/safe seed-accepting invariant or an unconditional state-count bound. Later packets must be assessed separately. Current whole-tree evidence is in [VERIFICATION](../../../docs/VERIFICATION.md#current-active-verification).

## Preserved failed attempts

[Attempt 1](failed_attempt_0001/record.json) preserves the [failed row source](failed_attempt_0001/NativeVendorRows.source.txt), [failed gate log](failed_attempt_0001/verification.log) and [isolated diagnostics](failed_attempt_0001/isolated_diagnostics.log). Adding only `unfold StepSound` and `unfold FinishSound` before unchanged `decide +kernel` checks reproduces the active source exactly.

[Attempt 2](failed_attempt_0002/record.json) preserves the [failed witness source](failed_attempt_0002/NativeVendorWitness.source.txt) and [failed gate log](failed_attempt_0002/verification.log). Replacing only initial-state membership destructuring with explicit membership facts and substitution reproduces the active source exactly. Definitions, statements and endpoints are unchanged in both repairs. The old hashes did not complete official replay; their `sorryAx` diagnostics describe failed elaboration, without inheriting acceptance from repaired sources.

## Later native row and checked-clause follow-through

[NativeVendorClosureCompleteness](../NativeVendorClosureCompleteness/README.md) now supplies forward native-row soundness, including both INIT views and the delay/sentinel convention, and `Closed M`-based propositional closure witnesses. [NativeCNFClauseCompleteness](../NativeCNFClauseCompleteness/README.md) supplies a Boolean satisfying assignment for every checked typed rule list under original `Closed M`, `Safe M` and separately proved `FactsSound M f`. Numeric transfer additionally requires exact equality of the **entire** relabelled CNF clause list with those checked rules. These generic forward results do not certify any selected numeric instance, its external sample/prefix facts or a solver refutation. Concrete identifiers, full instance correspondence, invariant existence and P196 remain separate. The earlier canonical components retain their original owners.
