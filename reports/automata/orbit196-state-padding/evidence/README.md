# Current formalization map for language-preserving DFA padding

The [canonical module](../../../../lean/P196/FoldedDFAMonitor/DFAStatePadding.lean) and [registry contract](../../../../lean/registry.d/Actual196DFAStatePadding.json) own ten endpoints in `Agent104.DFASafety.DFAStatePadding`. The [original source-bound receipt](verification.json) at `5edea033ad98afa524aae8eb06ec28d995153e7c` passed one selected module, one fresh official replay and all ten endpoint audits. The [publication summary](canonical_publication_summary.json) records run `51607884724`; whole current coverage is bound separately in [the verification record](../../../../docs/VERIFICATION.md#current-active-verification).

| Endpoint family | Exact scope |
| --- | --- |
| `run_pad`, `accepts_pad` | For an original `DFA N` and `N ≤ K`, preserve runs from any embedded old state and acceptance of every full `Word`. Pair symbols range over all `Nat`; centers range over all `Option Nat`. |
| `closed_pad`, `safe_pad` | Transfer the original `Closed` and `Safe` predicates through full-language equivalence, retaining their original admissibility conditions. |
| `added_state_step`, `added_state_final` | Every added state with value at least `N` is a rejecting self-loop for all pair symbols and optional centers. |
| `exists_padding` | Given `Closed`, `Safe` and acceptance of the exact seed `([7], some 18)`, construct an equivalent `DFA K` with those same properties. |
| `no_smaller_of_no_exact`, `bound_of_no_exact` | An explicit refutation of every target-size `DFA K` with closure, safety and seed acceptance excludes each `N ≤ K` and gives `K < N`. |
| `twenty_three_of_no_dfa22` | Gives `23 ≤ N` only under the explicit refutation premise for every original 22-state invariant. This packet does not prove that premise. |

The existing [finite-prefix Core](../../../../lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Core.lean) supplies the original model. The zero start and original transition/final behavior are retained. Increasing the counted state set is a different construction from same-size state renaming or a bounded-alphabet Boolean encoding. No unconditional 23-state lower bound, exact-size refutation, selected invariant or P196 verdict is supplied.

## Preserved metadata failure

The [failed preflight](failed_preflight_0001/incident.json) and [complete original log](failed_preflight_0001/job.log) record run `51606891376` / job `159509143796`. It stopped before Lean: four source-byte fields contained the UTF16-unit count 4,563 instead of the exact UTF8 byte count 4,689. [The independent repair review](failed_preflight_0001/independent_review.json) records the four corrected counts and derived source-manifest hash. The mathematical source, registry, workflow and audit policy did not change. The [old source manifest](failed_preflight_0001/source_manifest.json.txt) and [old publication manifest](failed_preflight_0001/publication_manifest.json.txt) remain exact historical evidence.

## Original publication text

# Language-preserving DFA padding

Status: canonical compilation, complete source-bound kernel checking, and all ten owned endpoint axiom audits passed. The exact-size refutation premises remain explicit. P196 remains unresolved.

The original folded DFA can be enlarged from N counted states to K counted states whenever N ≤ K. The initial state stays zero; each existing transition and final flag is retained. Every added state is a rejecting self-loop state. The accepted language is preserved for every full Word, including arbitrary Nat pair symbols and every optional center.

The original Closed, Safe and actual196 seed-acceptance predicates transfer through this full-language equivalence. The state-bound corollaries require an explicit refutation at the exact target size. In particular, twenty_three_of_no_dfa22 retains a proof excluding every original 22-state invariant as a hypothesis. This packet does not assert that hypothesis or resolve P196.

The ten exported endpoints cover run/acceptance preservation, original closure/safety, the behavior of added states, existence of an equivalent padded machine, and the conditional size consequences. The existing finite-prefix Core supplies the original definitions; no transition model or finite distinction is redefined.

The canonical changed-source gate requires one exact source build, complete official kernel checking and ten endpoint axiom audits, with the unchanged verifier and repository audits. Source review alone is not Lean verification.
