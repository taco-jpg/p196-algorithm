# Current-mask search: accepted refutations and recovery

## Accepted results

Two acceptance receipts bind the new formal sources, dependencies, exact output objects, actual commands, full logs, axiom sets, and registry entries:

- `SPARSE_ACCEPTANCE.json`: four new modules, seventeen endpoints. Three new learned graphs at rounds037–039 are excluded by their six original transition edges, for arbitrary final bits and arbitrary unlisted transitions. Every total state count is covered. The original Boolean certificate checker cannot accept such a completion.
- `IMMEDIATE_ACCEPTANCE.json`: forty-one additional modules, 175 endpoints. Thirty-one earlier learned graphs are excluded using their exact used-edge traces. Eight bounded modules establish only the new original-196 interval95→126, reusing the accepted earlier chain. A further bridge imports the peer's accepted full 337-state literal table and proves that its complete transition graph cannot work under any final assignment.

There are 34 newly learned graph exclusions and 45 new accepted modules in this task. Sparse hypotheses concern only the listed transition triples. The results do not rule out every DFA, prove a new state lower bound, construct a positive invariant, or decide P196.

### Three nontrivial required distinctions

Under the original `Closed`, `Safe`, and literal196 seed hypotheses:

| Actual prefix | Rejected prefix | Center | New native candidate | Forbidden-pattern distance |
| --- | --- | --- | --- | --- |
| `[9,16,7]` | `[3,6,17]` | `none` | round037, 223967 states |12 |
| `[9,16,7]` | `[2,16,10]` | `none` | round038, 227196 states |7 |
| `[10,6,14]` | `[1,18,2]` | `some 14` | round039, 234712 states |11 |

The two runs in each row must end at different DFA states. Each fresh graph instead identifies them through the saved six edges. The alias termination distances were already observed numerically in historical fusion/round3 `long192.hits` and `long289.hits` logs. No matching accepted Lean supplier was found by exact-pair and encoded-word searches, so these finite bad chains were newly formalized while attributing prior numerical provenance. Actual t7/t8 acceptance is imported from `Fusion196.initial_accept`.

## Verification boundary

Every new active module compiled with Lean 4.19.0 and was independently checked by the official existing `lean4checker` executable against identical object bytes. Explicit endpoint types and axiom output were recorded. Only `propext` and `Quot.sound` occur in substantive endpoints. No `sorry`, `admit`, custom axiom, `native_decide`, or kernel-bypassing source occurs. Old accepted dependencies were reused rather than rebuilt.

Native matrix hashes and row extraction are recorded in `sparse_generation.json` and `immediate_sparse_generation.json`. Source rows include full original text and line numbers. The kernel checks the literal extracted constraints and their mathematical consequences. Except for the separately imported full 337-state table, no whole native matrix is claimed to have been checked by Lean. This evidence is not a canonical full-repository `verify.py` success; the parent publication workflow handles repository gates.

## Preserved failed approach and recovery

- `incomplete_full_tables/` retains 31 full-table drafts plus their initial core. They were superseded by stronger sparse-completion statements and are excluded from the active tree.
- `generate_full_tables_superseded.py.txt` preserves the original generator as historical text, preventing accidental overwriting of accepted sparse sources.
- `CurrentMaskRefutationsSparse-attempt1` records failure to launch unavailable `/usr/bin/time`; no Lean process ran.
- `CurrentMaskRefutationsSparse-attempt2` records Lean rejecting unsupported `-M4096`; the unchanged mathematical source compiled in attempt3.
- `CurrentMaskRefutationsOrbit126-attempt1` preserves the monolithic 31-step source and killed137 run, approximately 978508KB peak. Eight segments of at most four new transitions replaced it; the accepted maximum peak was 583092KB.

All failed original sources and logs remain intact. New attempts require fresh labels. The batch runner reuses an accepted result only when exact source and object hashes match, and never overwrites a receipt. Acceptance receipts are the starting points for continuation; do not rerun completed batches merely to recover status.
