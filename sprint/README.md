# Historical sprint research, by mathematical problem

These seven retained October 2026 research bundles contain their original reports, scripts and small data. Original folder names remain immutable research locators: several reproduction commands, tracked result tables and independent proof records bind their exact paths. The descriptive links below group the mathematics for reading without renaming or changing any frozen run evidence.

## Prefix abstraction and reachability

| Mathematical question | Original report and reproduction | Registered Lean result |
| --- | --- | --- |
| Forward abstraction from the actual orbit of 196; the width-8 core is one strongly connected component | [Forward orbit abstraction](agent-01/REPORT.md); [run script](agent-01/run_all.sh); [recovered SCC log](agent-01/results/L8scc.log) | `Sprint01ForwardWalk` |
| Forward invariant census through width 9; width-8 prefix exclusions | [Forward invariant census](../research/prefixes/forward-invariant-census/REPORT.md); [run script](../research/prefixes/forward-invariant-census/run.sh) | `SprintAgent02` |
| Limit of enriched state; 196's prefix state lies on a cycle | [Enriched forward state](agent-03/REPORT.md); [run script](agent-03/run_all.sh) | `SprintAgent03` |
| Anatomy of prefix-abstraction cycles | [Prefix cycle structure](agent-04/REPORT.md); [run script](agent-04/run_all.sh) | `SprintAgent04` |

## Delay witnesses and certificate limits

| Mathematical question | Original report and reproduction | Registered Lean result |
| --- | --- | --- |
| Delay witnesses: lower bounds for every prefix certificate | [Delay-witness bounds](agent-05/REPORT.md); [run script](agent-05/run_all.sh) | `Sprint.Agent05` |

## Independent reviews and verification

| Mathematical question | Original report and reproduction | Registered Lean result |
| --- | --- | --- |
| Review of eleven earlier results and their statement fidelity | [Independent statement review](agent-19/REPORT.md); [bound comparison](agent-19/compare_bounds.py) | `SprintAgent19` |
| Independent review of the prefix-exclusion chain and CertificateToLychrel | [Certificate-chain review](agent-20/REPORT.md); [rank recomputation](agent-20/scripts/recompute_ranks.py) | `SprintAgent20` |

The original publication was via pull requests 261–265, 267 and 287, merged on 2026-10-24. Their Lean files and exact statements are recorded in the [maintained research index](../docs/RESEARCH_INDEX.md) and the [legacy results narrative](../docs/history/research/legacy-results.md). For the current status of every four-digit prefix, use [the consolidated prefix table](../calculation/prefix4_status.csv), which supersedes per-bundle prefix tables here.

Several original logs, run summaries and the historical red-team reproducer were removed on 2026-10-25. The reports still cite them; the original paths remain recoverable in Git history before that date. The organization audit subsequently restored the [original width-8 SCC log](agent-01/results/L8scc.log) byte-for-byte. The [recovery provenance](../docs/audit/missing_evidence_history.json) identifies the source blob. Restoring this artifact did not rerun or strengthen the original computation.

Each report distinguishes Lean statements from bounded computed observations, historical diagnostics and open questions. The navigation change does not supply a new result or a decision of decimal 196.
