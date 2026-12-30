# Prefix research from the October sprint

The studies below are organized by mathematical subject. Each package retains its report
(`REPORT.md`), reproduction scripts and small data from the original Claude sprint
(pull requests #261–#265, #267, #287, merged on 2026-10-24). Original agent numbers remain
attribution, rather than directory names.

The registered Lean results are listed in the [canonical research index](../../docs/RESEARCH_INDEX.md)
and the [legacy results table](../../docs/history/research/legacy-results.md). The reports retain
their original result statements, finite bounds, evidence labels, measured timings and unsuccessful
attempts. Reproduction paths point to the current packages. Reorganization does not rerun a
computation or supply a new Lean verification result.

| Mathematical subject and package | Original sprint attribution | Registered result |
| --- | --- | --- |
| [Forward reachability and recurrent cores](forward-core/REPORT.md) | Agent 01 | `Sprint01ForwardWalk` |
| [Forward-invariant census and finite prefix exclusions](forward-invariant-census/REPORT.md) | Agent 02 | `SprintAgent02` |
| [Limits of enriched forward states](enriched-state-limits/REPORT.md) | Agent 03 | `SprintAgent03` |
| [Cycle anatomy and finite orbit realizations](cycle-anatomy/REPORT.md) | Agent 04 | `SprintAgent04` |
| [Palindrome-delay witnesses and certificate lower bounds](delay-witnesses/REPORT.md) | Agent 05 | `Sprint.Agent05` |
| [Statement fidelity and ancestry-bound review](statement-fidelity/REPORT.md) | Agent 19 | `SprintAgent19` |
| [Prefix-exclusion and certificate-chain audit](../certificates/prefix-chain-audit/REPORT.md) | Agent 20 | `SprintAgent20` |

For the recorded status of every four-digit prefix, use the
[combined prefix table](../../calculation/prefixes/decimal196/four-digit/status.csv), which supersedes the individual
sprint prefix tables. Consult the [current research state](../../docs/CURRENT_STATE.md) for the
scope of the latest accepted results. Historical pre-merge registration notes in the reports
describe their original submissions; the current registry and research index supply the
active endpoint contracts.

## Retained and missing evidence

Run logs, `RUNS.md`, `analysis_output.txt`, `run_summaries.txt`, `graph_out.txt` and the red-team
reproducer `repro/SkipKernelTC.lean` were removed on 2026-10-25 under the repository's former
rule against logs and probe files. Reports retain the historical references. Missing artifacts
are not current reproduction inputs; the reorganization does not reconstruct them. The
kernel-bypass technique described by the original audit is rejected by the current
[verifier](../../tools/verify.py), which applies its source rules and official checker.

The organization audit restored the cited
[Agent 01 width-8 SCC log](forward-core/results/L8scc.log) with its original bytes from the
pre-cleanup Git revision. [Recovery provenance](../../docs/audit/missing_evidence_history.json)
identifies its source blob. Other deleted artifacts remain historical references. Restoring
this log does not rerun or strengthen the original result.
