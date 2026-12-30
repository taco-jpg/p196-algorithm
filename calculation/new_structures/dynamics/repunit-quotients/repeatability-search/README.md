# X07 renewal search checkpoint — 2026-12-21

**COMPUTED. Decimal Lychrel certificate: none.**

The complete [report](../../../../../reports/dynamics/repunit-quotients/repeatability-searches-2026-12-21.md) records the
new search predicates, outcomes, prior-work exclusions and remaining proof gap.
Completed cases are preserved for reuse; timeout cases remain unresolved.

| Directory | Contents |
| --- | --- |
| [research_synthesis](research_synthesis/results.json) | Nine linked-size return models; four scoped UNSAT outcomes and five timeouts; existing binary positive controls |
| [research_ancestry](research_ancestry/results.json) | Five-pair ancestry filter; three two-phase models with two scoped UNSAT outcomes and one timeout |
| [research_relay](research_relay/results.json) | 2,592 two-counter source descriptions; no accepted growing cycle within 80 symbolic additions |
| [research_quotient](research_quotient/results.json) | Primitive-block scalar-cycle discovery scan; no candidate within the recorded bounds |

`checkpoint.json` records research lineage and prior attempts skipped.
`publication_manifest.json` records the published file hashes.
The ancestry membership data is gzip-compressed; its checker accepts the
compressed file directly. Compiled executables and Python bytecode are omitted.

Dependencies: Python 3, a C++17 compiler and Z3 (recorded solver version 5.5.0).
The synthesis encoders are documented for the tested bases 2 and 10.
The relay imports the existing repository arithmetic engine and repair records;
the dependency hashes are recorded in its results file. Run reproduction
commands from the corresponding directory. The relay detects the repository
automatically, with `--repo` and `P196_REPO_ROOT` overrides available.

No Lean source is added. No full all-parameter decimal return is asserted.
