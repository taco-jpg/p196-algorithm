# Research documentation

Start with the [research guide](RESEARCH_GUIDE.md) and [current state](CURRENT_STATE.md). The guide explains the mathematical routes; the checkpoint identifies established statements and exact outstanding obligations.

| Question | Canonical destination |
| --- | --- |
| Which formal results exist? | [Research index](RESEARCH_INDEX.md) and [registered drafts](DRAFT_INDEX.md) |
| Which mathematical or exact-statement obligations remain? | [Authoritative obligation table](OPEN_PROBLEMS.md#authoritative-obligation-table) |
| Which source documents need coverage or comparison? | [Generated document-coverage backlog](FORMALIZATION_BACKLOG.md); unmatched documents are not counts of missing theorems |
| Where is a file or its owning project? | [File inventory](FILE_INDEX.md) |
| Which reports explain a reproduction folder? | [Computation and sprint index](COMPUTATION_INDEX.md) |
| What was actually verified? | [Verification evidence](VERIFICATION.md) |
| What is inside a frozen release? | [Archive contents](ARCHIVE_CONTENTS.md) |
| Where is older research preserved? | [Archive history](archive/README.md) |
| How is the catalog maintained? | [Maintenance guide](MAINTENANCE.md) |
| What did the organizational audit actually change and check? | [Integration and audit record](audit/history/organization/organization-2026-12-23.md) |
| Are all original files and edits accounted for? | [Preservation record](PRESERVATION.md) |
| Do the checkpoint data and reproduction manifests agree? | [Checkpoint audit](CHECKPOINTS.md) |

Generated catalogs use the actual repository and existing registries. Update the source, then run `python3 tools/research_catalog.py --write`; do not hand-edit generated indexes. Run `python3 tools/check_references.py --check` for local links and heading references, `python3 tools/audit_checkpoints.py --check` for structured research evidence, and `python3 tools/audit_preservation.py --check` for the original-source provenance gate. Detailed audit receipts live in `docs/audit/`; they support these entry pages rather than create another research catalog.

## Historical coordination records

Earlier research records are grouped by mathematical subject. Their dates, assumptions, evidence labels and correction history remain intact. They do not override the current checkpoint. A completed ledger cell remains meaningful only for its exact recorded predicate.

| Subject | Historical documents |
| --- | --- |
| Rooted W9/U3 boundary searches | [Search ledger](history/boundaries/rooted-w9-u3/search-ledger-2026-10-29.md), [carry and mass constraints](history/boundaries/rooted-w9-u3/carry-mass-constraints.md), [regeneration checkpoint](history/boundaries/rooted-w9-u3/regeneration-checkpoint-2026-10-29.md), [06:59 UTC checkpoint](history/boundaries/rooted-w9-u3/checkpoint-2026-10-29-0659.md) |
| Conditional certificate specifications | [Literal return, clock and growth](history/certificates/literal-return-clock-and-growth.md), [construction dependencies](history/certificates/decimal-construction-dependencies.md) |
| Decimal research overview | [Historical gap map](history/research/decimal-lychrel-gap-map-2026-10-29.md) |
| Automata and full-band ports | [Literature and tools](history/automata/decimal-full-band-port-tools-2026-10-28.md) |

Former issue-room and contributor rules are preserved in the [historical instruction archive](history/coordination/AGENTS_2026-10-29.md); current maintenance rules are in [AGENTS.md](../AGENTS.md).
