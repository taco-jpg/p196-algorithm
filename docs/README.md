# Research documentation

Start with the [research guide](RESEARCH_GUIDE.md) and [current state](CURRENT_STATE.md). The guide explains the mathematical routes; the checkpoint identifies established statements and exact outstanding obligations.

| Question | Canonical destination |
| --- | --- |
| Which formal results exist? | [Research index](RESEARCH_INDEX.md) and [registered drafts](DRAFT_INDEX.md) |
| Which claims need formalization or comparison? | [Formalization backlog](FORMALIZATION_BACKLOG.md) |
| Where is a file or its owning project? | [File inventory](FILE_INDEX.md) |
| Which reports explain a reproduction folder? | [Computation and sprint index](COMPUTATION_INDEX.md) |
| What was actually verified? | [Verification evidence](VERIFICATION.md) |
| What is inside a frozen release? | [Archive contents](ARCHIVE_CONTENTS.md) |
| Where is older research preserved? | [Archive history](../ARCHIVE.md) |
| How is the catalog maintained? | [Maintenance guide](MAINTENANCE.md) |
| What did the organizational audit actually change and check? | [Integration and audit record](audit/ORGANIZATION_2026-12-23.md) |
| Are all original files and edits accounted for? | [Preservation record](PRESERVATION.md) |
| Do the checkpoint data and reproduction manifests agree? | [Checkpoint audit](CHECKPOINTS.md) |

Generated catalogs use the actual repository and existing registries. Update the source, then run `python3 tools/research_catalog.py --write`; do not hand-edit generated indexes. Run `python3 tools/check_references.py --check` for local links and heading references, `python3 tools/audit_checkpoints.py --check` for structured research evidence, and `python3 tools/audit_preservation.py --check` for the original-source provenance gate. Detailed audit receipts live in `docs/audit/`; they support these entry pages rather than create another research catalog.

## Historical coordination records

`FOCUS_SWARM.md`, `MORNING_REPORT_T.md`, `GAP_MAP.md`, `LEMMA_GRAPH.md`, `EPOCH_INVARIANTS.md`, `CERT_SPEC_Q01.md` and `CELL_LEDGER.md` preserve earlier models, task ownership and search predicates. Their dates and assumptions help avoid repeated work. They do not override the current checkpoint. A completed ledger cell remains meaningful only for its exact recorded predicate.

Former issue-room and contributor rules are preserved in the [historical instruction archive](history/AGENTS_2026-10-29.md); current maintenance rules are in [AGENTS.md](../AGENTS.md).
