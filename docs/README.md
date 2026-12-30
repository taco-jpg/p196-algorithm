# Research documentation

Start with the [research guide](RESEARCH_GUIDE.md) and [current state](CURRENT_STATE.md). The guide explains the mathematical routes; the checkpoint identifies established statements and exact outstanding obligations.

| Question | Canonical destination |
| --- | --- |
| What are the major research results and their limits? | [Detailed results matrix](RESEARCH_RESULTS.md) |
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

The [topic archive](history/README.md) preserves the earlier search ledger, carry equations, return specifications, dependency graph and literature notes. Its [migration guide](history/README.md#find-a-renamed-source) explains how an old citation resolves to the current paper. Dates and predicates in these records describe the original searches. See the [current checkpoint](CURRENT_STATE.md) for present obligations.

Former issue-room and contributor rules are preserved in the [historical instruction archive](history/AGENTS_2026-10-29.md); current maintenance rules are in [AGENTS.md](../AGENTS.md).
