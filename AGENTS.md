# Repository organization and current navigation (2026-12-23)

The current entry points are [README.md](README.md), [docs/CURRENT_STATE.md](docs/CURRENT_STATE.md), [docs/RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md), and [docs/FORMALIZATION_BACKLOG.md](docs/FORMALIZATION_BACKLOG.md). Older coordination and mission text is retained in the [historical instruction archive](docs/history/coordination/AGENTS_2026-10-29.md). It must not override an explicit owner request to maintain shared documentation, organize the repository or correct stale checkpoints.

## Maintaining the catalog

- Reuse existing formalizations and statement-level paper audits. A new filename is not a new result.
- Use the established mathematical subject directories for new canonical Lean modules, registry fragments, reports, results, computations and research packages. Paths must describe mathematical content; author, agent and session identifiers belong in provenance metadata. Preserve stable module paths once organized, and keep public theorem names and project keys unchanged.
- Keep frozen historical packages byte-identical, including their internal paths. Subject-based outer locations must retain exact original path and blob bindings.
- Do not reintroduce old active author/session roots, including `lean/P196/Agent*`, [lean/P196/Drafts/](lean/README.md), [lean/P196/Sprint/](lean/README.md), root [sprint/](docs/RESEARCH_GUIDE.md#15-computational-artifacts-and-reproducibility), or author-named checkpoint packages. Enforce the current layout through the existing maintenance and preservation gates; explicitly preserved historical interiors retain their original structure.
- Record exact mathematical scope, endpoint correspondence, computational limits and remaining obligations. Never infer whole-paper coverage from a matching name.
- After adding or editing repository material, run `python3 tools/research_catalog.py --write` and `python3 tools/research_catalog.py --check`. Generated indexes must not be edited by hand.
- Keep one canonical catalog and backlog. Reuse `tools/research_catalog.py` and the existing statement-level source audits instead of creating a competing index or silently treating a whole report as formalized.
- Publication workflows must reuse `research_catalog.OUTPUTS` for generated-file staging and conflict allowlists. Preserve explicit noncatalog source/report staging and the existing canonical verification gates; do not maintain copied output lists.
- Run `python3 tools/check_references.py --check`, `python3 tools/audit_checkpoints.py --check` and `python3 tools/audit_preservation.py --check`. A legitimate edit to an original file also needs its exact reviewed hash and explanation in `docs/audit/preservation_changes.json`; never refresh an unexplained hash only to silence the check.
- Run `python3 tools/verify.py --changed <base>` before publishing a source change; full verification remains `python3 tools/verify.py`. A success explicitly labeled **changed-only** is not a full-build success; verification-input changes force the full gate.
- Preserve unique unsuccessful research. Exact duplicate prose may become a redirect to its canonical source, with the original Git provenance retained. Frozen archives and historical tags stay intact.
- Distinguish active-source verification from offline release archives and old tag contents. Report incomplete build/replay outcomes explicitly.
- Publish authorized changes directly to `main`, without force-pushing or rewriting history. Reconcile concurrent commits before publishing.

## Active proof and contribution rules

- Use the pinned Lean 4.19.0 toolchain without Mathlib. No `sorry`, `admit`, custom axioms, `native_decide`, or kernel-bypassing metaprogramming. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
- The active contribution budget is 8 GB and 20 minutes per Lean file. Split oversized certificates while preserving their exact statements. Historical archive measurements are a separate verification universe.
- Every computation needs its exact predicate, finite bounds, solver outcome and reproduction command. A timeout remains undecided. Preserve original data paths that support reproduction.
- Changes to the verifier, toolchain, Lake configuration or axiom policy require full verification. Deleted or renamed modules must include surviving importers in their affected closure.
- Run the repository-maintenance tests before publishing tool changes. The workflow runs the same tests.

## Single persistent branch

- Keep `main` as the sole persistent remote working branch. Reuse existing source paths and the canonical catalog.
- Use local worktrees for isolated work. A temporary remote branch must serve a concrete PR or CI requirement; reconcile its unique work into `main` and retire the ref after its publishing jobs finish.
- Preserve failed or unreviewed variants through immutable Git ancestry and an exact ref receipt. Do not activate historical candidate modules merely to retire a branch.
- Before retiring a ref, verify its exact current tip is reachable from `main`. Use an explicit expected-SHA lease; if the tip advanced, preserve the newer work first. Preserve archive tags.

## Documentation language

- Write maintained documentation, generated pages, new code comments/docstrings, and publication text in English. Conversational vocabulary preferences do not apply to repository deliverables.
- Run `python3 tools/check_documentation_language.py --check` before publishing documentation. Correct generator inputs as well as their generated pages.
- Preserve exact historical evidence. A frozen document may retain its original bytes only with an individually checked SHA-256 and a fully English reading copy in `docs/audit/documentation_language_exceptions.json`.
- Registry prose translations belong in `docs/registry_english.json`, bound to the exact original text. The catalog applies them for display while verification inputs and all theorem contracts remain unchanged.

## Historical coordination

The [instruction archive](docs/history/coordination/AGENTS_2026-10-29.md) preserves former mission statements, issue-room procedures, task ownership and restrictions on shared documents. Follow the current guidance above for maintenance, and the user's explicit task and publication authorization.
