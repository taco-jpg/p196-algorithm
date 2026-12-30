# P196 research and contribution guide

The current entry points are [README.md](README.md), [docs/CURRENT_STATE.md](docs/CURRENT_STATE.md), [docs/RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md), and [docs/FORMALIZATION_BACKLOG.md](docs/FORMALIZATION_BACKLOG.md). Older coordination and mission text is retained in the [historical instruction archive](docs/history/AGENTS_2026-10-29.md). It must not override an explicit owner request to maintain shared documentation, organize the repository or correct stale checkpoints.

## Mission and first five minutes

The research goal is to prove or disprove the original decimal 196 conjecture, or establish a decimal Lychrel witness with an exact soundness bridge. Prefer actual mathematics over routine repository reorganization unless an owner explicitly sets a maintenance task. The two goals are distinct; a witness for another seed does not prove anything about the orbit of 196.

1. Record the exact starting commit (`git rev-parse HEAD`), read [the front page](README.md) and [open problems](OPEN_PROBLEMS.md), then choose one precise unresolved implication. Consult [CURRENT_STATE](docs/CURRENT_STATE.md) for the actual hypotheses and [RESEARCH_RESULTS](docs/RESEARCH_RESULTS.md) for the detailed family matrix.
2. Search before writing. `python3 tools/research_catalog.py --query NAME` locates existing canonical modules, contracts, endpoint declarations and former-path mappings. Use [the endpoint index](docs/RESEARCH_INDEX.md), [Lean guide](lean/README.md), [computation index](docs/COMPUTATION_INDEX.md) and [formalization backlog](docs/FORMALIZATION_BACKLOG.md). Use the current mathematical topic paths, not legacy agent names or copied historical paths.
3. Claim a distinct obligation in the existing research room or authorized Serotine workspace, if available. Identify the required theorem or counterexample, its premises, and what is already verified. Reuse exact existing definitions and providers; do not start a duplicate project, rename code for its own sake, or reprove a theorem under another name.
4. Work in an isolated local directory or worktree. Keep inputs small and fetch the relevant dependency closure; reuse exact matching checked provider objects if available. Check new modules with pinned Lean 4.19.0, original definitions, the official kernel checker and a separate imported axiom audit. Keep mathematical experiments separate from proofs.
5. At a meaningful milestone, deliver a compact source packet: descriptive subject path, exact commit and source/object hashes, original predicates and scope, actual commands with exit statuses, checked endpoint names and axiom sets, plus one concise result/obstruction note. Record any remaining premise or failure honestly. Do not claim a theorem merely because a solver returned a finite result, timeout, or candidate.

## Where new material belongs

- Active Lean belongs under the existing mathematical family in `lean/P196/`; use descriptive subtopics and meaningful module names. The registry declares roots, scope and endpoints. Do not create agent-number or arbitrary sprint directories for new active mathematics.
- Put a concise theorem/result in the corresponding subject under [results](results/); put detailed arguments/reproduction context under the matching [reports](reports/) or [calculation](calculation/) family. One canonical result, with links rather than copies.
- Preserve exact failed and unfinished variants in Git ancestry or one compact [checkpoint](docs/CHECKPOINTS.md), not multiple duplicated trees. Keep a small manifest of source commit/path/blob/SHA-256, checker version, commands and run disposition. A failure is not an accepted proof. Do not publish entire provider checkouts, build caches, uninvoked control copies, repeated snapshot trees, or large per-run artifacts merely to prove work was done.
- Do not create persistent research branches or routine PR proliferation. Coordinate changed source/registry and generated outputs with the current main integration; publish only the permitted, verified scope. A timestamp or agent identifier is provenance, not a mathematical folder taxonomy.

## Maintaining the catalog

- Reuse existing formalizations and statement-level paper audits. A new filename is not a new result.
- Preserve stable Lean module paths and the existing registry-fragment structure. Do not move proofs merely to rename their folders.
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

The [instruction archive](docs/history/AGENTS_2026-10-29.md) preserves former mission statements, issue-room procedures, task ownership and restrictions on shared documents. Follow the current guidance above for maintenance, and the user's explicit task and publication authorization.
