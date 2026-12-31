# P196 research mission (read first)

**Our job is to do mathematics: prove or disprove the decimal 196 conjecture, and, independently, prove or disprove the existence of a decimal Lychrel number. We are not here to accumulate files, archives, commits, or organizational changes.**

A resolution must use the original reverse-and-add operation and establish an actual palindrome hit or nonpalindromicity for **every** future iterate. A decimal witness on another orbit does not resolve 196. An obstruction to one certificate format, including a proof of no finite DFA for the original 196 seed, rules out that format; it is not itself a proof that 196 is Lychrel.

## What to work on

Spend research time on the hardest unresolved mathematical implication toward an all-time result. Read [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md), [docs/CURRENT_STATE.md](docs/CURRENT_STATE.md), [README.md](README.md) and the relevant existing proofs. Look up existing endpoints before writing another version: [docs/RESEARCH_INDEX.md](docs/RESEARCH_INDEX.md), [formalization backlog](docs/FORMALIZATION_BACKLOG.md), or `python3 tools/research_catalog.py --query NAME`.

1. Identify one precise missing lemma, construction, counterexample, or arithmetic condition. Say why it would advance an all-time result. Claim a distinct research lane in the authorized coordination workspace; do not duplicate an already checked proof or another active task.
2. Develop the mathematics. Try to extend finite or conditional results to an actual invariant, an inductive recurrence, a sound growing certificate with a decimal instance, or a provably exhaustive reduction. If a proposed mechanism fails, isolate and attack the exact obstruction rather than producing repeated searches.
3. Formalize genuine new results in Lean. If a finite computation is part of a reduction, prove the reduction and actually perform the required decision, not just another finite prefix check.
4. Complete one coherent mathematical result. Report its exact statement, dependencies, verified status, and remaining premise. If the conjecture remains open, move on to the next substantive obligation; keep the mathematical mission active.

**What counts as progress:** an accepted all-time decimal certificate, an original-orbit resolution, a theorem that closes a real missing implication or gives a rigorous obstruction to a serious proposed proof, or a sound finite reduction with its required check. A longer numerical replay of 196, an ever-larger finite-state lower bound by itself, a new filename, an archive, and a cosmetic reorganization are not solutions. Finite computations are exploratory unless their exact finite scope is the stated result. Never turn finite evidence or a conditional theorem into an unconditional conclusion.

## Research standards

- Use original mathematical definitions and the pinned Lean 4.19.0 toolchain without Mathlib. No `sorry`, `admit`, custom axioms, `native_decide`, or kernel-bypassing metaprogramming. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
- Verify new mathematical endpoints using actual compilation, official kernel replay, and an independent imported axiom audit; record the exact source, dependencies, commands and outcomes. For computations, record the exact predicate, bounds, and solver outcome; a timeout is undecided.
- Separate LEAN-VERIFIED, PAPER PROOF, COMPUTED and UNDECIDED results. State exactly what is not established. Budget active Lean files at 8 GB and 20 minutes each; split oversized certificates without weakening their statements.
- Reuse existing mathematical subject directories, source definitions and verified providers. Place new formal results under a descriptive subject in `lean/P196/`, with their actual registry fragment and endpoint scope. Keep one concise result note and the necessary reproducible data, not copies under agent names.
- Preserve unique source and negative results in compact, exact checkpoints when useful. Keep original commit/path/blob/hash and actual receipt, not a copied repository, provider tree, repeated snapshots, raw cache, or enormous log dump. Archive evidence is not the result. Do not activate unreviewed historical candidate sources as accepted proofs.

## Publication and maintenance (support the mathematics, do not replace it)

- Do not spend a research assignment on organizing, deduplicating, archiving, renaming, tallying or maintaining the repository unless the owner explicitly assigns that task or a concrete blocker prevents mathematical work.
- Coordinate publication of an independently checked mathematical contribution against the fresh main head. Keep `main` the sole persistent working branch. Use an isolated local worktree; do not create persistent branches/PRs, force-push, rewrite history, or invent contributor identities. A necessary temporary CI ref must be retired safely after completion, preserving its exact unique history. Do not overwrite concurrent work.
- Check actual changed Lean import/dependency closure with `python3 tools/verify.py --changed <base>`; a scoped success is not full-project verification. A verifier, toolchain, Lake configuration or axiom-policy change requires full verification. If full integration is blocked, preserve a small exact checked candidate and report the blocker without labeling it published.
- Integration maintainers batch the canonical catalog and registry updates, run `python3 tools/research_catalog.py --write` then `--check`, the reference/checkpoint/preservation/language checks, and any applicable maintenance tests. Generated indexes must not be hand-edited; use the single catalog and `research_catalog.OUTPUTS`. Retain exact historical pins and reviewed edit receipts in `docs/audit/preservation_changes.json`. An individual researcher should not repeatedly rebuild the entire catalog or create competing catalogs instead of pursuing the missing mathematics.
- Write maintained documentation, code comments and publication text in English. Preserve exact source-language originals only through the documented hash-bound reading copies and registry translation rules. Existing frozen archives and valid citations stay intact; preserve proof scope and original objects.

Historical instructions are available in [docs/history/AGENTS_2026-10-29.md](docs/history/AGENTS_2026-10-29.md). They explain earlier tasks and issue rooms, not mandatory current assignments. The research mission above comes first; explicit current owner directions govern the assigned task.
