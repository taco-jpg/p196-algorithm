> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Exact saved native22 action30101

Status: strict Lean4.19 compilation PASSED for the exact source in132.394seconds. Both printed endpoint axiom inventories are propext/Quot.sound only. Official same-object replay and imported audit are running. No full native22 refutation, stronger DFA lower bound, or P196 decision is claimed.

This packet addresses one previously UNKNOWN local certificate: saved action30101,595 ordered hints,608 variables,14 learned literals. The previous attempt lost its compiler verdict during ENOSPC. That does not establish a logical or resource failure.

The new proof consumes the exact saved hints and negations of the learned clause. Its generator records594 forced assignments followed by the final conflicting clause. The Lean proof uses ordinary propositions, indexed access to the unchanged Std CNF, and explicit earlier Boolean equalities. Numeric IDs use the original compact zero-based convention. There is no SAT search, new RUP checker, native_decide, sorry, admit, or custom axiom.

The target endpoints are `Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep30101Direct.saved_local_unsat` and `saved_clause_entailment`. The former asserts unsatisfiability of precisely the local hints plus the negated learned clause. The latter states that every assignment satisfying all595 local hints satisfies this learned clause. The entire ordered clause list and literal signs are retained. Entailment of those hints from compactCore remains a separate obligation owned by the full-refutation assembly.

The sole project dependency is the unchanged `RupComposition` source from b97518312d99b800d77dc0a476a9e1b88025a173. Its existing compiled object passed a fresh official same-object replay in this execution; its source is not re-proved. Its source and object hashes, command, actual log, and return code are retained.

Independent review matched the old saved input against the original rebased LRAT and the new generated source against all595 hints,14 negations, and every use of an earlier assignment. Reviews are source evidence, not compiler acceptance.

## Reproduction

Use official Lean4.19.0. `generate_direct.py` consumes `data/saved_samples.json` and regenerates the complete Lean source plus its finite propagation trace. `verify_direct.py` records the strict compiler command, exact input/dependency identities, actual output, return code, and elapsed time. `replay.py` records official checker and imported-axiom stages. The recorded local paths in these runners identify the runtime used by the original execution; update those installation paths on another machine without changing mathematical source bytes.

No active canonical Lean source, registry, verifier, or toolchain is changed by this packet. P196 remains unresolved.

## Archive packaging

The three Lean source/audit snapshots under `lean/` use `.lean.txt` suffixes. Each archived file retains the exact original Git blob. Restore `.lean` suffixes in an isolated local worktree for reproduction. Historical logs and command records retain their executed filenames. Canonical module acceptance remains unchanged.
