# Actual196 direct-closure continuation preparation

The adapter reuses the existing `calculation/dfa_invariant/synth.py` closure block. Its source 和 transducer are pinned; no transition table is replaced. The existing ICE learner supplies the transition, terminal, prefix, 和 saved-sample variables.

The original block is executed with total transitions, without an implicit sink or BFS numbering. Its already present one-hot transition clauses are skipped. The terminal variables map exactly from `E,C(0),...,C(9)` to ICE slots0..10. Execution stops immediately before the original safety block. Every emitted closure clause is retained through the existing learner journal.

Local dry controls at1,2,3states compared the complete ordered semantic clause lists with the unchanged original encoder:1,582 /12,465 /41,860 clauses. No SAT solver was instantiated. At21states the closure block has14,235,922 clauses, derived from the existing45-state transducer table.

**Preparation only.** The native21 run51563774211 ended UNKNOWN. Its complete artifact is saved in Library; the new exact cursor is still undergoing hosted recovery. No new native attempt may discard that run's saved refinements. The pending four-case Lean reduction must pass before its clauses are used. A found automaton still needs both original full checkers 和 the published Lean `checkBooleanCertificate196_sound` pipeline. No new UNSAT theorem or P196 resolution is asserted.
