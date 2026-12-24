# Complete center abstraction and universal-invariant obstruction
**LEAN-VERIFIED.** Completes REPORT_216 Theorems2–3.
The exact29-state parity/central-coefficient abstraction has188 realizable ordinary decimal transitions.
Soundness covers every canonical input width, including widths1 and2, using actual carries and overflow.
Every listed edge has a checked literal folded-word fixture and a positive canonical integer realization.
The abstract edge relation is equivalent to concrete ordinary-integer realizability.
Exactly13 states are universally safe over all exterior completions; all omitted states have actual palindrome-producing completions.
Successor pruning leaves exactly E16,E17,E18, then no states, excluding every nonempty universally safe invariant on these29 states.
Full high-odd exit carry/output traces and29→121 are checked.
This is not a two-step palindrome bound for individual orbits; different edges may use different exteriors.
Lean: `lean/P196/DigitCarry/Centres/CentreAbstraction/` (7 modules,29 endpoints); registry: `lean/registry.d/digit-carry/centres/centre-abstraction/CentreAbstraction.json`.
Detailed source map: `reports/automata/centre-abstractions/complete-realizable-state-graph.md`. Theorems4–6 remain separate.
