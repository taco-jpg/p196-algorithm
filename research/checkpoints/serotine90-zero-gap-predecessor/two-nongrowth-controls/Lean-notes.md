# Two nongrowth ancestors of the fixed paired controls

## Status

Complete checkpoint-only Lean source, not yet compiled or accepted in a canonical gate. Native executions: 0. Ref mutations: 0. The source contains no sorry, admit, custom axiom, or native_decide.

Module: `P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses`.

Sole import: `P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse`, source blob `e5e0b5e6feeaf444e3a1381efe4fa5b43afe89f0`. The parent coordinates acceptance of this producer. The present checkpoint must not be treated as an accepted theorem before the dependency 和 this module pass their required official checks.

Sole public theorem audit:
`fixed_controls_have_two_nongrowth_ancestors`.

Public data:
`twoInverseValues`, `twoInverseValue`.

## Immutable work

- Complete Lean source: `04845735edddd48f77c8e2bd3eda99c70fd376c1` (15,924 UTF-8 bytes).
- Exact numeric evidence: `d66752738cb58f909dac1bcd18598fe81c7d41da`.
- Reproduction program: `021746156db0e4083093906c008621340fba93eb`.

The reproduction program derives the complete histories from the two fixed seeds. It performs no inverse search. Full digits 和 paired rows for every displayed position are preserved in the evidence JSON.

## Exact claim

For each marker `x = 4` or `x = 7`, the endpoint provides one fixed positive decimal seed `n`, one canonical width-32 digit realization `d`, 和 one admissible paired profile `p`. The seed is divisible by 11 with a nonzero units digit. All following claims concern that same `n,d,p`.

| Marker | Seed |
| --- | --- |
| 4 | 14999995966996665002200106722801 |
| 7 | 14999610000000000000000000305801 |

The complete ordinary orbit through time 8 equals the public literal `twoInverseValues x`. The first two paired updates both have terminal carry 0 和 remain width 32. At time 2, the full width-32 paired profile equals the imported `fixedControl x`.

Physical widths at times 0 through 8 are:
`32,32,32,33,34,34,34,34,34`.

Terminal carries at times 0 through 6 are:
`0,0,1,1,0,0,0`.

Every coefficient of paired row 7 is at most 9. Every time through 8 has a canonical digit realization representing the actual paired state at its stated complete width. The first ordinary palindrome occurs exactly at time 8.

Terminal numeric values:

| Marker | Time 8 |
| --- | --- |
| 4 | 8408399935368888888888635399938048 |
| 7 | 8408396623000000000000003266938048 |

## Proof organization 和 reuse

Only the two new paired prefix transitions are checked as finite literal column tables. Initial canonical digits, the displayed exact numeric identities, 和 nonpalindromicity at new numeric times 0, 1, 2 have ordinary-kernel finite checks.

The imported one-inverse theorem exposes an existential old history whose paired row at old time 1 equals `fixedControl x`. It does not expose a particular literal predecessor row or identify its numeric seed with either new seed.

The new proof therefore joins paired profiles at **new time 2 / old time 1**. Bounded column agreement is transported using the existing carry, output, 和 extended-word congruence APIs. This transfers the imported width/carry/low-row tail without repeating its finite paired tables.

Canonical representation 和 `FoldedDecimal.step_eq_word_value` then join ordinary numeric values at **new time 3 / old time 2**. Equality of paired profiles alone does not justify equality of the preceding ordinary numbers. The proof retains this one-step distinction explicitly.

The imported first-hit exclusion handles new numeric times 3 through 7 through that exact numeric join. The imported palindrome at old time 7 gives the new palindrome at time 8. The imported low paired row at old time 6 gives the new low row at time 7. The accepted generic small-digit carry theorem supplies terminal carry 0 at time 7 to obtain the final width 34 at time 8.

## Scope 和 significance

These are two complete physical counterexamples to an exclusion based solely on the existence of two nongrowth paired ancestors of the fixed marker-4/marker-7 controls. They strengthen the earlier one-inverse obstruction test.

No actual196 membership, all-time closure, universal predecessor classification, or predecessor relation to the original literal OneInverse numeric seeds is asserted. A separately coordinated third-predecessor experiment does not alter this module's two-edge, nonzero-units scope.

## Resume obligations

The source has been sent to the independent reviewer. Resolve any concrete source-review objection before freezing it. After the sole imported producer is accepted, the parent can run the standard fresh-module canonical build/replay/audit gate with the single audit name above. Compilation output, object identity, original dependency receipts, 和 the axiom report must be preserved before calling the theorem Lean-verified.

No mathematical proof obligation is intentionally left as a placeholder in the Lean source. The remaining uncertainty is source elaboration/compilation plus canonical acceptance, not a claimed completed gate.
