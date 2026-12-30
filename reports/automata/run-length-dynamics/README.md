# Finite symbolic run-length dynamics

**Status: paper arguments and conditional models; no Lean verification is claimed for the source notes collected here. P196 remains unresolved.**

This subject connects finite reverse-and-add calculations on run-length encoded words to the additional obligations needed for a genuine infinite orbit. A finite symbolic transition, a nonpalindrome test, and a sustainable physical cycle are separate assertions.

| Question | Source | Scope and remaining boundary |
| --- | --- | --- |
| Can a fixed finite number of steps and first palindrome hits be described symbolically? | [Finite-depth Presburger guards](finite-depth-presburger-palindrome-guards.md) | A paper construction for each fixed depth. It still needs exact zipper, carry, overflow, reconstruction and guard-coverage proofs. The initial parameter domain must be retained. |
| When is every member of an affine phase family nonpalindromic? | [Affine phase criterion](affine-phase-nonpalindrome-criterion.md) | A conditional paper criterion for canonical maximal runs. Every temporal phase, original-Step realization, and any actual-196 entry require separate evidence. |
| Which counter information survives normalization, and can a cycle run indefinitely? | [Bounded-counter quotient and drift](bounded-counter-quotient-and-drift.md) | Finite control retains exact counters and guards. The drift criterion assumes fixed slot lineage and stable guards; the abstract growing-width counterexample is not a decimal construction. |
| What does modulo 11 preserve under reversal and run pumping? | [Reverse-and-add residues and run parities](../../../results/dynamics/parity-witnesses/reverse-add-mod11-and-run-length-parity.md) | A one-step paper derivation. Individual run parities matter; even total width growth does not preserve the residue by itself. |
| How are the first coefficient, incoming carry and terminal overflow related? | [First coefficient and terminal overflow](../../boundaries/cap-compatibility/first-coefficient-terminal-overflow.md) | A paper identity under the exact coefficient-form premise. Consecutive-phase claims require that premise at every phase. |
| Can arbitrary zero padding force unbounded first-palindrome times? | [Exact padding obstruction and unary periodicity](first-hit-padding-and-unary-periodicity.md) | The paper calculation gives first-hit time 2 for every `10^m + 9`, `m >= 2`; the fixed-horizon unary criterion is conditional. A legal family with eventual genuine hits and exclusion of every fixed earlier horizon is still missing. |
| Does finite-depth cofinality provide an infinite physical orbit? | [Cofinal marked traces and signed stock](cofinal-marked-traces-and-signed-stock.md) | A conditional symbolic-branch argument under complete-record local finiteness and prefix coherence. Finite cumulative stock floors and an exact original physical local lift remain separate obligations. |

The [authoritative obligation table](../../../docs/OPEN_PROBLEMS.md#authoritative-obligation-table) records the missing exact assertions. No claim here supplies an accepted decimal certificate, an indefinitely sustainable original-Step cycle, or an all-time result for 196. Finite integer examples and abstract counterexamples retain the narrower meanings assigned by their sources.

## Source and status preservation

The [exact path manifest](../../../docs/history/repository/finite-symbolic-guards-migration.json) records all five original paths, complete content identities, original commits and Git authorship. Each source body is preserved byte for byte. Historical coordination numbers and the explicitly unavailable source identity in the affine-phase note are provenance, not newly verified Lean dependencies. The original five commits remain in Git ancestry through the migration's second parent.

The separately added [first-hit padding note](first-hit-padding-and-unary-periodicity.md) has its own [exact provenance map](../../../docs/history/repository/first-hit-padding-migration.json). Its cited fixed-depth regularity provider remains an explicit premise. Ultimate periodicity alone does not yield an eventually hit-free horizon, and the W20 exterior-loss clock supplies no first-palindrome upper bound. No unbounded finite-hit family, nonregular basin, `no_finite_dfa_196`, or actual-196 conclusion is admitted by this note.

The [cofinal marked-trace report](cofinal-marked-traces-and-signed-stock.md) has a separate [exact provenance map](../../../docs/history/repository/cofinal-marked-traces-migration.json). Its finite-horizon witnesses may start at different actual times. The abstract signed-loss path is not a certified decimal example, and no fixed-start physical infinite lift, seed recurrence, safety or Closed+Safe DFA is established.
