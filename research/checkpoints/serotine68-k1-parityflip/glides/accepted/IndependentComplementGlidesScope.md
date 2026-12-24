# Accepted independent complement glides

Source commit: `952375de0b3cda0161d4e798df36956a0e921729`.
Actual run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51671308734 ; job `159724095242`.

## Mathematical statement

`CoefficientGlide L d s` quantifies every original phase 和 every original column, with independent natural time advance `d` 和 spatial shift `s`. Corresponding coefficients sum to18. `CoefficientCarryGlide` additionally requires their original two-pass incoming carries to sum to1. The statement includes zero shifts 和 adds no overflow-word premise.

| Original lattice | Complete coefficient 和 carry glide classification |
| --- | --- |
| `rec0`, `rec1` | `(d % 8 = 2 ∧ s % 20 = 5) ∨ (d % 8 = 6 ∧ s % 20 = 15)` |
| `rec2` | `d % 8 = 4 ∧ s % 48 = 24` |
| `p12m9` | No glide |

The eight endpoints live in `lean/P196/K1Finite/IndependentComplementGlides.lean`, namespace `K1Twist`: four coefficient classifications 和 four coefficient/carry classifications. They formalize the original Agent14 published glide lists. The `rec2` independent glide does not imply an arithmetic-centre realization. No conclusion about the original196 orbit follows without its separate physical-history hypotheses.

## Actual verification

Strict Lean4.19 elaboration, unchanged `tools/verify.py --changed 6726e5fec0fde2f5969bfe60a69610db94a66e37`, official kernel replay, 和 imported explicit-type/axiom audits all passed. Nine executed stages returned0; the absent prior-acceptance freshness stage was correctly unnecessary. Canonical verification selected3 modules: Periodic was reused, Stored 和 Independent were replayed. It audited26 registered endpoints. The imported audits checked19 exact contracts:10 existing Stored endpoints,8 new endpoints 和 the existing helper's unchanged type.

The only edit to accepted Stored source removes `private` from `steadyComplement_of_coefficients`. Its10 theorems receive no new result credit. Total new verified results in this formalization work:62, comprising16 core +20 rows/centre +18 carry +8 glides. Main installation remains the separately frozen54-result proposal.

The raw receipt review checked all433 retained file bodies, all52 source hashes, all364 product facets, all52 accepted object/trace keys, all9 actual stage-log hashes, 和 the explicit axiom maps. The50 protected dependencies remained byte-identical to the original6726 acceptance. No dependency was rebuilt or replayed; no native command ran during packaging. Allowed axioms remain only `propext`, `Classical.choice`, `Quot.sound`.

## Durable products

`products/PARTS.json` reconstructs `accepted8.zip`,995507 bytes, SHA256 `7eec2ceadbcb5652c75ae8d9d4a2a5cb00b405fde11ff26ff81aa224756b3a5c`. Its44 members preserve actual two-module source/products, reports, logs, audits, registry, controller 和 manifests. `run.json` 和 `canonical.json` here are unmodified actual reports. `products/REVIEW.json` records the read-only intake. The50 prior dependency products remain bound to accepted parent `9becd60df979a3f26b9de7aad42f02224b22d2ac` 和 its original carriers. Source comments marked pending describe the pre-execution state; this actual acceptance record supersedes that status.
