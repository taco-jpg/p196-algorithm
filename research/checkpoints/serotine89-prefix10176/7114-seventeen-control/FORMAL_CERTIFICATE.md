# Two complete ordinary Q17/Q17 controls

Status: **SOURCE_ONLY_UNCOMPILED**. No Lean process or official checker was invoked by this lane. Acceptance requires the parent's isolated strict compile, original-object replay 和 imported-type/axiom audit.

Module: `P196.Prefix10176.SeventeenBranchControl`. Sole direct import: `P196.Foundations.LychrelDigitSums`.

Exactly two public endpoints are frozen:

1. `complete_seventeen_branch_control`: seed `31898566589890`, first palindrome at time `8`, clock `00101000`.
2. `complete_two_ancestor_seventeen_control`: seed `6899394700000`, first palindrome at time `10`, clock `0100101000`.

Both final values are `7991910880191997`. Every displayed row is zero modulo `11` 和 nonzero modulo `3`. Neither theorem claims membership in the `196` orbit. The first endpoint's theorem block remains unchanged when the second is added; later predecessor probes stay outside this module.

## Actual histories

| Label | Original time | Ancestry time | Value | Width |
|---|---:|---:|---:|---:|
| A | — | 0 | 6899394700000 | 13 |
| B | — | 1 | 6899469639986 | 13 |
| Original C | 0 | — | 31898566589890 | 14 |
| Alternative C | — | 2 | 13798839289972 | 14 |
| D | 1 | 3 | 41797133179703 | 14 |
| E | 2 | 4 | 72594266359417 | 14 |
| F | 3 | 5 | 144089632608944 | 15 |
| Q | 4 | 6 | 593895869589385 | 15 |
| S | 5 | 7 | 1177881838187780 | 16 |
| T | 6 | 8 | 2055700220075491 | 16 |
| U | 7 | 9 | 4001400440150993 | 16 |
| P | 8 | 10 | 7991910880191997 | 16 |

Both C rows realize `[3,10,16,18,16,10,12,12,10,16,18,16,10,3]`. Their canonical decimal digits differ. The original C ends in `0` 和 begins with `3`; no incoming growth edge is claimed for that value. The second endpoint supplies actual A→B→C edges to the alternative realization. The full numeric suffix D→P is identical.

## Complete original-definition statements

Each public proposition retains all literal `step` equalities, every actual `orbit` row, original `Canonical` representations, every physical `columnSum` below the width, every `carry` from zero through the width, relevant prefixes 和 inward cuts, the outgoing clock, both residues at every row, 和 the first-hit assertion `Palindrome (orbit seed hit) ∧ ∀ t : Nat, t < hit → ¬ Palindrome (orbit seed t)`.

Relevant coefficients are `(Q3,Q4,Q5,Q6) = (17,17,10,17)`, `S1 = 9` 和 `(C5,D5,E5,F5) = (10,2,5,15)`. At C width `W = 14`, C carries at `W−4,W−5,W−6` are `1,1,1`; D at `W−6` is `0`; E at `W−6` is `1`; F at `W−5` is `0`; Q carries at `4,W−3` are `1,1`. The ancestry endpoint also retains A/B width `L = 13`, A carries at `L−4,L−5` equal to `0,1`, B carry at `L−4` equal to `0`, 和 seven leading paired coefficients for A/B.

`build_control_sources.py` only serializes the supplied JSONs. Private finite claims use `decide +kernel`; wrappers turn complete finite bounds into the original `Canonical` 和 first-hit predicates. The second literal-step proof computes its three new A→B→C→D equalities 和 reuses the first literal-step theorem's D→P tail within the same module. Every finite row table is present in the actual source.

The full audit repeats both exported propositions, applies their fully qualified endpoints directly, 和 requests both axiom inventories. Static checks found exact source/audit proposition identity, exactly two public theorem declarations, the sole Foundation import, correct finite row counts, source binding to the supplied witnesses, 和 no proof placeholders or new axioms. These checks do not establish Lean acceptance.

The bounded search remains frozen at `425` visited of `209963` declared words. No additional search occurred during certification. The earlier weak witness remains raw computational evidence only. Native acceptance, immutable publication 和 any concrete compiler repair are parent-owned; future ancestors require a separate module.
