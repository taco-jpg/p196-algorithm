# Two exact predecessor-head controls

Status: complete excluded Lean source; actual native verification remains pending. The two public declarations have proof bodies, with no admissions or additional axioms. This packet does not claim native acceptance.

## Exact mathematical statements

The two literal seeds are `36350050` 和 `3994100`. Each declaration existentially binds ONE digit family `d : Nat → Nat → Nat` 和 ONE width family `W : Nat → Nat`. The same families satisfy every canonical-row, terminal-carry, 和 physical-head condition.

| Time | Seed 36350050 orbit | Seed 3994100 orbit |
|---|---:|---:|
| 0 | 36350050 | 3994100 |
| 1 | 41355413 | 4009093 |
| 2 | 72810727 | 7918097 |
| 3 | 145512554 | 15826294 |
| 4 | 600728095 | 65089145 |
| 5 | 1191555101 | 119287201 |
| 6 | 2207107012 | 222070112 |
| 7 | 4314124034 | 433140334 |
| 8 | 8618338168 | 866181668 |

Every row at times 0 through 8 is canonical for the ordinary numeric `orbit`. The 8 actual terminal carries are `00101000`; the only growth steps occur at times 2 和 4.

The predecessor U occurs at time 1, so it is a genuine successor of the positive initial seed. Its four physical pair sums are respectively `(7,2,7,10)` 和 `(7,9,0,18)`, with an explicit width bound `4 ≤ W 1`. Q occurs at time 4, with respective physical prefixes `(11,9,0)` 和 `(11,9,1)`, with `3 ≤ W 4`. Thus the U-to-Q carry segment is `010`, followed by the Q-to-first-palindrome segment `1000`.

All 9 ordinary numbers are divisible by 11 和 nonzero modulo 3. Their exact modulo-9 rows are:

- Seed `36350050`: `[4,8,7,5,1,2,4,8,7]`.
- Seed `3994100`: `[8,7,5,1,2,4,8,7,5]`.

Each endpoint states a palindrome at time 8 和 nonpalindromicity for every natural time strictly below 8, including time 0.

## Lean construction

The module imports the existing `PrefixObstruction` module, which supplies the original Foundation definitions. Private finite tables contain the complete ordinary numeric histories 和 the exact least-significant-first digit rows. Private `decide +kernel` checks cover numeric orbit equality, positive leading digits, positional value, every digit bound, terminal carries, all-row arithmetic conditions, physical heads, 和 palindrome status.

The finite domains are `Fin 2` for controls, `Fin 9` for canonical rows, `Fin 8` for transitions 和 earlier nonpalindromes, 和 `Fin 10` for digits. The maximal actual width is 10. The proof transports the finite table facts to arbitrary natural times below 9 using the existing definition of `Canonical`. Explicit seed rewrites specialize the generic private result to the two literal public seeds before final type checking.

The imported audit contains exactly two explicit public statement types 和 two axiom queries. Helper declarations are private; the only public theorem endpoints are:

- `P196.Actual196NongrowthAdjacency.OuterElevenMixedNineHeadControls.predecessor_head_two_control`
- `P196.Actual196NongrowthAdjacency.OuterElevenMixedNineHeadControls.predecessor_head_nine_control`

## Provenance 和 limits

Literal data comes from commit `411262013f7d3d9c9ae8134b63919050575d7fd0`, `head_controls/actual-computations.json`, specifically `strong_second_two.witness` 和 `strong_second_nine.witness`. The original producer candidate counts are provenance, not Lean-verified census results. No search was repeated for this source assembly.

The two fixed source tables were checked against those supplied literal rows. This computation is recorded as computational validation, not native Lean acceptance.

These controls concern other positive seeds. No endpoint asserts membership in the 196 orbit. Their significance is that the specified predecessor heads survive the full local history, a genuine incoming step, all-row divisibility by11, nonzero residue modulo3, 和 an actual first palindrome. Excluding the corresponding actual196 branch therefore requires additional information beyond these shared local conditions.

The source, imported audit, registry proposal, 和 status remain outside the active Lean build. The prospective frozen integration scope is 3 new modules / 10 endpoints, with one separately accounted unchanged Temporal dependency regeneration. This packet contributes exactly 1 module / 2 endpoints 和 starts no native process.
