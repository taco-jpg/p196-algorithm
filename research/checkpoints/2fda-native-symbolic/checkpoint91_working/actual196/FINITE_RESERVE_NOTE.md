# Actual 196: the missing cap bridge and a finite-reserve obstruction

## Result and status

The current cap-family work still has no established implication from the actual decimal orbit of 196 to the required complete cap return. The existing finite ordinary-history results do not close this gap: their realizing seed can depend on the requested horizon.

This reassessment adds a precise obstruction to one possible misuse of those results. If the actual state at time `k` has the exact two-band template representation used by the finite-history theorem, and both bands satisfy that theorem's sufficient reserves for horizon `T` and cutoff `cut`, then

```text
16*T + 8*cut + 4*B.length + 4*I.length + 2*C.length + 9 <= k.
```

Thus one fixed actual196 state cannot satisfy those sufficient reserve premises for every horizon, even if the phase, all three words and both band lengths are chosen anew for each horizon.

A new Lean source draft formalizes this statement in `P196.Actual196FiniteReserve`. Its exact source is bdb5443c3d5a81ddfc10f93eff215f630692ba4b, SHA-256 7b31bf5218116934029a19e7d1510195e083e772896bcd857624ef4160d314b6, 3891 bytes. It has two public endpoints, three private supporting lemmas, and two planned axiom prints. It is **source-only and strict pending**: no independent mathematical review, Lean compilation, object replay or actual axiom audit has occurred.

This is a necessary reserve inequality. It does not prove that an actual196 state never enters a protected family, does not rule out all finite observation histories, and does not rule out a return certificate that regenerates its reserves at later times. It establishes no palindrome-avoidance result.

## 1. Fresh scope and comparison with the earlier bridge report

The earlier 65-check report is preserved unchanged:

- Note: `d981781277338db9d80cbe882fb88dd98f510dd8`, SHA-256 `c1c3a04bd48388742ea3cfaaada01999b7733dec4ecc5526f77b5da73c96abe9`, 14,885 bytes.
- Audit: `2ef8b626ad2ee4c411cae1209741729c1526c243`, SHA-256 `3aa5930f927516ec4b3aba45b845805b7374043f244ebfc5bfd10d228adc0888`, 33,559 bytes.

The fresh main reference was `9efee64bcc5b7ff22183df860cf2d1847d2c70f4`, with root tree `2d1a6c7117742c0b1702889eadfd838bd11f66be` and P196 tree `52aa6b6f8d60f9da447d8b0d3b33b460061804eb`. Its recursive P196 response was untruncated and contained 7,771 entries. All 24 mathematical API paths compared by the prior report still have exactly the same Git blobs.

The fresh [current-state document](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/docs/CURRENT_STATE.md) still explicitly records P196 as unresolved and supplies no accepted decimal all-time certificate. That document's own reviewed snapshot is historical; it is not treated as an execution receipt for every later main change. This reassessment binds the actual source blobs at the fresh head.

At assignment, Root reported the separate research ledger at 368 accepted cap pairs and 506 endpoints. The C24 crop original evidence was sealed separately; this research makes no admission. C25 revision 2 remains its fixed 364-input, 13-target, 31-print scope. No frozen source cut, input map or workflow was changed.

## 2. The exact logical bridge remains missing

The relevant alternatives have different obligations.

| Intended route | Existing formal component | Missing premise |
| --- | --- | --- |
| Positive ordinary entry into a certified family | `LychrelCertificates.conjecture196_of_entry` and complete-return seed soundness | A concrete sound certificate state, exact equality to an actual196 iterate, and safety of the entire earlier actual prefix |
| Negative use of eight-bulk cap exclusions | Complete physical cap implications and exclusions of stated return families | A proved extraction from a hypothetical actual196 palindrome event to one of those complete returning cap families |
| Direct ordinary invariant | The full-word Boolean DFA soundness interface for seed `([7], some 18)` | A passing invariant witness with original full closure and safety |

The earlier open proposition `A196PalindromeProducesAnEightRightReturn` already names the second missing direction. No replacement proposition or generic entry wrapper is introduced here.

The [canonical predecessor theorem](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Foundations/LychrelDigitSums.lean) remains the exact actual-orbit target:

```lean
Lychrel196.Decimal196Conjecture ↔
  ∀ k, ¬ DecimalDigits.PalindromePredecessor (Lychrel196.orbit196 k)
```

For a positive canonical state, the predecessor condition is a statement about its **complete mirrored coefficient word**: either every coefficient is at most 9, or its outer coefficient is 11 and every coefficient is 0 or 11. A local framed cap row is not automatically that full word.

The same foundation already contains `ReverseAddInverse.same_width_step_eq_iff_pair_sums`. Consequently, a positive entry argument may use equality of complete canonical pair words to prove one-step ordinary coalescence; the generic bridge need not be reproved. The unresolved work is the complete actual word equality to a certified family, plus the earlier safety prefix. Equality of selected ends or selected carries does not discharge it.

The [N228 target](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N228CycleLift/Target.lean) and [assembly](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N228CycleLift/Assembly.lean) require the complete physical acceptance block and its final edge. The [modulo-9 compatibility result](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N228CycleLift/SeedCompatibility.lean) does not construct that block or an actual entry. The [normalized seed-prefix result](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Orbit196N228Separation/SeedPrefix.lean) also distinguishes the raw coefficient seed from its canonical decimal pair word; these forms cannot be silently interchanged.

The [eight-bulk rotation](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/NeutralNineCap/EightBulkRotation.lean) uses its own 304-phase physical clock. Its collar theorem assumes the complete corresponding frame acceptance. That clock does not become the actual196 time coordinate merely because the same local tile occurs.

## 3. A genuinely ordinary finite-history theorem is already available

This reassessment followed the existing ordinary-history branch, rather than treating a carry observation as a freely selectable symbolic label.

[OrdinaryExteriorHistories.History](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/OrdinaryExteriorHistories/History.lean) proves `ordinary_history_of_template`. Its representation premise is

```lean
Agent109.pairWord n = Agent109.template c B I C g h
```

and it requires both

```lean
2 * T + cut + 2 <= g
2 * T + cut + 2 <= h
```

together with its stated phase and coefficient hypotheses. Its conclusion concerns genuine ordinary reverse-and-add iterates: each recorded carry belongs to the transition starting at time `t`, while the recorded canonical digit ends belong to time `t + 1`.

The [compatibility layer](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent101ProtectedFamily/Compat.lean) proves equality between the Agent109 and accepted Lychrel196 ordinary semantics. The [numeric interface](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/OrdinaryExteriorHistories/Numeric.lean), [realization](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/OrdinaryExteriorHistories/Realization.lean) and [width transfer](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/OrdinaryExteriorHistories/Width.lean) make positivity, canonical digits and actual width changes explicit.

[OrdinaryExteriorHistories.Family](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/OrdinaryExteriorHistories/Family.lean) then constructs eight distinct positive seeds with the same prescribed finite observation history and common widths. Its quantifier order is crucial: after fixing the finite horizon, it chooses a sufficiently large exterior word and ordinary seeds. The source itself says that the seeds depend on the horizon. It does not assert that one seed works for all horizons or that any seed is an iterate of 196.

The related [finite safety family](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent101ProtectedFamily/FiniteHorizonTheorem.lean) also gives actual ordinary seeds avoiding palindromes through a prescribed finite horizon. Its words, widths and integers may depend on that horizon. It supplies no single all-time seed.

These facts are stronger than arbitrary current-carry matches, but they are not an actual196 entry theorem. Nor do they show that every matched causal past can be realized at a fixed actual196 state.

## 4. New quantitative obstruction for a fixed actual196 state

The new proof uses exact lengths, without running the ordinary orbit or performing a bounded search.

The defining [template](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Agent2SaturatedProfile/TemplateStep.lean) is

```lean
B ++ replicate g c ++ I ++ replicate h (18 - c) ++ C ++
  replicate h (18 - c) ++ I.reverse ++ replicate g c ++ B.reverse
```

If it is the full canonical pair word of `n`, the actual decimal width is exactly

```text
W = 2*B.length + 2*I.length + C.length + 2*g + 2*h.
```

The central word `C` occurs once. The two flanking copies of each band account for the factors of two.

The already established actual196 width theorem gives

```text
2*W <= k + 7
```

at `n = Lychrel196.orbit 196 k`. The new source proves the small representation interface between `Agent109.digits` length and the foundation's `DecimalQuantitativeMass.decimalLength`, using their common zero convention and division-by-ten recursion. It then reuses `decimalLength_of_canonical` and `numeric196_width_bounds`.

Substituting the two reserve inequalities into the exact width identity gives

```text
2*W >=
  16*T + 8*cut + 4*B.length + 4*I.length + 2*C.length + 16.
```

Combining the inequalities yields the claimed budget with constant 9.

A universal slack identity independently checks the coefficients. Write

```text
g = 2*T + cut + 2 + x
h = 2*T + cut + 2 + y
k + 7 = 2*W + z
```

with nonnegative `x,y,z`. Then exactly

```text
k = 16*T + 8*cut + 4*B.length + 4*I.length + 2*C.length
    + 9 + 4*x + 4*y + z.
```

This is symbolic linear algebra, not a finite test.

The first public endpoint is

```lean
P196.Actual196FiniteReserve.two_band_entry_time_budget
```

The second,

```lean
P196.Actual196FiniteReserve.no_fixed_entry_with_unbounded_two_band_reserve
```

allows a new template decomposition for every horizon, while keeping the actual orbit index and cutoff fixed. Choosing `T = k + 1` contradicts the necessary budget. No phase restriction or coefficient bound is needed for this necessary length argument, so adding the finite-history theorem's other hypotheses cannot evade it.

## 5. What this does and does not rule out

The result rules out this inference:

> For every finite horizon there is a sufficiently buffered ordinary realization; therefore one fixed actual196 iterate has those sufficient buffers for every horizon.

The existing constructions quantify the seed after the horizon. The new draft gives a numerical obstruction even if one tries to retain the seed and change its decomposition for each horizon.

It does **not** rule out a different proof of the same observation history with smaller reserves. The bounds in `ordinary_history_of_template` are sufficient conditions, not a claimed necessary characterization of every realizable history.

It does **not** rule out a regenerative argument. An actual return may move to a later, wider state and replenish a counter or change the decomposition. The existing complete cap assembly is precisely the kind of statement that can certify such regeneration when all its hypotheses are supplied. The new bound does not contradict that conditional soundness theorem.

It also does **not** turn the cap exclusions into an actual196 proof. The missing numeric entry or negative extraction premise remains exactly where it was. No assertion about arbitrary backward depth is made.

## 6. Existing obstructions that must remain separate

The [P8 reentry counterexample](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/P8ReturnReachability/Reentry.lean) already refutes unrestricted one-step backward invariance of its protected raw-template class. It does not refute a stronger argument using a complete return hypothesis. There is no reason to construct another such finite example.

The [P8 actual-orbit bridge](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/P8ReturnReachability/Bridge.lean) assumes a genuine ordinary orbit intersection and derives necessary period/gain divisibility. It does not provide the intersection.

The [prefix predecessor collision](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/Orbit196N228Separation/PrefixPredecessorObstruction.lean) prevents certain observation-only certificates. Its comparison integer need not have the actual196 state's causal past. The [finite exterior-history obstruction](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/FiniteExteriorHistories/Obstruction.lean) concerns recovering phase or core width from the specified exterior observations. Neither result is promoted into a universal prohibition on actual196 invariants.

The separately named [ActualAncestry theorem](https://github.com/taco-jpg/p196-algorithm/blob/9efee64bcc5b7ff22183df860cf2d1847d2c70f4/lean/P196/N76ResetEntryLimits/ActualAncestry.lean) is about coherent physical frame ancestry under its explicit hypotheses. The word “actual” in that module does not assert membership in the ordinary orbit of 196.

The full canonical predecessor criterion, current-carry saturation limits, finite ancestry results and ordinary observation results therefore retain their different domains. This reassessment does not merge them into an unstated implication.

## 7. Remaining directly relevant objective

A productive positive bridge must supply a **regenerative complete ordinary family and an exact actual196 entry**, or a verified one-step coalescence into that family together with the required earlier safety. The existing same-width pair-sum equality theorem already supplies the arithmetic implication once the entire word equality is proved.

A productive negative bridge must derive a complete returning-cap object from a hypothetical actual196 palindrome event. The construction would have to preserve canonical width and center conditions, actual carries, the physical clock and every closing edge. Current local exclusions and finite-history realizations do not provide that extraction.

No justified proof of either missing premise was found in this reassessment. The new Lean continuation instead identifies a concrete limitation of the available finite-reserve route. It should be independently reviewed and strictly checked before any endpoint is admitted.

## 8. Exact deliverables and execution boundary

- Lean draft: `P196.Actual196FiniteReserve`, Git blob `bdb5443c3d5a81ddfc10f93eff215f630692ba4b`.
- Author source/data audit: `991973204c8d0eba7f7b4d26d6e4c8eb9a72619f`, SHA-256 `c91490c6f3f20426b9366d704f406d79d7cb76d04b88f2a07d3052b85d76a794`, 47253 bytes.
- Audit scope: 69 author checks, 28 exact source bodies bound to the fresh main tree, and all 24 prior API identities unchanged.
- The audit distinguishes complete source reads from selected declaration/body reads. It is not an independent proof review.
- No Lean/compiler/replay invocation, native call, project-helper execution, orbit simulation, mathematical query, workflow activation, commit or ref update occurred.
- The new source is an immutable unattached draft blob. No active repository module, catalog, accepted registry, original receipt or frozen gate was edited.
