# Concrete pumping seeds have no occurrence on the original196 orbit

**Status: SOURCE_ONLY_NATIVE_PENDING.** The complete Lean source 和 full imported audit are paired at febf801991769b85383e90c73a92d6a684774a5f. The proof has not been elaborated or replayed in this source task. No gate or accepted proof was changed.

## Exact public statement

```lean
theorem pumping_seed_ne_orbit196 (B k : Nat) :
    P196.Actual196NongrowthAdjacency.SevenAncestorUnboundedCentralFamily.pumpingSeed B ≠
      Lychrel196.orbit 196 k
```

The only callers are arbitrary natural numbers B 和 k. No digit, carry, width, firstness, residue, or orbit-selection hypothesis is supplied by a caller.

## Canonical boundary transport

The accepted starting numeral is 3049191999135602001740806000. Its public `initialDigits` representation has width28, units digit0 和 leading digit3. The accepted `residue_zero_ancestor_numeral_realizes_columns` supplies its canonical representation.

The private `copy_canonical_outer` invokes the public `finite_history_copy` at horizon0. For a canonical word d of positive width L with L≤M, it obtains the canonical word `copiedDigits d L M` for `(10^M+1)*n`, of width M+L. The actual definition gives its units digit d0 和 its leading digit d(L−1). No private provider theorem is called.

The private `packet_canonical_outer` inducts on the public packet recursion. At step k, the old width is `packetOffset M k + L` 和 the spacing is `packetOffset M k + M`; L≤M therefore supplies the required fit. Both boundary digits are retained in the induction conclusion.

The private `pumping_canonical_outer` applies this to five copies with M46/L28, then the final spacing1472+B. The source proves `packetOffset 46 5=1426`; hence the final copy fits the old width. It obtains a canonical representation of the exact `pumpingSeed B` with units0 和 leading3. The source retains the canonical width `(1472+B)+(packetOffset 46 5+28)`.

## Positive reverse-add output ending0 must lead1

The private `canonical_units` proves that a canonical numeral has remainder d0 modulo10, using the accepted `value_shift` identity 和 the bound d0≤9.

Suppose a positive n has canonical input digits d of width L, 和 its step has units0. The accepted `AstraModular.reverse10_mod10` identifies the reversed numeral's units digit as the input's nonzero leading digit d(L−1). Thus the actual input outer sum is divisible by10. It lies between1 和18, so `outer_sum_ten` proves that it equals10.

The accepted `NormalizationBridge.canonical_admissible` supplies admissibility of the actual folded columns. `OverflowNormalizationNine.outer_large_overflow` then gives actual final carry1. `FoldedDecimal.canonical_next_overflow` supplies the step's canonical extended word of width L+1, whose leading digit is1.

The private `canonical_three_zero_ne_step` compares that word with the hypothetical canonical leading3/units0 output. `decimalLength_of_canonical` identifies their widths. `value_injective` identifies their digits at that equal width. Their leading digits would then be both1 和3, a contradiction.

The argument covers width1. Width0 is excluded by the explicit positive-width field of `Canonical`. The predecessor n=0 is not silently admitted: the public endpoint supplies `orbit_positive` for its actual predecessor.

## Original196 orbit

At k0, the concrete seed's units digit0 contradicts196's remainder6 modulo10. At k+1, the actual predecessor is `orbit 196 k`, which is positive by the accepted `DecimalDigits.orbit_positive`. The private step obstruction applies directly. This proves the intended statement uniformly in B 和 k at the source level.

## Exact limitation

This statement excludes the particular numerical seeds. It does not exclude every canonical realization of their folded columns, a later merger into the same numerical orbit, or the abstract seven-plus-nine folded window. The accepted `ReverseAddInverse.same_width_step_eq_iff_pair_sums` states that equal-width canonical inputs have the same next value exactly when their paired column sums agree. Other digit splits therefore remain a distinct question.

This source supplies no proof or disproof of P196. Original196 remains unresolved.
