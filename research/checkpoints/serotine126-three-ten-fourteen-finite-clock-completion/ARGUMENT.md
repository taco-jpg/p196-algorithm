# Focused finite-clock completion

This checkpoint supplies written Lean proofs for one missing finite guard. It has not been compiled or kernel checked.

The accepted Foundation theorem `Lychrel196.first_steps` supplies `orbit 196 3 = 7436`. Four new closed successor goals yield the proposed exact values at clocks 4 through 7. Only clocks 5, 6 and 7 are used in the exclusion: their canonical representations have values 52514, 94039 and 187088, widths 5, 5 and 6, and outer coefficients 9, 18 and 9.

The source does not assume that an arbitrary canonical witness has the chosen decimal digits. It first applies `decimalLength_of_canonical` to identify its width, then `value_injective` to identify the first and last digits. This transports the closed outer coefficient to the supplied witness. An outer coefficient of 6 is then impossible at exactly those three clocks.

The already published conditional continuation supplies the SAME row `s` at clock `k-2`, with outer coefficient 6 and original `k>=7`, whenever `a=1`. If `k<10`, that same clock is 5, 6 or 7, contradicting the new finite lemma. Hence every `a=1` residual has `k>=10`.

The full continuation preserves every prior row, width, carry vector, all-column join, bit alternative and supplier result. Its raw type changes in exactly two places: it adds `10<=k` beside the existing lower clock bound and removes the final arm's separate `10<=k` premise. The original type is recovered exactly by the two published inverse frames. The old conditional source remains unchanged.

All `decide` expressions are source text. No Lean process, numerical program, old proof replay or original payload acquisition occurred. Independent review of the conditional provider is assigned to Incoming; independent review of this finite delta is assigned to R134.
