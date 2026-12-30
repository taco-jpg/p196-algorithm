# Original mandatory fields supply the complete earlier history

## Checked result

`actual196_later_nongrowth_supplies_earlier_history` has eleven explicit inputs. The supplied canonical rows are G at literal196 time T-3 and D at time T. The assumptions are T >= 6, growth from G, canonical nongrowth at every time strictly after T-3 through T, and D's outer paired coefficient at most 9.

These are weaker hypotheses than the original K3NotNine record combined with CommonFrame. No OneNine profile, first-hit assumption, selected earlier source, earlier clock, or assumed outer head of G is required. This is a new explicit-field theorem, not a replacement definition of K3NotNine.

The conclusion is the checked complete earlier history: the terminal width is W+1; the full active-column map from G to D is retained; G's outer coefficient is 10 or 11; an actual canonical source P at T-6 exists with both numeric width bounds and width at least 3; P maps to the supplied G after exactly three steps; the canonical rows at T-5 and T-4 retain their complete active maps; all six possible earlier clocks remain; and the checked conditional earlier100 age pruning remains.

## Carry transport

`actual196_later_nongrowth_flags` uses the accepted Foundation representation theorem at one and two iterations from the same supplied G. Growth from G fixes the first width to W+1. The universal later field gives zero carry for the canonical row at T-2. `carry_congr_upto` transports that carry along the complete active map to the actual first column iterate. This fixes the second width to W+1. Repeating the canonical representation at T-1 supplies the second zero carry. The theorem retains both canonical witnesses and both complete active maps.

The final consumer applies the already checked terminal-tail existence theorem to these derived carries. No accepted provider was compiled or replayed again.

## Original source correspondence and limit

The exact original source blob is `4749801f652b40fedc027afc362357cec565e5c9`, preserved byte-for-byte in `inputs/Original24GlobalInterface.lean.txt`. Its CommonFrame gives T >= 110 and the supplied canonical D. K3NotNine supplies the canonical G at T-3, its growth carry, the identical universal later-canonical-nongrowth clause, and all active terminal coefficients at most 9. Canonical positivity makes index zero active, so the latter supplies the sole low-head premise here.

The original source imports OneNineClockFrontier, for which the checked object is not available. Its named imported-wrapper linkage is therefore still pending. We did not compile that historical provider, alter the original record, or claim the original specification as a checked import. The weaker explicit-field result above is independently checked and directly records the mandatory original hypotheses it consumes.

## Verification

The transport and consumer each passed Lean compilation and official replay of the exact resulting object. An imported audit re-elaborated both complete contracts using exactly seven and eleven inputs and printed their transitive axiom sets. Only propext, Quot.sound, and Classical.choice occur. The first transport attempt omitted the `OverflowCarryNormalization` namespace opening; its source and failure log are preserved outside the verified module tree. The correction changed only that opening. All copied provider hashes remain unchanged.

No proof or disproof of the decimal196 conjecture is claimed.
