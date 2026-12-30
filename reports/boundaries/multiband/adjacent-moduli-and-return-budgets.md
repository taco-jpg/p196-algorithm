# REPORT_205 Theorem A: adjacent-interface moduli and actual return budgets

## Source and exact scope

This package completes the remaining statement-level part of Theorem A in `reports/boundaries/multiband/interfaces-finite-states-and-run-growth-paper.md`. [`PaperMultiBand`](transitions-residues-and-return-budgets.md) already proves the arbitrary-band normalization, literal trimming, raw and trimmed charges, actual ordinary path, total overflow gain and signed suffix congruences. The new package derives the source's specific adjacent-interface gcd moduli, their3/9 classification, every signed coordinate divisibility, and the stated rounded lower period bound.

All public return statements take the original `PaperMultiBand.Path` and `ClosedReturn` data. Those data contain every literal local transition, returned finite block and returned ordered band label. The actual clock, suffix residues, width gain, and ordinary outer-column return are conclusions of the imported proofs. They are not additional arithmetic premises supplied to the final theorem.

There is at least one mirrored band because `Config` contains an explicit first layer. Neighboring labels must differ for the3/9 classification, while nonneighboring labels may repeat. General divisibility and budget statements preserve signed gains; positivity is required only for the growth lower bounds.

## Exact source moduli

For a signed charge coefficient `a`, the existing modulus is `9/gcd(abs(a),9)`. `signed_modulus_iff` extends the existing natural-suffix statement to arbitrary integer suffix sums, proving

`a*R = 0 (mod9) <-> (9/gcd(abs(a),9)) divides R`.

For labels `s_1,...,s_r`, the existing charge list is `s_1,s_1-s_2,...,s_(r-1)-s_r`. Its modulus list begins with9 whenever the first label is in the source six-cycle. `source_modulus_formula` identifies each remaining modulus with the paper's `M_i=9/gcd(9,abs(s_(i+1)-s_i))`, including negative differences and either gcd argument order.

`adjacentGcd` takes the gcd of each listed modulus with the next one, using the terminal modulus9 after the last entry. Thus `gainModuli` is exactly the source vector

`D_j=gcd(M_(j-1),M_j)`, with `M_0=M_r=9`.

`gainModuli_length` proves there is exactly one such modulus per band. `GainDivisibility` is an aligned inductive relation: its head states that the displayed natural modulus divides the corresponding integer gain, and its tail retains the entire remaining vector. It cannot silently compare mismatched vector lengths.

## Divisibility from actual return residues

The existing actual suffix congruences give `M_i | sum_(j>i) v_j`. The next suffix is divisible by the next modulus. Their difference is the individual coordinate gain, so the gcd of those two moduli divides that gain. The last suffix is0 and is divisible by the explicit terminal modulus9. `residues_gain_divisibility` proves this for arbitrary signed gains and arbitrary charge lists.

`path_six_period` derives divisibility of the actual return period by6 from the original returning outer band and its six-cycle label. It does not require the stronger condition that every adjacent difference be a unit modulo9. `path_sum_nine` cancels the unit outer label in the actual exterior suffix congruence, deriving that the sum of all gains is a multiple of9.

The original width identity gives `Gamma=2*sum(v_j)`, so `path_return_arithmetic` proves all of the following from the literal return:

- `6 | m`;
- `18 | Gamma`;
- `Gamma=2*sum(v_j)`;
- `D_j | v_j` for every coordinate, including negative or zero gains.

`source_theorem` adds the source's exact adjacent-label hypotheses and concludes that every `D_j` belongs to `{3,9}`.

## The six-cycle classification

`Six` is exactly the source set `{2,4,8,10,14,16}`. The finite arithmetic tables are proved by kernel reduction. Every label is a unit modulo9. For any two distinct labels, their interface modulus is3 or9, and it is9 exactly when the two labels differ modulo3.

`band_moduli_classes` proves the entire list of interface moduli has the required values. `gain_moduli_classes` then proves the same for every adjacent gcd. `source_each_gain_three` concludes that every signed returning gain is divisible by3 without requiring alternating residue classes.

`AlternatingResidues` compares only neighboring labels. Its exact source hypothesis implies the already verified `UnitCharges` condition. `alternating_gain_moduli` proves the full `D` vector is a list of9s, not merely that its entries divide some larger number.

## The original ordinary overflow budget

`path_overflow_budget` requires an explicit initial canonical ordinary pair-word realization. The existing multiband path supplies the entire actual folded trajectory, and `ClosedReturn` supplies the returned outer column. The established ordinary outer-potential theorem therefore yields

`2*Gamma <= m`.

No guessed overflow itinerary, assumed width recurrence or abstract clock budget is used. Positivity of the ordinary seed follows from realizing the nonempty canonical configuration; it does not have to be imposed as an unrelated extra hypothesis.

## Positive growth and the exact stated ceiling

If all gains are positive, integer divisibility gives `v_j>=D_j`, so `sum(v_j)>=sum(D_j)`. That gain sum is already a multiple of9. The first available multiple of9 is therefore

`9*ceil(sum(D_j)/9)`.

`ceilingNinth d=(d+8)/9` implements this exact integer ceiling. `rounded_sum_bound` proves the rounding step; `path_growth_clock` and `path_growth_period` conclude

`Gamma >= 18*ceil(sum(D_j)/9)`,

`m >= 36*ceil(sum(D_j)/9)`.

Since every `D_j>=3`, `source_weak_period` gives the paper's general specialization `m>=36*ceil(r/3)`. For alternating residue classes, `source_alternating_growth` gives the complete vector of9s, each `v_j>=9`, `Gamma>=18r`, and `m>=36r`. `source_complementary_two` derives the stated `m>=72` for two complementary six-cycle bands with both coordinates growing.

These are necessary bounds for supplied literal returns. No claim is made that the lower bound is attained by an actual compatible safe template. The separate stronger suffix optimization theorem remains available.

## Modules and verification

| Module | Responsibility |
|---|---|
| `Arithmetic` | Signed cancellation, exact adjacent gcd vector, aligned coordinate divisibility and integer ceiling |
| `Labels` | Exact six-cycle/3-versus9 classification, distinct-neighbor and alternating-residue consequences |
| `Returns` | Original actual path, six-period return,18-overflow divisibility, ordinary budget and every source growth specialization |

The root is `P196.Bands.MultiBand.AdjacentModuli.Returns`: three modules and22 registered endpoints. All compile in Lean4.19.0 with the existing repository and standard library only. Printed endpoint axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. The repository verification gate and independent lean4checker replay are required before publication.

The source's separate finite simulations are not reclassified as proofs. No accepted return cycle, infinite palindrome-free ordinary orbit, or decimal Lychrel witness is constructed.
