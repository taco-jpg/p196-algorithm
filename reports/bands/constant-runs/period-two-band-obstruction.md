# REPORT_204 Theorem4: finite period-two bands and exact constant-run bounds

## Complete source statement

This package formalizes the whole of `reports/periodic/bulk/exact-maps-and-obstructions-paper.md`, Theorem4, including its growing-return obstruction, ordinary-orbit consequence and sharp five-step example. It works with the original coefficient words, `Agent109.norm`, `normalize`, `stepWord`, canonical `pairWord`, and the actual ordinary `Lychrel196.orbit`.

For every bounded symmetric finite coefficient word W, suppose its original positions are partitioned into at most r intervals of spatial period at most2 and at most B other positions. If at least one of the first m actual normalization steps has terminal carry1, then

\[
\operatorname{runCount}(T^m(W))\le B+(4m+1)r+m.
\]

`finite_word_bound` is this exact statement. `finite_word_constant_pieces` supplies a reduced decomposition of the actual output into nonempty constant pieces and the same length bound. It does not merely bound an abstract upper estimate on the number of pieces.

The proof permits arbitrary finite widths, phases, interval locations and actual overflow schedules. Empty words or intervals are included in the formal word model; the overflow hypothesis automatically excludes the vacuous zero-step case. No numeric realization of an arbitrary bounded symmetric coefficient word is needed for the finite theorem. The ordinary consequence separately specializes to canonical integer pair words.

## Initial interval partition

`PeriodicOn q lo hi` means that on the half-open integer interval `[lo,hi)`, the row equals one alternating pair of values. This notation allows equal values. `periodic_interval_iff` proves equivalence with the ordinary local spatial-period condition

\[
q(i+2)=q(i)\qquad(lo\le i,\ i+2<hi).
\]

The equivalence includes singleton, empty and constant intervals, and arbitrary parity of the starting coordinate. Thus the encoding does not impose a hidden globally chosen band phase.

`HasPartition W r B` uses an ordered finite list of interval lengths and Boolean marks. The lengths sum to the original word length. Marked intervals satisfy the initial period-two condition, their count is at most r, and the sum of unmarked lengths is at most B. This is the source's nonoverlapping interval partition: order the disjoint band intervals by position and insert the intervening positions as unmarked intervals. Adjacent or zero-length intervals are harmless. Unmarked intervals need not be constant.

The partition is supplied only at time0. Later matching is proved rather than included in its definition.

## Actual directional carries inside each interval

`Local` uses the existing two-sided `Profile` model, whose ascending and descending carry fields satisfy their literal scalar recurrence and whose uniqueness is fixed by non9 tails. Zero extension of a finite word is such a profile. For a non-all9 period-two row, every adjacent pair contains a non9 reset. `left_agree_two` and `right_agree_two` prove that two matching positions with such a reset determine the actual entering carry, independently of earlier finite boundaries.

The two-cell periodic carry witness comes from the already proved `PaperTwoCell.low_exists`, and `periodic_left`/`periodic_right` prove both directional recurrences. For a spatial period-two row, the neighbor two positions away has the same value; this identifies the two periodic directional solutions without asserting that arbitrary boundary carries agree.

`periodic_local_output` then proves the exact output throughout the interval contracted by2 at each end. Without overflow the two values become twice their emitted decimal digits. With overflow the reflected alignment shifts by one and every retained coefficient becomes the sum of the two emitted digits.

An all9 interval is handled separately. `neutral_left` and `neutral_right` propagate each actual entering bit unchanged along that finite interval. The two bits may differ. Their emissions nevertheless give one constant output value on the contracted core. `constant_step` treats arbitrary constant values, including a value9 reached at a later time; no reset is incorrectly assumed there.

`periodic_step` therefore proves period-at-most-two persistence before overflow and constant-core collapse at an actual overflow. `constant_run`, `periodic_run` and `overflow_run` iterate those derived statements. After a list of m actual clock bits, the retained core is exactly the original interval with2m positions removed from each end. A short interval simply has an empty core.

## Exact finite-word evolution and width

`wordClock W` is the Boolean test on the actual terminal component of `norm W 0`. `word_clock_value` proves it is exactly the original0/1 carry. `word_step_profile` applies the existing complete finite normalization theorem, including both word ends and the additional leading digit, to identify the profile update with the literal `stepWord W`.

`word_step_valid` derives boundedness and symmetry of every successor. `wordIter` and `wordItinerary` recursively use the original word step and its computed clock. `word_run` proves equality of the complete resulting coefficient row with the iterated profile. No preselected overflow schedule is used in the finite theorem.

`word_width` gives the exact signed width equation

\[
|T^m(W)|=|W|+\#\{\hbox{actual overflows among the first }m\hbox{ steps}\}.
\]

Hence the width lies between the original width and that width plus m. `word_growth_iff_overflow` proves strict growth iff at least one actual overflow occurs. `word_itinerary_mem` also identifies that list membership with an actual time index less than m.

## Counting every position

The reused `PaperThreeRun.runCount` counts maximal nonempty constant runs. `runs_append_le` proves subadditivity, `runs_le_length` bounds arbitrary pieces by their length, and `runs_middle` proves that a contiguous middle word cannot have more runs than the containing word.

`core_runs` proves that a word whose middle is constant after deleting p positions at each end has at most2p+1 maximal runs. If the word is shorter than2p, the length bound directly covers it. Otherwise its two end pieces have at most p runs each and its constant middle has at most one. No subtraction is used as if a short interval had positive remaining length.

For p=2m, `cores_count` applies this to each original marked interval at its original indices. Each contributes at most4m+1 runs. Every unmarked original position is covered by the defect budget B. `cores_whole_count` adds the final output suffix beyond the original total width; its length is exactly the width increase and is at most m. Combining these bounds gives the exact source constant B+(4m+1)r+m.

## Growing-return obstruction

`alternating_runs` proves that any finite word whose adjacent symbols differ has as many maximal constant runs as positions. `alternating_subword_bound` transports this lower bound into the complete containing word.

`growing_return_band_bound` assumes only an initial partition, positive total output length growth and an actual output factorization. It concludes that every unequal-adjacent output segment has length at most B+(4m+1)r+m. This includes every primitive period-two segment.

`no_unbounded_alternating_return` quantifies a whole parameterized family and derives a contradiction if those output segment lengths are unbounded while r,B,m stay fixed. Its hypotheses do not fix band phases, band order, segment location or overflow itinerary. It therefore covers the source's stated rotation, permutation and variable-clock qualifications.

## Positive ordinary decimal orbits

`ordinary_word_iter` and `ordinary_word_itinerary` connect the finite-word model to the original canonical pair word of every ordinary integer iterate. The five-step carry theorem is reused from `PaperLowCenters.five_step_overflow`; the new package does not duplicate its width-growth proof. The exact list/index bridge in `PaperSaturated612.ordinary_folded_clock` identifies every carry in that theorem with the terminal carry computed here. Positive integers have positive canonical pair-word width, which supplies the original admissibility hypothesis.

`ordinary_five_overflow` thus proves that every positive integer's next five ordinary steps contain an actual overflow. `sharp_five_clock` checks the exact clock list `[false,false,false,false,true]` starting at10. `sharp_five_orbit` kernel-checks all six integers

\[
10,11,22,44,88,176.
\]

`ordinary_five_bound` specializes the finite bound to B+21r+5. `ordinary_eventual_bound` applies it to the actual iterate at time t-5, using positivity and the exact orbit-addition identity. Consequently, if every word of a positive orbit admits the fixed r,B decomposition, every word at time t>=5 has at most B+21r+5 maximal constant runs. `ordinary_eventual_constant_pieces` supplies the actual reduced constant-piece decomposition as well.

## Verification and scope

The package has nine Lean modules and47 registered endpoints. `Main` prints every endpoint's axiom dependencies. All modules compile with Lean4.19.0 using the repository's existing standard-library-only environment. Independent read-only semantic review passed against the complete source theorem and both consequences, including interval parity, all9 carries, exact width and every counting term. All47 printed axiom reports use only propext, Classical.choice and Quot.sound. The repository's official gate and independent kernel replay are required before publication.

This is a theorem about coefficient/column-sum bands. It does not identify periodic digit bands with primitive coefficient bands, exclude every constant-run template, construct an accepted infinite certificate, or settle decimal Lychrel existence. The exact remaining claims are preserved separately in the coverage audit.
