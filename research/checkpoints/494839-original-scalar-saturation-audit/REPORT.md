# Original scalar audit and saturated-period bridge

## Result

The inspected scalar material does not establish that every non-9/non-18 stock has zero cycle shift. The exact bounded probe is retained without extension. It found no returned marked-profile cycle among the recorded starts and therefore supplies neither a counterexample nor a classification.

A separate existing theorem gives a direct route for the p=4, G=2 question. P196.Agent4.WholeWord.actual_saturated_prefix_return applies to the original whole-word dynamics and proves p%8=0 from actual three-column prefix return and the exact equality 2*finalWidth=2*initialWidth+p. The new source-only attachment connects these premises to a supplied full Candidate return with nonnegative stock shifts.

## Fixed finite probe

- Code: e1ea5457e00f6744abfe6316ddf53f9a9eee1bca.
- Configuration: 235d9bfbd02ec3beb1d00b1aed38904059eea985.
- Result: bd1a3b9733ddf7d37b8579f6cb379a02376be22e.
- Exactly 12,210 starts and 299,151 transition steps.
- At most three initial infinite runs; at most 96 steps, 48 runs, and finite length 48.
- Labels and centers are exactly those in the saved configuration.
- 12,199 trajectories reached a configured bound; zero full cycles were found.
- 200 local transitions were compared to an independent whole-row arithmetic calculation.
- No literal196 occurrence or Lean proof of a global drift classification is claimed.

## Existing results and scope

The all-time alternating-band obstruction in source 5106506dc8bca289169b328fa7c0251a3b1e5d7a retains an actual admissible orbit, alternating F/G clocks, and a fixed spatial cut carrying two adjacent 6/12 columns. It cannot be applied to an arbitrary surviving stock without those exact transports.

The current ScalarPulseChronology.lean Library rendering is a jet-arithmetic draft. Its own introduction leaves the original finite-support transducer-to-jet bridge external and reports no compilation. It provides no qualifying scalar-cap theorem. The rendering is one byte shorter than the file metadata, so no original-byte hash is asserted.

The exact WholeWordBridge source 12b28975d73333d8ed2b4e059582263d0ad9f5ff has the original actual-prefix theorem needed for the narrower p=4 obstruction. Its existing saturation theorem and finite certificate are imported without reproof. Their archived native custody must be retained separately; this audit does not recreate it.

## New source-only composition

Module P196.CarrySwitchOriginalSaturatedPeriodBound has three public endpoints:

1. supplied_saturated_period_divisible_eight: a supplied nondepleting full-profile period at half-growth density satisfies p%8=0.
2. supplied_nondepleting_period_ne_four: such a supplied period cannot equal four.
3. decimal196_supplied_period_at_least_six: the existing literal196 parity theorem then yields p>=6.

The new finite transport reads only the first three expanded letters. Exact finite coordinates remain unchanged; every infinite coordinate has reserve at least three in both rows. Positive rank ensures these letters lie in the actual half-row. The public compositions retain the supplied n and use exact iterPairs_time_add and common_window_width_drift.

Source 42c3234c5223f06ca2ddcacf8d2002e1c650d96f; complete imported-type driver e5a5a698eb4168697bffb27d26c52a773a8f6aae. Both are uncompiled. No actual certificate, full 6-divisibility theorem, or new native result is claimed.

## Remaining scalar question

The unproved local inequality is cycleStockShift c 4 i <= 0 for a surviving ordered 6/12 stock under the full original cap/center interface. The new prefix route avoids requiring that inequality; it does not establish it.
