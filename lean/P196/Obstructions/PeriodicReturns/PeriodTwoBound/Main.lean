import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Ordinary
import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Intervals

/-! REPORT_204 Theorem4: the complete finite bound, return obstruction,
and ordinary-orbit consequence with actual computed carries. -/

#print axioms PaperPeriodTwoBound.periodic_interval_iff
#print axioms PaperPeriodTwoBound.periodic_left
#print axioms PaperPeriodTwoBound.periodic_right
#print axioms PaperPeriodTwoBound.left_agree_two
#print axioms PaperPeriodTwoBound.right_agree_two
#print axioms PaperPeriodTwoBound.neutral_left
#print axioms PaperPeriodTwoBound.neutral_right
#print axioms PaperPeriodTwoBound.constant_step
#print axioms PaperPeriodTwoBound.periodic_local_output
#print axioms PaperPeriodTwoBound.periodic_step
#print axioms PaperPeriodTwoBound.constant_run
#print axioms PaperPeriodTwoBound.periodic_run
#print axioms PaperPeriodTwoBound.overflow_run
#print axioms PaperPeriodTwoBound.overflows_pos_iff
#print axioms PaperPeriodTwoBound.word_step_profile
#print axioms PaperPeriodTwoBound.word_step_valid
#print axioms PaperPeriodTwoBound.word_step_width
#print axioms PaperPeriodTwoBound.word_iter_valid
#print axioms PaperPeriodTwoBound.word_itinerary_length
#print axioms PaperPeriodTwoBound.word_run
#print axioms PaperPeriodTwoBound.word_width
#print axioms PaperPeriodTwoBound.word_width_bounds
#print axioms PaperPeriodTwoBound.word_growth_iff_overflow
#print axioms PaperPeriodTwoBound.word_itinerary_mem
#print axioms PaperPeriodTwoBound.word_constant_core
#print axioms PaperPeriodTwoBound.ordinary_word_iter
#print axioms PaperPeriodTwoBound.ordinary_word_itinerary
#print axioms PaperPeriodTwoBound.runs_le_length
#print axioms PaperPeriodTwoBound.runs_append_le
#print axioms PaperPeriodTwoBound.runs_middle
#print axioms PaperPeriodTwoBound.core_runs
#print axioms PaperPeriodTwoBound.alternating_runs
#print axioms PaperPeriodTwoBound.alternating_subword_bound
#print axioms PaperPeriodTwoBound.periodic_parts_run
#print axioms PaperPeriodTwoBound.cores_count
#print axioms PaperPeriodTwoBound.cores_whole_count
#print axioms PaperPeriodTwoBound.finite_word_bound_exact
#print axioms PaperPeriodTwoBound.finite_word_bound
#print axioms PaperPeriodTwoBound.finite_word_constant_pieces
#print axioms PaperPeriodTwoBound.growing_return_band_bound
#print axioms PaperPeriodTwoBound.no_unbounded_alternating_return
#print axioms PaperPeriodTwoBound.ordinary_five_overflow
#print axioms PaperPeriodTwoBound.ordinary_five_bound
#print axioms PaperPeriodTwoBound.ordinary_eventual_bound
#print axioms PaperPeriodTwoBound.ordinary_eventual_constant_pieces
#print axioms PaperPeriodTwoBound.sharp_five_clock
#print axioms PaperPeriodTwoBound.sharp_five_orbit
