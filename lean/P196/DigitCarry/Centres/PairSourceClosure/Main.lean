import P196.DigitCarry.Centres.PairSourceClosure.Return

/-! Complete mathematical scope of Agent3PairSourceClosure: physical
pair alphabets, exact unbounded relaxation, and the actual rec2 defect
exclusion. Reachable relaxed residues are not asserted to be centres. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux Agent120.Neutral LatticeBand

theorem ordinary_return_defect_exclusion (seed L T k o r : Nat)
    (h : Rec2OrbitReturn seed L T k) (ho : o=1 ∨ o=3)
    (hlen : (digits 10 seed).length=400+o+96*r) :
    (weightedWindow 10
      (fun i=>coeffField (orbitPairs 10 seed 0) i-rec2P 0 (i-11))
      L (halfLength (orbitPairs 10 seed 0)))%11≠8 := by
  rw [←defect_as_window]
  apply rec2_defect_exclusion seed L T k o r h ho
  simpa only [orbitPairs,length_pairs,orbitDigits,orbit] using hlen

end PaperPairSourceClosure

#print axioms PaperPairSourceClosure.even_alphabet_parameters
#print axioms PaperPairSourceClosure.odd_alphabet_parameters
#print axioms PaperPairSourceClosure.alphabet_counts
#print axioms PaperPairSourceClosure.alphabet_covers_mod9
#print axioms PaperPairSourceClosure.odd_alphabet_covers_mod11
#print axioms PaperPairSourceClosure.even_alphabet_mod11
#print axioms PaperPairSourceClosure.physical_even_pair
#print axioms PaperPairSourceClosure.physical_odd_pair
#print axioms PaperPairSourceClosure.ordinary_odd_middle
#print axioms PaperPairSourceClosure.ordinary_pair_alphabet
#print axioms PaperPairSourceClosure.scaled_alphabet_mod11
#print axioms PaperPairSourceClosure.sourceStep_exact
#print axioms PaperPairSourceClosure.relaxed_exact
#print axioms PaperPairSourceClosure.relaxed_nodup
#print axioms PaperPairSourceClosure.relaxed_list
#print axioms PaperPairSourceClosure.relaxed_count
#print axioms PaperPairSourceClosure.rec2_relaxed_count
#print axioms PaperPairSourceClosure.rec2_even_all_residues
#print axioms PaperPairSourceClosure.exact_exterior_source_next
#print axioms PaperPairSourceClosure.ordinary_exterior_source_exact
#print axioms PaperPairSourceClosure.ordinary_pair_charge
#print axioms PaperPairSourceClosure.background_run_zero
#print axioms PaperPairSourceClosure.background_upper_laps
#print axioms PaperPairSourceClosure.local_source_balance
#print axioms PaperPairSourceClosure.obstruction_cut_invariant
#print axioms PaperPairSourceClosure.obstruction_upper_laps
#print axioms PaperPairSourceClosure.rec2_obstruction_constant
#print axioms PaperPairSourceClosure.defect_as_window
#print axioms PaperPairSourceClosure.defect_cut_independent
#print axioms PaperPairSourceClosure.ordinary_pair_transfer
#print axioms PaperPairSourceClosure.ordinary_even_pair_exclusion
#print axioms PaperPairSourceClosure.ordinary_source_relaxed
#print axioms PaperPairSourceClosure.returned_source_relaxed
#print axioms PaperPairSourceClosure.final_pair_exterior
#print axioms PaperPairSourceClosure.final_pair_power
#print axioms PaperPairSourceClosure.last_pair_defect_constant
#print axioms PaperPairSourceClosure.rec2_odd_defect_exclusion
#print axioms PaperPairSourceClosure.rec2_defect_exclusion
#print axioms PaperPairSourceClosure.rec2_source_classification
#print axioms PaperPairSourceClosure.ordinary_return_defect_exclusion
