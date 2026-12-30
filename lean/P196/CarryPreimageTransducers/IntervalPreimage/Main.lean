import P196.CarryPreimageTransducers.IntervalPreimage.Source

/-! Agent16F2ExactIntervalPreimage: the complete all-base algorithmic
theorem, including normalized interval output and original source semantics.
Finite experimental controls and cyclic-SCC assertions are outside scope. -/

namespace P196.PaperIntervalPreimage

theorem exact_interval_algorithm (b : Int) (F : Nat → Frame) (hb : 2 ≤ b)
    (p : Nat) (hv : ∀ j, j < p → (F j).Valid b) :
    (∀ t, t ≤ p → Valid (suffixDomain b F p t) ∧
      Separated (suffixDomain b F p t) ∧
      ∀ x, Contains (suffixDomain b F p t) x ↔
        ∃ X C, X 0 = x ∧ Trajectory b F t (p - t) X C) ∧
    (suffixDomain b F p 0 = [] ↔ ¬∃ X C, Trajectory b F 0 p X C) := by
  refine ⟨?_, full_domain_empty_iff b F hb p hv⟩
  intro t ht
  exact ⟨domain_valid b F hb t (p - t), domain_separated b F t (p - t),
    suffix_domain_exact b F hb p t ht hv⟩

theorem source_algorithm_complete (b p : Nat) (hb : 2 ≤ b)
    (g : Nat → Bool) (s : Nat → PaperRepeated101100Exterior.Port)
    (hv : ∀ t, t < p → PaperRepeated101100Exterior.validPort b (g t) (s t)) :
    Valid (suffixDomain (b : Int) (portFrames g s) p 0) ∧
    Separated (suffixDomain (b : Int) (portFrames g s) p 0) ∧
    (∀ x : Nat, Contains (suffixDomain (b : Int) (portFrames g s) p 0) (x : Int) ↔
      ∃ X C, X 0 = x ∧ LocalTrajectory b p g s X C) ∧
    (suffixDomain (b : Int) (portFrames g s) p 0 = [] ↔
      ¬∃ X C, LocalTrajectory b p g s X C) := by
  exact ⟨domain_valid (b : Int) (portFrames g s) (by omega) 0 (p - 0),
    domain_separated (b : Int) (portFrames g s) 0 (p - 0),
    full_domain_local_iff b p hb g s hv,
    full_domain_local_empty_iff b p hb g s hv⟩

end P196.PaperIntervalPreimage

#print axioms P196.PaperIntervalPreimage.contains_normalize
#print axioms P196.PaperIntervalPreimage.normalize_valid
#print axioms P196.PaperIntervalPreimage.normalize_separated
#print axioms P196.PaperIntervalPreimage.normalize_empty_iff
#print axioms P196.PaperIntervalPreimage.regions_cover
#print axioms P196.PaperIntervalPreimage.region_unique
#print axioms P196.PaperIntervalPreimage.transition_affine
#print axioms P196.PaperIntervalPreimage.demanded_carry_interval
#print axioms P196.PaperIntervalPreimage.affine_inverse_interval
#print axioms P196.PaperIntervalPreimage.contains_preimagePiece
#print axioms P196.PaperIntervalPreimage.preimage_exact
#print axioms P196.PaperIntervalPreimage.preimage_separated
#print axioms P196.PaperIntervalPreimage.terminal_domain
#print axioms P196.PaperIntervalPreimage.suffix_recurrence
#print axioms P196.PaperIntervalPreimage.suffix_domain_exact
#print axioms P196.PaperIntervalPreimage.full_domain_empty_iff
#print axioms P196.PaperIntervalPreimage.empty_excludes_closed
#print axioms P196.PaperIntervalPreimage.transition_local_iff
#print axioms P196.PaperIntervalPreimage.full_domain_local_iff
#print axioms P196.PaperIntervalPreimage.full_domain_local_empty_iff
#print axioms P196.PaperIntervalPreimage.actual_path_start_mem
#print axioms P196.PaperIntervalPreimage.empty_excludes_actual_path
#print axioms P196.PaperIntervalPreimage.positionColumn_start_mem
#print axioms P196.PaperIntervalPreimage.empty_excludes_positionEdge
#print axioms P196.PaperIntervalPreimage.exact_interval_algorithm
#print axioms P196.PaperIntervalPreimage.source_algorithm_complete
