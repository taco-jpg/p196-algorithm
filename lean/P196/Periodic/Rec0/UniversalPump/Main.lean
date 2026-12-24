import P196.Periodic.Rec0.UniversalPump.Iteration

/-! Public endpoints for the attributed rec0 universal insertion theorem and
its single-reference-return criterion. The required raw return is not supplied. -/
namespace P8UniversalPump
open Agent120.Neutral

/-- The concrete 240-step, three-tile constructive target is sufficient once
one complete raw return has been proved. This theorem does not provide C. -/
theorem t240_return_suffices (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (hret : wordIter 240 (template 0 240 C) = template 0 243 C) :
    0 < val 10 (template 0 240 C) ∧ Lychrel 10 (val 10 (template 0 240 C)) := by
  exact reference_return_lychrel_of_dvd 0 240 240 3 C hC
    (by decide) (by decide) (by decide) hret

end P8UniversalPump

#print axioms P8UniversalPump.rp_marker_transport
#print axioms P8UniversalPump.norm_outer_repetitions
#print axioms P8UniversalPump.pairs_outer_repetitions
#print axioms P8UniversalPump.finite_phase_identities
#print axioms P8UniversalPump.phase_bounds
#print axioms P8UniversalPump.normalization
#print axioms P8UniversalPump.actual_digits
#print axioms P8UniversalPump.actual_pair_step
#print axioms P8UniversalPump.nextCore_bounded
#print axioms P8UniversalPump.nextCore_symmetric
#print axioms P8UniversalPump.template_positive
#print axioms P8UniversalPump.template_safe
#print axioms P8UniversalPump.wordIter_template
#print axioms P8UniversalPump.reference_core_return
#print axioms P8UniversalPump.reference_return_all_widths
#print axioms P8UniversalPump.wordIter_reference_blocks
#print axioms P8UniversalPump.orbit_wordIter
#print axioms P8UniversalPump.reference_return_safe
#print axioms P8UniversalPump.reference_return_lychrel_of_dvd
#print axioms P8UniversalPump.reference_return_exists_lychrel
#print axioms P8UniversalPump.t240_return_suffices
