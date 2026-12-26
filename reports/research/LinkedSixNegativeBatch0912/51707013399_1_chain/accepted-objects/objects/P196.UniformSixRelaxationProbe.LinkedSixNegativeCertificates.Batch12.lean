import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0771_search_false :
    search (⟨17,8,17,13,7,12,0,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0772_search_false :
    search (⟨17,8,17,13,7,13,0,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0773_search_false :
    search (⟨17,8,17,13,7,14,0,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0781_search_false :
    search (⟨17,8,17,16,14,11,0,0,1,1,1,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0782_search_false :
    search (⟨17,8,17,16,14,12,0,0,1,1,1,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0783_search_false :
    search (⟨17,8,17,17,16,12,0,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0784_search_false :
    search (⟨17,8,17,17,16,13,0,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0785_search_false :
    search (⟨17,8,17,17,16,14,0,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0795_search_false :
    search (⟨17,8,17,13,7,13,1,0,0,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0797_search_false :
    search (⟨17,8,17,13,7,17,1,0,0,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0812_search_false :
    search (⟨17,8,17,13,7,12,1,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0813_search_false :
    search (⟨17,8,17,13,7,13,1,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0814_search_false :
    search (⟨17,8,17,13,7,14,1,0,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0822_search_false :
    search (⟨17,8,17,16,14,11,1,0,1,1,1,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0823_search_false :
    search (⟨17,8,17,16,14,12,1,0,1,1,1,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0824_search_false :
    search (⟨17,8,17,17,16,12,1,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(771, (⟨17,8,17,13,7,12,0,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (772, (⟨17,8,17,13,7,13,0,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (773, (⟨17,8,17,13,7,14,0,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (781, (⟨17,8,17,16,14,11,0,0,1,1,1,1,0,1,1,1⟩ : Ports)),
   (782, (⟨17,8,17,16,14,12,0,0,1,1,1,1,0,1,1,1⟩ : Ports)),
   (783, (⟨17,8,17,17,16,12,0,0,1,1,0,1,0,1,1,1⟩ : Ports)),
   (784, (⟨17,8,17,17,16,13,0,0,1,1,0,1,0,1,1,1⟩ : Ports)),
   (785, (⟨17,8,17,17,16,14,0,0,1,1,0,1,0,1,1,1⟩ : Ports)),
   (795, (⟨17,8,17,13,7,13,1,0,0,0,1,1,0,1,1,0⟩ : Ports)),
   (797, (⟨17,8,17,13,7,17,1,0,0,0,1,1,0,1,1,0⟩ : Ports)),
   (812, (⟨17,8,17,13,7,12,1,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (813, (⟨17,8,17,13,7,13,1,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (814, (⟨17,8,17,13,7,14,1,0,1,0,1,1,0,1,1,0⟩ : Ports)),
   (822, (⟨17,8,17,16,14,11,1,0,1,1,1,1,0,1,1,1⟩ : Ports)),
   (823, (⟨17,8,17,16,14,12,1,0,1,1,1,1,0,1,1,1⟩ : Ports)),
   (824, (⟨17,8,17,17,16,12,1,0,1,1,0,1,0,1,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0771_search_false
  · subst q
    exact case_0772_search_false
  · subst q
    exact case_0773_search_false
  · subst q
    exact case_0781_search_false
  · subst q
    exact case_0782_search_false
  · subst q
    exact case_0783_search_false
  · subst q
    exact case_0784_search_false
  · subst q
    exact case_0785_search_false
  · subst q
    exact case_0795_search_false
  · subst q
    exact case_0797_search_false
  · subst q
    exact case_0812_search_false
  · subst q
    exact case_0813_search_false
  · subst q
    exact case_0814_search_false
  · subst q
    exact case_0822_search_false
  · subst q
    exact case_0823_search_false
  · subst q
    exact case_0824_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch12
