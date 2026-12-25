import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0825_search_false :
    search (⟨17,8,17,17,16,13,1,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0826_search_false :
    search (⟨17,8,17,17,16,14,1,0,1,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0847_search_false :
    search (⟨0,8,17,8,17,8,0,1,1,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0860_search_false :
    search (⟨0,8,17,8,17,8,1,1,1,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0875_search_false :
    search (⟨4,4,9,4,9,0,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0877_search_false :
    search (⟨4,4,9,4,9,1,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0878_search_false :
    search (⟨4,4,9,4,9,2,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0882_search_false :
    search (⟨4,4,9,6,13,9,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0884_search_false :
    search (⟨4,4,9,6,13,10,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0885_search_false :
    search (⟨4,4,9,6,13,11,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0886_search_false :
    search (⟨4,4,9,6,13,12,0,0,1,0,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0888_search_false :
    search (⟨4,4,9,9,9,1,0,0,1,0,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0889_search_false :
    search (⟨4,4,9,9,9,2,0,0,1,0,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0890_search_false :
    search (⟨4,4,9,9,9,7,0,0,1,0,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0904_search_false :
    search (⟨4,9,9,2,6,16,0,0,1,1,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_0924_search_false :
    search (⟨4,9,9,2,6,16,1,0,1,1,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(825, (⟨17,8,17,17,16,13,1,0,1,1,0,1,0,1,1,1⟩ : Ports)),
   (826, (⟨17,8,17,17,16,14,1,0,1,1,0,1,0,1,1,1⟩ : Ports)),
   (847, (⟨0,8,17,8,17,8,0,1,1,1,1,0,0,1,0,1⟩ : Ports)),
   (860, (⟨0,8,17,8,17,8,1,1,1,1,1,0,0,1,0,1⟩ : Ports)),
   (875, (⟨4,4,9,4,9,0,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (877, (⟨4,4,9,4,9,1,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (878, (⟨4,4,9,4,9,2,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (882, (⟨4,4,9,6,13,9,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (884, (⟨4,4,9,6,13,10,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (885, (⟨4,4,9,6,13,11,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (886, (⟨4,4,9,6,13,12,0,0,1,0,1,0,0,0,0,1⟩ : Ports)),
   (888, (⟨4,4,9,9,9,1,0,0,1,0,1,0,0,0,1,1⟩ : Ports)),
   (889, (⟨4,4,9,9,9,2,0,0,1,0,1,0,0,0,1,1⟩ : Ports)),
   (890, (⟨4,4,9,9,9,7,0,0,1,0,1,0,0,0,1,1⟩ : Ports)),
   (904, (⟨4,9,9,2,6,16,0,0,1,1,1,0,1,0,0,0⟩ : Ports)),
   (924, (⟨4,9,9,2,6,16,1,0,1,1,1,0,1,0,0,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0825_search_false
  · subst q
    exact case_0826_search_false
  · subst q
    exact case_0847_search_false
  · subst q
    exact case_0860_search_false
  · subst q
    exact case_0875_search_false
  · subst q
    exact case_0877_search_false
  · subst q
    exact case_0878_search_false
  · subst q
    exact case_0882_search_false
  · subst q
    exact case_0884_search_false
  · subst q
    exact case_0885_search_false
  · subst q
    exact case_0886_search_false
  · subst q
    exact case_0888_search_false
  · subst q
    exact case_0889_search_false
  · subst q
    exact case_0890_search_false
  · subst q
    exact case_0904_search_false
  · subst q
    exact case_0924_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch13
