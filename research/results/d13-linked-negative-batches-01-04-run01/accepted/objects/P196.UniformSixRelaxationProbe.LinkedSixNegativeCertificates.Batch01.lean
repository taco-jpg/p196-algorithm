import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0077_search_false :
    search (⟨2,4,8,17,16,13,0,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0078_search_false :
    search (⟨2,4,8,17,16,14,0,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0095_search_false :
    search (⟨2,4,8,16,14,11,0,0,1,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0096_search_false :
    search (⟨2,4,8,16,14,12,0,0,1,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0123_search_false :
    search (⟨2,6,13,4,9,0,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0124_search_false :
    search (⟨2,6,13,4,9,1,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0125_search_false :
    search (⟨2,6,13,4,9,2,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0126_search_false :
    search (⟨2,6,13,4,9,4,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0127_search_false :
    search (⟨2,6,13,4,9,5,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0128_search_false :
    search (⟨2,6,13,4,9,6,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0129_search_false :
    search (⟨2,6,13,4,9,7,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0130_search_false :
    search (⟨2,6,13,4,9,9,0,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0140_search_false :
    search (⟨2,8,17,16,14,9,0,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0141_search_false :
    search (⟨2,8,17,16,14,10,0,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0142_search_false :
    search (⟨2,8,17,16,14,11,0,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0143_search_false :
    search (⟨2,8,17,16,14,12,0,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(77, (⟨2,4,8,17,16,13,0,0,0,1,1,0,0,0,1,1⟩ : Ports)),
   (78, (⟨2,4,8,17,16,14,0,0,0,1,1,0,0,0,1,1⟩ : Ports)),
   (95, (⟨2,4,8,16,14,11,0,0,1,1,1,0,0,0,1,1⟩ : Ports)),
   (96, (⟨2,4,8,16,14,12,0,0,1,1,1,0,0,0,1,1⟩ : Ports)),
   (123, (⟨2,6,13,4,9,0,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (124, (⟨2,6,13,4,9,1,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (125, (⟨2,6,13,4,9,2,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (126, (⟨2,6,13,4,9,4,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (127, (⟨2,6,13,4,9,5,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (128, (⟨2,6,13,4,9,6,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (129, (⟨2,6,13,4,9,7,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (130, (⟨2,6,13,4,9,9,0,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (140, (⟨2,8,17,16,14,9,0,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (141, (⟨2,8,17,16,14,10,0,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (142, (⟨2,8,17,16,14,11,0,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (143, (⟨2,8,17,16,14,12,0,1,0,1,0,0,0,1,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0077_search_false
  · subst q
    exact case_0078_search_false
  · subst q
    exact case_0095_search_false
  · subst q
    exact case_0096_search_false
  · subst q
    exact case_0123_search_false
  · subst q
    exact case_0124_search_false
  · subst q
    exact case_0125_search_false
  · subst q
    exact case_0126_search_false
  · subst q
    exact case_0127_search_false
  · subst q
    exact case_0128_search_false
  · subst q
    exact case_0129_search_false
  · subst q
    exact case_0130_search_false
  · subst q
    exact case_0140_search_false
  · subst q
    exact case_0141_search_false
  · subst q
    exact case_0142_search_false
  · subst q
    exact case_0143_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch01
