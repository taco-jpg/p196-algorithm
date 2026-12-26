import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1618_search_false :
    search (⟨14,10,2,6,13,6,0,1,0,1,0,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1644_search_false :
    search (⟨14,9,0,0,0,5,1,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1658_search_false :
    search (⟨14,10,2,2,4,9,1,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1662_search_false :
    search (⟨14,10,2,4,8,17,1,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1665_search_false :
    search (⟨14,10,2,6,13,6,1,1,0,1,0,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1720_search_false :
    search (⟨15,5,11,4,8,17,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1723_search_false :
    search (⟨15,5,11,6,13,6,0,1,1,1,0,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1739_search_false :
    search (⟨16,13,8,8,17,17,0,1,0,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1749_search_false :
    search (⟨16,13,8,8,17,17,1,1,0,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1753_search_false :
    search (⟨17,7,15,6,14,4,0,1,1,1,0,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1754_search_false :
    search (⟨17,7,15,6,14,5,0,1,1,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1768_search_false :
    search (⟨17,8,17,8,17,17,0,1,1,0,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1775_search_false :
    search (⟨17,8,17,8,17,17,1,1,1,0,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1618, (⟨14,10,2,6,13,6,0,1,0,1,0,1,1,0,0,1⟩ : Ports)),
   (1644, (⟨14,9,0,0,0,5,1,1,0,0,1,1,1,0,0,0⟩ : Ports)),
   (1658, (⟨14,10,2,2,4,9,1,1,0,0,1,1,1,0,0,0⟩ : Ports)),
   (1662, (⟨14,10,2,4,8,17,1,1,0,0,1,1,1,0,0,0⟩ : Ports)),
   (1665, (⟨14,10,2,6,13,6,1,1,0,1,0,1,1,0,0,1⟩ : Ports)),
   (1720, (⟨15,5,11,4,8,17,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (1723, (⟨15,5,11,6,13,6,0,1,1,1,0,1,0,1,0,1⟩ : Ports)),
   (1739, (⟨16,13,8,8,17,17,0,1,0,0,1,1,1,0,0,1⟩ : Ports)),
   (1749, (⟨16,13,8,8,17,17,1,1,0,0,1,1,1,0,0,1⟩ : Ports)),
   (1753, (⟨17,7,15,6,14,4,0,1,1,1,0,1,0,1,0,1⟩ : Ports)),
   (1754, (⟨17,7,15,6,14,5,0,1,1,1,1,1,0,1,0,1⟩ : Ports)),
   (1768, (⟨17,8,17,8,17,17,0,1,1,0,1,1,0,1,0,1⟩ : Ports)),
   (1775, (⟨17,8,17,8,17,17,1,1,1,0,1,1,0,1,0,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1618_search_false
  · subst q
    exact case_1644_search_false
  · subst q
    exact case_1658_search_false
  · subst q
    exact case_1662_search_false
  · subst q
    exact case_1665_search_false
  · subst q
    exact case_1720_search_false
  · subst q
    exact case_1723_search_false
  · subst q
    exact case_1739_search_false
  · subst q
    exact case_1749_search_false
  · subst q
    exact case_1753_search_false
  · subst q
    exact case_1754_search_false
  · subst q
    exact case_1768_search_false
  · subst q
    exact case_1775_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch23
