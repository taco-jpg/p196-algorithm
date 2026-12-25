import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0284_search_false :
    search (⟨4,10,0,7,15,7,1,0,1,1,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0290_search_false :
    search (⟨4,12,5,7,15,7,1,1,0,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0293_search_false :
    search (⟨4,12,5,7,15,5,1,1,1,0,0,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0294_search_false :
    search (⟨4,12,5,7,15,6,1,1,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0295_search_false :
    search (⟨4,12,5,7,15,7,1,1,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0308_search_false :
    search (⟨6,12,4,9,9,5,0,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0309_search_false :
    search (⟨6,12,4,9,9,6,0,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0310_search_false :
    search (⟨6,12,4,9,9,7,0,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0326_search_false :
    search (⟨6,14,8,17,16,12,0,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0327_search_false :
    search (⟨6,14,8,17,16,13,0,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0328_search_false :
    search (⟨6,14,8,17,16,14,0,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0329_search_false :
    search (⟨6,14,8,17,16,12,0,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0330_search_false :
    search (⟨6,14,8,17,16,13,0,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0331_search_false :
    search (⟨6,14,8,17,16,14,0,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0336_search_false :
    search (⟨6,12,4,9,9,5,1,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0337_search_false :
    search (⟨6,12,4,9,9,6,1,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(284, (⟨4,10,0,7,15,7,1,0,1,1,1,0,1,0,0,1⟩ : Ports)),
   (290, (⟨4,12,5,7,15,7,1,1,0,0,1,0,1,0,0,1⟩ : Ports)),
   (293, (⟨4,12,5,7,15,5,1,1,1,0,0,0,1,0,0,1⟩ : Ports)),
   (294, (⟨4,12,5,7,15,6,1,1,1,0,1,0,1,0,0,1⟩ : Ports)),
   (295, (⟨4,12,5,7,15,7,1,1,1,0,1,0,1,0,0,1⟩ : Ports)),
   (308, (⟨6,12,4,9,9,5,0,0,1,0,1,0,1,0,1,0⟩ : Ports)),
   (309, (⟨6,12,4,9,9,6,0,0,1,0,1,0,1,0,1,0⟩ : Ports)),
   (310, (⟨6,12,4,9,9,7,0,0,1,0,1,0,1,0,1,0⟩ : Ports)),
   (326, (⟨6,14,8,17,16,12,0,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (327, (⟨6,14,8,17,16,13,0,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (328, (⟨6,14,8,17,16,14,0,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (329, (⟨6,14,8,17,16,12,0,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (330, (⟨6,14,8,17,16,13,0,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (331, (⟨6,14,8,17,16,14,0,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (336, (⟨6,12,4,9,9,5,1,0,1,0,1,0,1,0,1,0⟩ : Ports)),
   (337, (⟨6,12,4,9,9,6,1,0,1,0,1,0,1,0,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0284_search_false
  · subst q
    exact case_0290_search_false
  · subst q
    exact case_0293_search_false
  · subst q
    exact case_0294_search_false
  · subst q
    exact case_0295_search_false
  · subst q
    exact case_0308_search_false
  · subst q
    exact case_0309_search_false
  · subst q
    exact case_0310_search_false
  · subst q
    exact case_0326_search_false
  · subst q
    exact case_0327_search_false
  · subst q
    exact case_0328_search_false
  · subst q
    exact case_0329_search_false
  · subst q
    exact case_0330_search_false
  · subst q
    exact case_0331_search_false
  · subst q
    exact case_0336_search_false
  · subst q
    exact case_0337_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch04
