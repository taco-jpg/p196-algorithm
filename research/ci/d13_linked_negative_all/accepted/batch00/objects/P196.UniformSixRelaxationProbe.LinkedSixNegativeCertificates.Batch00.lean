import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0010_search_false :
    search (⟨0,0,0,7,15,7,0,0,0,1,1,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0018_search_false :
    search (⟨0,0,0,7,15,6,0,0,1,1,0,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0019_search_false :
    search (⟨0,0,0,7,15,7,0,0,1,1,0,0,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0030_search_false :
    search (⟨0,7,14,8,17,7,1,0,1,0,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0032_search_false :
    search (⟨0,7,14,8,17,8,1,0,1,0,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0049_search_false :
    search (⟨2,2,4,9,9,5,0,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0053_search_false :
    search (⟨2,2,4,9,9,0,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0054_search_false :
    search (⟨2,2,4,9,9,1,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0055_search_false :
    search (⟨2,2,4,9,9,2,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0056_search_false :
    search (⟨2,2,4,9,9,4,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0057_search_false :
    search (⟨2,2,4,9,9,5,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0058_search_false :
    search (⟨2,2,4,9,9,6,0,0,1,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0065_search_false :
    search (⟨2,4,8,13,7,13,0,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0066_search_false :
    search (⟨2,4,8,13,7,14,0,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0067_search_false :
    search (⟨2,4,8,13,7,17,0,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0076_search_false :
    search (⟨2,4,8,17,16,12,0,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(10, (⟨0,0,0,7,15,7,0,0,0,1,1,0,0,0,0,1⟩ : Ports)),
   (18, (⟨0,0,0,7,15,6,0,0,1,1,0,0,0,0,0,1⟩ : Ports)),
   (19, (⟨0,0,0,7,15,7,0,0,1,1,0,0,0,0,0,1⟩ : Ports)),
   (30, (⟨0,7,14,8,17,7,1,0,1,0,0,0,0,1,0,1⟩ : Ports)),
   (32, (⟨0,7,14,8,17,8,1,0,1,0,1,0,0,1,0,1⟩ : Ports)),
   (49, (⟨2,2,4,9,9,5,0,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (53, (⟨2,2,4,9,9,0,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (54, (⟨2,2,4,9,9,1,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (55, (⟨2,2,4,9,9,2,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (56, (⟨2,2,4,9,9,4,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (57, (⟨2,2,4,9,9,5,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (58, (⟨2,2,4,9,9,6,0,0,1,0,1,0,0,0,1,0⟩ : Ports)),
   (65, (⟨2,4,8,13,7,13,0,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (66, (⟨2,4,8,13,7,14,0,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (67, (⟨2,4,8,13,7,17,0,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (76, (⟨2,4,8,17,16,12,0,0,0,1,1,0,0,0,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0010_search_false
  · subst q
    exact case_0018_search_false
  · subst q
    exact case_0019_search_false
  · subst q
    exact case_0030_search_false
  · subst q
    exact case_0032_search_false
  · subst q
    exact case_0049_search_false
  · subst q
    exact case_0053_search_false
  · subst q
    exact case_0054_search_false
  · subst q
    exact case_0055_search_false
  · subst q
    exact case_0056_search_false
  · subst q
    exact case_0057_search_false
  · subst q
    exact case_0058_search_false
  · subst q
    exact case_0065_search_false
  · subst q
    exact case_0066_search_false
  · subst q
    exact case_0067_search_false
  · subst q
    exact case_0076_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch00
