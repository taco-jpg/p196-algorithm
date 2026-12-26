import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0148_search_false :
    search (⟨2,8,17,12,5,12,0,1,1,0,0,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0149_search_false :
    search (⟨2,8,17,12,5,9,0,1,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0150_search_false :
    search (⟨2,8,17,12,5,10,0,1,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0151_search_false :
    search (⟨2,8,17,12,5,11,0,1,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0152_search_false :
    search (⟨2,8,17,12,5,12,0,1,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0160_search_false :
    search (⟨2,4,8,13,7,13,1,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0161_search_false :
    search (⟨2,4,8,13,7,14,1,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0162_search_false :
    search (⟨2,4,8,13,7,17,1,0,0,0,1,0,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0174_search_false :
    search (⟨2,4,8,17,16,12,1,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0175_search_false :
    search (⟨2,4,8,17,16,13,1,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0176_search_false :
    search (⟨2,4,8,17,16,14,1,0,0,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0193_search_false :
    search (⟨2,4,8,16,14,11,1,0,1,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0194_search_false :
    search (⟨2,4,8,16,14,12,1,0,1,1,1,0,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0221_search_false :
    search (⟨2,6,13,4,9,0,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0222_search_false :
    search (⟨2,6,13,4,9,1,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0223_search_false :
    search (⟨2,6,13,4,9,2,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(148, (⟨2,8,17,12,5,12,0,1,1,0,0,0,0,1,1,0⟩ : Ports)),
   (149, (⟨2,8,17,12,5,9,0,1,1,0,1,0,0,1,1,0⟩ : Ports)),
   (150, (⟨2,8,17,12,5,10,0,1,1,0,1,0,0,1,1,0⟩ : Ports)),
   (151, (⟨2,8,17,12,5,11,0,1,1,0,1,0,0,1,1,0⟩ : Ports)),
   (152, (⟨2,8,17,12,5,12,0,1,1,0,1,0,0,1,1,0⟩ : Ports)),
   (160, (⟨2,4,8,13,7,13,1,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (161, (⟨2,4,8,13,7,14,1,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (162, (⟨2,4,8,13,7,17,1,0,0,0,1,0,0,0,1,0⟩ : Ports)),
   (174, (⟨2,4,8,17,16,12,1,0,0,1,1,0,0,0,1,1⟩ : Ports)),
   (175, (⟨2,4,8,17,16,13,1,0,0,1,1,0,0,0,1,1⟩ : Ports)),
   (176, (⟨2,4,8,17,16,14,1,0,0,1,1,0,0,0,1,1⟩ : Ports)),
   (193, (⟨2,4,8,16,14,11,1,0,1,1,1,0,0,0,1,1⟩ : Ports)),
   (194, (⟨2,4,8,16,14,12,1,0,1,1,1,0,0,0,1,1⟩ : Ports)),
   (221, (⟨2,6,13,4,9,0,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (222, (⟨2,6,13,4,9,1,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (223, (⟨2,6,13,4,9,2,1,1,1,0,1,0,0,1,0,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0148_search_false
  · subst q
    exact case_0149_search_false
  · subst q
    exact case_0150_search_false
  · subst q
    exact case_0151_search_false
  · subst q
    exact case_0152_search_false
  · subst q
    exact case_0160_search_false
  · subst q
    exact case_0161_search_false
  · subst q
    exact case_0162_search_false
  · subst q
    exact case_0174_search_false
  · subst q
    exact case_0175_search_false
  · subst q
    exact case_0176_search_false
  · subst q
    exact case_0193_search_false
  · subst q
    exact case_0194_search_false
  · subst q
    exact case_0221_search_false
  · subst q
    exact case_0222_search_false
  · subst q
    exact case_0223_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch02
