import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0224_search_false :
    search (⟨2,6,13,4,9,4,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0225_search_false :
    search (⟨2,6,13,4,9,5,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0226_search_false :
    search (⟨2,6,13,4,9,6,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0227_search_false :
    search (⟨2,6,13,4,9,7,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0228_search_false :
    search (⟨2,6,13,4,9,9,1,1,1,0,1,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0238_search_false :
    search (⟨2,8,17,16,14,9,1,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0239_search_false :
    search (⟨2,8,17,16,14,10,1,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0240_search_false :
    search (⟨2,8,17,16,14,11,1,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0241_search_false :
    search (⟨2,8,17,16,14,12,1,1,0,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0258_search_false :
    search (⟨4,10,0,5,10,10,0,0,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0264_search_false :
    search (⟨4,10,0,7,15,7,0,0,1,1,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0270_search_false :
    search (⟨4,12,5,7,15,7,0,1,0,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0273_search_false :
    search (⟨4,12,5,7,15,5,0,1,1,0,0,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0274_search_false :
    search (⟨4,12,5,7,15,6,0,1,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0275_search_false :
    search (⟨4,12,5,7,15,7,0,1,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0278_search_false :
    search (⟨4,10,0,5,10,10,1,0,1,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(224, (⟨2,6,13,4,9,4,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (225, (⟨2,6,13,4,9,5,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (226, (⟨2,6,13,4,9,6,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (227, (⟨2,6,13,4,9,7,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (228, (⟨2,6,13,4,9,9,1,1,1,0,1,0,0,1,0,0⟩ : Ports)),
   (238, (⟨2,8,17,16,14,9,1,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (239, (⟨2,8,17,16,14,10,1,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (240, (⟨2,8,17,16,14,11,1,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (241, (⟨2,8,17,16,14,12,1,1,0,1,0,0,0,1,1,1⟩ : Ports)),
   (258, (⟨4,10,0,5,10,10,0,0,1,0,1,0,1,0,0,1⟩ : Ports)),
   (264, (⟨4,10,0,7,15,7,0,0,1,1,1,0,1,0,0,1⟩ : Ports)),
   (270, (⟨4,12,5,7,15,7,0,1,0,0,1,0,1,0,0,1⟩ : Ports)),
   (273, (⟨4,12,5,7,15,5,0,1,1,0,0,0,1,0,0,1⟩ : Ports)),
   (274, (⟨4,12,5,7,15,6,0,1,1,0,1,0,1,0,0,1⟩ : Ports)),
   (275, (⟨4,12,5,7,15,7,0,1,1,0,1,0,1,0,0,1⟩ : Ports)),
   (278, (⟨4,10,0,5,10,10,1,0,1,0,1,0,1,0,0,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0224_search_false
  · subst q
    exact case_0225_search_false
  · subst q
    exact case_0226_search_false
  · subst q
    exact case_0227_search_false
  · subst q
    exact case_0228_search_false
  · subst q
    exact case_0238_search_false
  · subst q
    exact case_0239_search_false
  · subst q
    exact case_0240_search_false
  · subst q
    exact case_0241_search_false
  · subst q
    exact case_0258_search_false
  · subst q
    exact case_0264_search_false
  · subst q
    exact case_0270_search_false
  · subst q
    exact case_0273_search_false
  · subst q
    exact case_0274_search_false
  · subst q
    exact case_0275_search_false
  · subst q
    exact case_0278_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch03
