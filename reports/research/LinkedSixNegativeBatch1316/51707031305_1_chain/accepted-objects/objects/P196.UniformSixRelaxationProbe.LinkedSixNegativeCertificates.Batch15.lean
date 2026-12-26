import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1022_search_false :
    search (⟨8,16,14,11,4,11,0,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1023_search_false :
    search (⟨8,16,14,11,4,12,0,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1031_search_false :
    search (⟨8,17,16,13,8,8,0,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1032_search_false :
    search (⟨8,12,5,12,6,12,1,0,0,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1033_search_false :
    search (⟨8,12,5,12,6,14,1,0,0,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1034_search_false :
    search (⟨8,12,5,12,6,12,1,0,0,1,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1035_search_false :
    search (⟨8,12,5,12,6,16,1,0,0,1,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1042_search_false :
    search (⟨8,12,5,10,2,6,1,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1043_search_false :
    search (⟨8,12,5,10,2,8,1,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1057_search_false :
    search (⟨8,13,7,12,6,6,1,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1063_search_false :
    search (⟨8,16,14,9,0,7,1,1,0,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1064_search_false :
    search (⟨8,16,14,9,0,1,1,1,0,1,1,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1069_search_false :
    search (⟨8,16,14,11,4,11,1,1,0,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1077_search_false :
    search (⟨8,16,14,9,0,0,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1085_search_false :
    search (⟨8,16,14,11,4,9,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1086_search_false :
    search (⟨8,16,14,11,4,10,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1022, (⟨8,16,14,11,4,11,0,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1023, (⟨8,16,14,11,4,12,0,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1031, (⟨8,17,16,13,8,8,0,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1032, (⟨8,12,5,12,6,12,1,0,0,1,0,0,1,0,1,0⟩ : Ports)),
   (1033, (⟨8,12,5,12,6,14,1,0,0,1,0,0,1,0,1,0⟩ : Ports)),
   (1034, (⟨8,12,5,12,6,12,1,0,0,1,1,0,1,0,1,0⟩ : Ports)),
   (1035, (⟨8,12,5,12,6,16,1,0,0,1,1,0,1,0,1,0⟩ : Ports)),
   (1042, (⟨8,12,5,10,2,6,1,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (1043, (⟨8,12,5,10,2,8,1,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (1057, (⟨8,13,7,12,6,6,1,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (1063, (⟨8,16,14,9,0,7,1,1,0,1,0,0,1,1,1,0⟩ : Ports)),
   (1064, (⟨8,16,14,9,0,1,1,1,0,1,1,0,1,1,1,0⟩ : Ports)),
   (1069, (⟨8,16,14,11,4,11,1,1,0,1,0,0,1,1,1,0⟩ : Ports)),
   (1077, (⟨8,16,14,9,0,0,1,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1085, (⟨8,16,14,11,4,9,1,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1086, (⟨8,16,14,11,4,10,1,1,1,1,0,0,1,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1022_search_false
  · subst q
    exact case_1023_search_false
  · subst q
    exact case_1031_search_false
  · subst q
    exact case_1032_search_false
  · subst q
    exact case_1033_search_false
  · subst q
    exact case_1034_search_false
  · subst q
    exact case_1035_search_false
  · subst q
    exact case_1042_search_false
  · subst q
    exact case_1043_search_false
  · subst q
    exact case_1057_search_false
  · subst q
    exact case_1063_search_false
  · subst q
    exact case_1064_search_false
  · subst q
    exact case_1069_search_false
  · subst q
    exact case_1077_search_false
  · subst q
    exact case_1085_search_false
  · subst q
    exact case_1086_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch15
