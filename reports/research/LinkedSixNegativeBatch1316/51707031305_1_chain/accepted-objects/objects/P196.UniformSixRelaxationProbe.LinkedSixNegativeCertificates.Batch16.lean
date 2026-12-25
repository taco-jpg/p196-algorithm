import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1087_search_false :
    search (⟨8,16,14,11,4,11,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1088_search_false :
    search (⟨8,16,14,11,4,12,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1096_search_false :
    search (⟨8,17,16,13,8,8,1,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1126_search_false :
    search (⟨9,8,17,8,17,8,1,1,1,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1130_search_false :
    search (⟨13,4,9,4,9,0,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1131_search_false :
    search (⟨13,4,9,4,9,1,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1132_search_false :
    search (⟨13,4,9,4,9,2,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1136_search_false :
    search (⟨13,4,9,6,13,9,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1137_search_false :
    search (⟨13,4,9,6,13,10,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1138_search_false :
    search (⟨13,4,9,6,13,11,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1139_search_false :
    search (⟨13,4,9,6,13,12,0,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1141_search_false :
    search (⟨13,4,9,9,9,1,0,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1142_search_false :
    search (⟨13,4,9,9,9,2,0,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1143_search_false :
    search (⟨13,4,9,9,9,7,0,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1149_search_false :
    search (⟨13,6,14,10,2,2,0,1,0,1,0,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1150_search_false :
    search (⟨13,6,14,10,2,4,0,1,0,1,0,1,0,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1087, (⟨8,16,14,11,4,11,1,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1088, (⟨8,16,14,11,4,12,1,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1096, (⟨8,17,16,13,8,8,1,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1126, (⟨9,8,17,8,17,8,1,1,1,1,1,1,0,1,0,1⟩ : Ports)),
   (1130, (⟨13,4,9,4,9,0,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1131, (⟨13,4,9,4,9,1,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1132, (⟨13,4,9,4,9,2,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1136, (⟨13,4,9,6,13,9,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1137, (⟨13,4,9,6,13,10,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1138, (⟨13,4,9,6,13,11,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1139, (⟨13,4,9,6,13,12,0,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1141, (⟨13,4,9,9,9,1,0,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1142, (⟨13,4,9,9,9,2,0,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1143, (⟨13,4,9,9,9,7,0,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1149, (⟨13,6,14,10,2,2,0,1,0,1,0,1,0,1,1,0⟩ : Ports)),
   (1150, (⟨13,6,14,10,2,4,0,1,0,1,0,1,0,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1087_search_false
  · subst q
    exact case_1088_search_false
  · subst q
    exact case_1096_search_false
  · subst q
    exact case_1126_search_false
  · subst q
    exact case_1130_search_false
  · subst q
    exact case_1131_search_false
  · subst q
    exact case_1132_search_false
  · subst q
    exact case_1136_search_false
  · subst q
    exact case_1137_search_false
  · subst q
    exact case_1138_search_false
  · subst q
    exact case_1139_search_false
  · subst q
    exact case_1141_search_false
  · subst q
    exact case_1142_search_false
  · subst q
    exact case_1143_search_false
  · subst q
    exact case_1149_search_false
  · subst q
    exact case_1150_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch16
