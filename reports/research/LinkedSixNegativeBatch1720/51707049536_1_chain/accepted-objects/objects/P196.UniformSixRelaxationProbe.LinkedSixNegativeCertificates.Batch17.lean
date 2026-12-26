import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1151_search_false :
    search (⟨13,6,14,10,2,6,0,1,0,1,0,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1152_search_false :
    search (⟨13,6,14,10,2,8,0,1,0,1,0,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1153_search_false :
    search (⟨13,6,14,10,2,4,0,1,0,1,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1157_search_false :
    search (⟨13,9,9,2,6,16,0,0,1,1,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1175_search_false :
    search (⟨13,4,9,4,9,0,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1176_search_false :
    search (⟨13,4,9,4,9,1,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1177_search_false :
    search (⟨13,4,9,4,9,2,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1181_search_false :
    search (⟨13,4,9,6,13,9,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1182_search_false :
    search (⟨13,4,9,6,13,10,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1183_search_false :
    search (⟨13,4,9,6,13,11,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1184_search_false :
    search (⟨13,4,9,6,13,12,1,0,1,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1186_search_false :
    search (⟨13,4,9,9,9,1,1,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1187_search_false :
    search (⟨13,4,9,9,9,2,1,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1188_search_false :
    search (⟨13,4,9,9,9,7,1,0,1,0,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_1191_search_false :
    search (⟨13,9,9,2,6,16,1,0,1,1,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1220_search_false :
    search (⟨14,7,15,5,11,6,0,0,0,1,0,1,0,1,0,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1151, (⟨13,6,14,10,2,6,0,1,0,1,0,1,0,1,1,0⟩ : Ports)),
   (1152, (⟨13,6,14,10,2,8,0,1,0,1,0,1,0,1,1,0⟩ : Ports)),
   (1153, (⟨13,6,14,10,2,4,0,1,0,1,1,1,0,1,1,0⟩ : Ports)),
   (1157, (⟨13,9,9,2,6,16,0,0,1,1,1,1,1,0,0,0⟩ : Ports)),
   (1175, (⟨13,4,9,4,9,0,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1176, (⟨13,4,9,4,9,1,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1177, (⟨13,4,9,4,9,2,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1181, (⟨13,4,9,6,13,9,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1182, (⟨13,4,9,6,13,10,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1183, (⟨13,4,9,6,13,11,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1184, (⟨13,4,9,6,13,12,1,0,1,0,1,1,0,0,0,1⟩ : Ports)),
   (1186, (⟨13,4,9,9,9,1,1,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1187, (⟨13,4,9,9,9,2,1,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1188, (⟨13,4,9,9,9,7,1,0,1,0,1,1,0,0,1,1⟩ : Ports)),
   (1191, (⟨13,9,9,2,6,16,1,0,1,1,1,1,1,0,0,0⟩ : Ports)),
   (1220, (⟨14,7,15,5,11,6,0,0,0,1,0,1,0,1,0,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1151_search_false
  · subst q
    exact case_1152_search_false
  · subst q
    exact case_1153_search_false
  · subst q
    exact case_1157_search_false
  · subst q
    exact case_1175_search_false
  · subst q
    exact case_1176_search_false
  · subst q
    exact case_1177_search_false
  · subst q
    exact case_1181_search_false
  · subst q
    exact case_1182_search_false
  · subst q
    exact case_1183_search_false
  · subst q
    exact case_1184_search_false
  · subst q
    exact case_1186_search_false
  · subst q
    exact case_1187_search_false
  · subst q
    exact case_1188_search_false
  · subst q
    exact case_1191_search_false
  · subst q
    exact case_1220_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch17
