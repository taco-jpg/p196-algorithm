import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1224_search_false :
    search (⟨14,7,15,5,11,6,0,0,0,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1225_search_false :
    search (⟨14,7,15,5,11,8,0,0,0,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1228_search_false :
    search (⟨14,8,17,8,17,8,0,0,1,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1231_search_false :
    search (⟨14,7,15,5,11,6,1,0,0,1,0,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1235_search_false :
    search (⟨14,7,15,5,11,6,1,0,0,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1236_search_false :
    search (⟨14,7,15,5,11,8,1,0,0,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1239_search_false :
    search (⟨14,8,17,8,17,8,1,0,1,1,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1245_search_false :
    search (⟨17,12,5,10,2,6,0,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1246_search_false :
    search (⟨17,12,5,10,2,8,0,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1253_search_false :
    search (⟨17,13,7,12,6,6,0,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1259_search_false :
    search (⟨17,16,14,9,0,7,0,1,0,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1260_search_false :
    search (⟨17,16,14,9,0,1,0,1,0,1,1,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1263_search_false :
    search (⟨17,16,14,11,4,11,0,1,0,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1268_search_false :
    search (⟨17,16,14,9,0,0,0,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1272_search_false :
    search (⟨17,16,14,11,4,9,0,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1273_search_false :
    search (⟨17,16,14,11,4,10,0,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1224, (⟨14,7,15,5,11,6,0,0,0,1,1,1,0,1,0,1⟩ : Ports)),
   (1225, (⟨14,7,15,5,11,8,0,0,0,1,1,1,0,1,0,1⟩ : Ports)),
   (1228, (⟨14,8,17,8,17,8,0,0,1,1,1,1,0,1,0,1⟩ : Ports)),
   (1231, (⟨14,7,15,5,11,6,1,0,0,1,0,1,0,1,0,1⟩ : Ports)),
   (1235, (⟨14,7,15,5,11,6,1,0,0,1,1,1,0,1,0,1⟩ : Ports)),
   (1236, (⟨14,7,15,5,11,8,1,0,0,1,1,1,0,1,0,1⟩ : Ports)),
   (1239, (⟨14,8,17,8,17,8,1,0,1,1,1,1,0,1,0,1⟩ : Ports)),
   (1245, (⟨17,12,5,10,2,6,0,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1246, (⟨17,12,5,10,2,8,0,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1253, (⟨17,13,7,12,6,6,0,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1259, (⟨17,16,14,9,0,7,0,1,0,1,0,1,1,1,1,0⟩ : Ports)),
   (1260, (⟨17,16,14,9,0,1,0,1,0,1,1,1,1,1,1,0⟩ : Ports)),
   (1263, (⟨17,16,14,11,4,11,0,1,0,1,0,1,1,1,1,0⟩ : Ports)),
   (1268, (⟨17,16,14,9,0,0,0,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1272, (⟨17,16,14,11,4,9,0,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1273, (⟨17,16,14,11,4,10,0,1,1,1,0,1,1,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1224_search_false
  · subst q
    exact case_1225_search_false
  · subst q
    exact case_1228_search_false
  · subst q
    exact case_1231_search_false
  · subst q
    exact case_1235_search_false
  · subst q
    exact case_1236_search_false
  · subst q
    exact case_1239_search_false
  · subst q
    exact case_1245_search_false
  · subst q
    exact case_1246_search_false
  · subst q
    exact case_1253_search_false
  · subst q
    exact case_1259_search_false
  · subst q
    exact case_1260_search_false
  · subst q
    exact case_1263_search_false
  · subst q
    exact case_1268_search_false
  · subst q
    exact case_1272_search_false
  · subst q
    exact case_1273_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch18
