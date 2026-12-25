import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1328_search_false :
    search (⟨17,16,14,11,4,12,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1336_search_false :
    search (⟨17,17,16,13,8,8,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1343_search_false :
    search (⟨5,9,0,0,0,5,0,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1353_search_false :
    search (⟨5,9,0,1,2,12,0,1,1,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1362_search_false :
    search (⟨5,10,2,2,4,9,0,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1371_search_false :
    search (⟨5,10,2,4,8,17,0,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1375_search_false :
    search (⟨5,10,2,6,13,6,0,1,0,1,0,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1418_search_false :
    search (⟨5,9,0,0,0,5,1,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1432_search_false :
    search (⟨5,10,2,2,4,9,1,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1436_search_false :
    search (⟨5,10,2,4,8,17,1,1,0,0,1,0,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1439_search_false :
    search (⟨5,10,2,6,13,6,1,1,0,1,0,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1463_search_false :
    search (⟨5,15,11,4,8,16,1,0,0,0,0,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1464_search_false :
    search (⟨5,15,11,4,8,17,1,0,0,0,0,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1465_search_false :
    search (⟨5,15,11,4,8,12,1,0,0,0,1,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1466_search_false :
    search (⟨5,15,11,4,8,13,1,0,0,0,1,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1467_search_false :
    search (⟨5,15,11,4,8,16,1,0,0,0,1,0,1,1,0,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1328, (⟨17,16,14,11,4,12,1,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1336, (⟨17,17,16,13,8,8,1,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1343, (⟨5,9,0,0,0,5,0,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1353, (⟨5,9,0,1,2,12,0,1,1,0,1,0,1,0,0,0⟩ : Ports)),
   (1362, (⟨5,10,2,2,4,9,0,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1371, (⟨5,10,2,4,8,17,0,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1375, (⟨5,10,2,6,13,6,0,1,0,1,0,0,1,0,0,1⟩ : Ports)),
   (1418, (⟨5,9,0,0,0,5,1,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1432, (⟨5,10,2,2,4,9,1,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1436, (⟨5,10,2,4,8,17,1,1,0,0,1,0,1,0,0,0⟩ : Ports)),
   (1439, (⟨5,10,2,6,13,6,1,1,0,1,0,0,1,0,0,1⟩ : Ports)),
   (1463, (⟨5,15,11,4,8,16,1,0,0,0,0,0,1,1,0,0⟩ : Ports)),
   (1464, (⟨5,15,11,4,8,17,1,0,0,0,0,0,1,1,0,0⟩ : Ports)),
   (1465, (⟨5,15,11,4,8,12,1,0,0,0,1,0,1,1,0,0⟩ : Ports)),
   (1466, (⟨5,15,11,4,8,13,1,0,0,0,1,0,1,1,0,0⟩ : Ports)),
   (1467, (⟨5,15,11,4,8,16,1,0,0,0,1,0,1,1,0,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1328_search_false
  · subst q
    exact case_1336_search_false
  · subst q
    exact case_1343_search_false
  · subst q
    exact case_1353_search_false
  · subst q
    exact case_1362_search_false
  · subst q
    exact case_1371_search_false
  · subst q
    exact case_1375_search_false
  · subst q
    exact case_1418_search_false
  · subst q
    exact case_1432_search_false
  · subst q
    exact case_1436_search_false
  · subst q
    exact case_1439_search_false
  · subst q
    exact case_1463_search_false
  · subst q
    exact case_1464_search_false
  · subst q
    exact case_1465_search_false
  · subst q
    exact case_1466_search_false
  · subst q
    exact case_1467_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch20
