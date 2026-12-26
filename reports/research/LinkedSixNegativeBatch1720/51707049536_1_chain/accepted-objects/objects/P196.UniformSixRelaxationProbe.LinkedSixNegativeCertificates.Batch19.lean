import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1274_search_false :
    search (⟨17,16,14,11,4,11,0,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1275_search_false :
    search (⟨17,16,14,11,4,12,0,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1278_search_false :
    search (⟨17,12,5,12,6,12,1,0,0,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1279_search_false :
    search (⟨17,12,5,12,6,14,1,0,0,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1280_search_false :
    search (⟨17,12,5,12,6,12,1,0,0,1,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1281_search_false :
    search (⟨17,12,5,12,6,16,1,0,0,1,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1286_search_false :
    search (⟨17,12,5,10,2,6,1,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1287_search_false :
    search (⟨17,12,5,10,2,8,1,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1294_search_false :
    search (⟨17,13,7,12,6,6,1,0,1,1,0,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1300_search_false :
    search (⟨17,16,14,9,0,7,1,1,0,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1301_search_false :
    search (⟨17,16,14,9,0,1,1,1,0,1,1,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1309_search_false :
    search (⟨17,16,14,11,4,11,1,1,0,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1317_search_false :
    search (⟨17,16,14,9,0,0,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1325_search_false :
    search (⟨17,16,14,11,4,9,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1326_search_false :
    search (⟨17,16,14,11,4,10,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1327_search_false :
    search (⟨17,16,14,11,4,11,1,1,1,1,0,1,1,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1274, (⟨17,16,14,11,4,11,0,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1275, (⟨17,16,14,11,4,12,0,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1278, (⟨17,12,5,12,6,12,1,0,0,1,0,1,1,0,1,0⟩ : Ports)),
   (1279, (⟨17,12,5,12,6,14,1,0,0,1,0,1,1,0,1,0⟩ : Ports)),
   (1280, (⟨17,12,5,12,6,12,1,0,0,1,1,1,1,0,1,0⟩ : Ports)),
   (1281, (⟨17,12,5,12,6,16,1,0,0,1,1,1,1,0,1,0⟩ : Ports)),
   (1286, (⟨17,12,5,10,2,6,1,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1287, (⟨17,12,5,10,2,8,1,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1294, (⟨17,13,7,12,6,6,1,0,1,1,0,1,1,0,1,0⟩ : Ports)),
   (1300, (⟨17,16,14,9,0,7,1,1,0,1,0,1,1,1,1,0⟩ : Ports)),
   (1301, (⟨17,16,14,9,0,1,1,1,0,1,1,1,1,1,1,0⟩ : Ports)),
   (1309, (⟨17,16,14,11,4,11,1,1,0,1,0,1,1,1,1,0⟩ : Ports)),
   (1317, (⟨17,16,14,9,0,0,1,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1325, (⟨17,16,14,11,4,9,1,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1326, (⟨17,16,14,11,4,10,1,1,1,1,0,1,1,1,1,0⟩ : Ports)),
   (1327, (⟨17,16,14,11,4,11,1,1,1,1,0,1,1,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1274_search_false
  · subst q
    exact case_1275_search_false
  · subst q
    exact case_1278_search_false
  · subst q
    exact case_1279_search_false
  · subst q
    exact case_1280_search_false
  · subst q
    exact case_1281_search_false
  · subst q
    exact case_1286_search_false
  · subst q
    exact case_1287_search_false
  · subst q
    exact case_1294_search_false
  · subst q
    exact case_1300_search_false
  · subst q
    exact case_1301_search_false
  · subst q
    exact case_1309_search_false
  · subst q
    exact case_1317_search_false
  · subst q
    exact case_1325_search_false
  · subst q
    exact case_1326_search_false
  · subst q
    exact case_1327_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch19
