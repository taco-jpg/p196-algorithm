import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1468_search_false :
    search (⟨5,15,11,4,8,17,1,0,0,0,1,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1471_search_false :
    search (⟨5,15,11,6,13,4,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1472_search_false :
    search (⟨5,15,11,6,13,6,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1473_search_false :
    search (⟨5,15,11,6,13,7,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1474_search_false :
    search (⟨5,15,11,6,13,9,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1475_search_false :
    search (⟨5,15,11,6,13,4,1,0,0,1,1,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1476_search_false :
    search (⟨5,15,11,8,17,12,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1478_search_false :
    search (⟨5,15,11,8,17,13,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1479_search_false :
    search (⟨5,15,11,8,17,16,1,0,0,1,0,0,1,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1489_search_false :
    search (⟨5,15,11,4,8,12,1,0,1,0,0,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1490_search_false :
    search (⟨5,15,11,4,8,13,1,0,1,0,0,0,1,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1519_search_false :
    search (⟨7,13,8,8,17,17,0,1,0,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1529_search_false :
    search (⟨7,13,8,8,17,17,1,1,0,0,1,0,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_1546_search_false :
    search (⟨9,4,9,2,5,5,1,0,1,1,0,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1547_search_false :
    search (⟨9,4,9,2,5,7,1,0,1,1,0,0,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_1548_search_false :
    search (⟨9,4,9,2,5,8,1,0,1,1,0,0,0,1,0,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1468, (⟨5,15,11,4,8,17,1,0,0,0,1,0,1,1,0,0⟩ : Ports)),
   (1471, (⟨5,15,11,6,13,4,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1472, (⟨5,15,11,6,13,6,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1473, (⟨5,15,11,6,13,7,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1474, (⟨5,15,11,6,13,9,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1475, (⟨5,15,11,6,13,4,1,0,0,1,1,0,1,1,0,1⟩ : Ports)),
   (1476, (⟨5,15,11,8,17,12,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1478, (⟨5,15,11,8,17,13,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1479, (⟨5,15,11,8,17,16,1,0,0,1,0,0,1,1,0,1⟩ : Ports)),
   (1489, (⟨5,15,11,4,8,12,1,0,1,0,0,0,1,1,0,0⟩ : Ports)),
   (1490, (⟨5,15,11,4,8,13,1,0,1,0,0,0,1,1,0,0⟩ : Ports)),
   (1519, (⟨7,13,8,8,17,17,0,1,0,0,1,0,1,0,0,1⟩ : Ports)),
   (1529, (⟨7,13,8,8,17,17,1,1,0,0,1,0,1,0,0,1⟩ : Ports)),
   (1546, (⟨9,4,9,2,5,5,1,0,1,1,0,0,0,1,0,0⟩ : Ports)),
   (1547, (⟨9,4,9,2,5,7,1,0,1,1,0,0,0,1,0,0⟩ : Ports)),
   (1548, (⟨9,4,9,2,5,8,1,0,1,1,0,0,0,1,0,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1468_search_false
  · subst q
    exact case_1471_search_false
  · subst q
    exact case_1472_search_false
  · subst q
    exact case_1473_search_false
  · subst q
    exact case_1474_search_false
  · subst q
    exact case_1475_search_false
  · subst q
    exact case_1476_search_false
  · subst q
    exact case_1478_search_false
  · subst q
    exact case_1479_search_false
  · subst q
    exact case_1489_search_false
  · subst q
    exact case_1490_search_false
  · subst q
    exact case_1519_search_false
  · subst q
    exact case_1529_search_false
  · subst q
    exact case_1546_search_false
  · subst q
    exact case_1547_search_false
  · subst q
    exact case_1548_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch21
