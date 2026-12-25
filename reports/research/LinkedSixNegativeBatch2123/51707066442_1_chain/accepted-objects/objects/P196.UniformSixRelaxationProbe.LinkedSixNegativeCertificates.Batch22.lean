import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_1558_search_false :
    search (⟨9,5,11,6,13,3,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1559_search_false :
    search (⟨9,5,11,6,13,4,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1560_search_false :
    search (⟨9,5,11,6,13,6,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1561_search_false :
    search (⟨9,5,11,6,13,7,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1562_search_false :
    search (⟨9,5,11,6,13,9,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1563_search_false :
    search (⟨9,5,11,6,13,4,1,0,1,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1564_search_false :
    search (⟨9,5,11,8,17,12,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1565_search_false :
    search (⟨9,5,11,8,17,13,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1566_search_false :
    search (⟨9,5,11,8,17,16,1,0,1,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_1570_search_false :
    search (⟨9,6,13,10,0,8,1,0,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1575_search_false :
    search (⟨9,6,13,12,5,7,1,0,1,1,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1576_search_false :
    search (⟨9,6,13,12,5,8,1,0,1,1,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1600_search_false :
    search (⟨14,9,0,0,0,5,0,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1608_search_false :
    search (⟨14,9,0,1,2,12,0,1,1,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1612_search_false :
    search (⟨14,10,2,2,4,9,0,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

private theorem case_1616_search_false :
    search (⟨14,10,2,4,8,17,0,1,0,0,1,1,1,0,0,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(1558, (⟨9,5,11,6,13,3,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1559, (⟨9,5,11,6,13,4,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1560, (⟨9,5,11,6,13,6,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1561, (⟨9,5,11,6,13,7,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1562, (⟨9,5,11,6,13,9,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1563, (⟨9,5,11,6,13,4,1,0,1,1,1,0,0,1,0,1⟩ : Ports)),
   (1564, (⟨9,5,11,8,17,12,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1565, (⟨9,5,11,8,17,13,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1566, (⟨9,5,11,8,17,16,1,0,1,1,0,0,0,1,0,1⟩ : Ports)),
   (1570, (⟨9,6,13,10,0,8,1,0,1,0,1,0,0,1,1,0⟩ : Ports)),
   (1575, (⟨9,6,13,12,5,7,1,0,1,1,1,0,0,1,1,0⟩ : Ports)),
   (1576, (⟨9,6,13,12,5,8,1,0,1,1,1,0,0,1,1,0⟩ : Ports)),
   (1600, (⟨14,9,0,0,0,5,0,1,0,0,1,1,1,0,0,0⟩ : Ports)),
   (1608, (⟨14,9,0,1,2,12,0,1,1,0,1,1,1,0,0,0⟩ : Ports)),
   (1612, (⟨14,10,2,2,4,9,0,1,0,0,1,1,1,0,0,0⟩ : Ports)),
   (1616, (⟨14,10,2,4,8,17,0,1,0,0,1,1,1,0,0,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_1558_search_false
  · subst q
    exact case_1559_search_false
  · subst q
    exact case_1560_search_false
  · subst q
    exact case_1561_search_false
  · subst q
    exact case_1562_search_false
  · subst q
    exact case_1563_search_false
  · subst q
    exact case_1564_search_false
  · subst q
    exact case_1565_search_false
  · subst q
    exact case_1566_search_false
  · subst q
    exact case_1570_search_false
  · subst q
    exact case_1575_search_false
  · subst q
    exact case_1576_search_false
  · subst q
    exact case_1600_search_false
  · subst q
    exact case_1608_search_false
  · subst q
    exact case_1612_search_false
  · subst q
    exact case_1616_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch22
