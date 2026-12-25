import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0580_search_false :
    search (⟨11,4,8,17,16,12,1,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0581_search_false :
    search (⟨11,4,8,17,16,13,1,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0582_search_false :
    search (⟨11,4,8,17,16,14,1,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0599_search_false :
    search (⟨11,4,8,16,14,11,1,0,1,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0600_search_false :
    search (⟨11,4,8,16,14,12,1,0,1,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0627_search_false :
    search (⟨11,6,13,4,9,0,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0628_search_false :
    search (⟨11,6,13,4,9,1,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0629_search_false :
    search (⟨11,6,13,4,9,2,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0630_search_false :
    search (⟨11,6,13,4,9,4,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0631_search_false :
    search (⟨11,6,13,4,9,5,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0632_search_false :
    search (⟨11,6,13,4,9,6,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0633_search_false :
    search (⟨11,6,13,4,9,7,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0634_search_false :
    search (⟨11,6,13,4,9,9,1,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0644_search_false :
    search (⟨11,8,17,16,14,9,1,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0645_search_false :
    search (⟨11,8,17,16,14,10,1,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0646_search_false :
    search (⟨11,8,17,16,14,11,1,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(580, (⟨11,4,8,17,16,12,1,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (581, (⟨11,4,8,17,16,13,1,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (582, (⟨11,4,8,17,16,14,1,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (599, (⟨11,4,8,16,14,11,1,0,1,1,1,1,0,0,1,1⟩ : Ports)),
   (600, (⟨11,4,8,16,14,12,1,0,1,1,1,1,0,0,1,1⟩ : Ports)),
   (627, (⟨11,6,13,4,9,0,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (628, (⟨11,6,13,4,9,1,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (629, (⟨11,6,13,4,9,2,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (630, (⟨11,6,13,4,9,4,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (631, (⟨11,6,13,4,9,5,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (632, (⟨11,6,13,4,9,6,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (633, (⟨11,6,13,4,9,7,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (634, (⟨11,6,13,4,9,9,1,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (644, (⟨11,8,17,16,14,9,1,1,0,1,0,1,0,1,1,1⟩ : Ports)),
   (645, (⟨11,8,17,16,14,10,1,1,0,1,0,1,0,1,1,1⟩ : Ports)),
   (646, (⟨11,8,17,16,14,11,1,1,0,1,0,1,0,1,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0580_search_false
  · subst q
    exact case_0581_search_false
  · subst q
    exact case_0582_search_false
  · subst q
    exact case_0599_search_false
  · subst q
    exact case_0600_search_false
  · subst q
    exact case_0627_search_false
  · subst q
    exact case_0628_search_false
  · subst q
    exact case_0629_search_false
  · subst q
    exact case_0630_search_false
  · subst q
    exact case_0631_search_false
  · subst q
    exact case_0632_search_false
  · subst q
    exact case_0633_search_false
  · subst q
    exact case_0634_search_false
  · subst q
    exact case_0644_search_false
  · subst q
    exact case_0645_search_false
  · subst q
    exact case_0646_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch09
