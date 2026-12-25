import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0404_search_false :
    search (⟨9,0,0,5,10,10,1,0,0,0,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0413_search_false :
    search (⟨9,0,0,7,15,7,1,0,0,1,1,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0421_search_false :
    search (⟨9,0,0,7,15,6,1,0,1,1,0,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0422_search_false :
    search (⟨9,0,0,7,15,7,1,0,1,1,0,1,0,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0431_search_false :
    search (⟨9,7,14,8,17,7,1,0,1,0,0,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0433_search_false :
    search (⟨9,7,14,8,17,8,1,0,1,0,1,1,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0450_search_false :
    search (⟨11,2,4,9,9,5,0,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0455_search_false :
    search (⟨11,2,4,9,9,0,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0456_search_false :
    search (⟨11,2,4,9,9,1,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0457_search_false :
    search (⟨11,2,4,9,9,2,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0458_search_false :
    search (⟨11,2,4,9,9,4,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0459_search_false :
    search (⟨11,2,4,9,9,5,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0460_search_false :
    search (⟨11,2,4,9,9,6,0,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0466_search_false :
    search (⟨11,4,8,13,7,13,0,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0467_search_false :
    search (⟨11,4,8,13,7,14,0,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0468_search_false :
    search (⟨11,4,8,13,7,17,0,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(404, (⟨9,0,0,5,10,10,1,0,0,0,1,1,0,0,0,1⟩ : Ports)),
   (413, (⟨9,0,0,7,15,7,1,0,0,1,1,1,0,0,0,1⟩ : Ports)),
   (421, (⟨9,0,0,7,15,6,1,0,1,1,0,1,0,0,0,1⟩ : Ports)),
   (422, (⟨9,0,0,7,15,7,1,0,1,1,0,1,0,0,0,1⟩ : Ports)),
   (431, (⟨9,7,14,8,17,7,1,0,1,0,0,1,0,1,0,1⟩ : Ports)),
   (433, (⟨9,7,14,8,17,8,1,0,1,0,1,1,0,1,0,1⟩ : Ports)),
   (450, (⟨11,2,4,9,9,5,0,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (455, (⟨11,2,4,9,9,0,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (456, (⟨11,2,4,9,9,1,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (457, (⟨11,2,4,9,9,2,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (458, (⟨11,2,4,9,9,4,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (459, (⟨11,2,4,9,9,5,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (460, (⟨11,2,4,9,9,6,0,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (466, (⟨11,4,8,13,7,13,0,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (467, (⟨11,4,8,13,7,14,0,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (468, (⟨11,4,8,13,7,17,0,0,0,0,1,1,0,0,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0404_search_false
  · subst q
    exact case_0413_search_false
  · subst q
    exact case_0421_search_false
  · subst q
    exact case_0422_search_false
  · subst q
    exact case_0431_search_false
  · subst q
    exact case_0433_search_false
  · subst q
    exact case_0450_search_false
  · subst q
    exact case_0455_search_false
  · subst q
    exact case_0456_search_false
  · subst q
    exact case_0457_search_false
  · subst q
    exact case_0458_search_false
  · subst q
    exact case_0459_search_false
  · subst q
    exact case_0460_search_false
  · subst q
    exact case_0466_search_false
  · subst q
    exact case_0467_search_false
  · subst q
    exact case_0468_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch06
