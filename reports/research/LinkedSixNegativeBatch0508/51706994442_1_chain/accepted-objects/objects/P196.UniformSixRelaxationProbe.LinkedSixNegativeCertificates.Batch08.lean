import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0531_search_false :
    search (⟨11,8,17,12,5,12,0,1,1,0,0,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0532_search_false :
    search (⟨11,8,17,12,5,9,0,1,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0533_search_false :
    search (⟨11,8,17,12,5,10,0,1,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0534_search_false :
    search (⟨11,8,17,12,5,11,0,1,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0535_search_false :
    search (⟨11,8,17,12,5,12,0,1,1,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0549_search_false :
    search (⟨11,2,4,9,9,5,1,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0551_search_false :
    search (⟨11,2,4,9,9,9,1,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0553_search_false :
    search (⟨11,2,4,9,9,0,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0554_search_false :
    search (⟨11,2,4,9,9,1,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0555_search_false :
    search (⟨11,2,4,9,9,2,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0556_search_false :
    search (⟨11,2,4,9,9,4,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0557_search_false :
    search (⟨11,2,4,9,9,5,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0558_search_false :
    search (⟨11,2,4,9,9,6,1,0,1,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0566_search_false :
    search (⟨11,4,8,13,7,13,1,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0567_search_false :
    search (⟨11,4,8,13,7,14,1,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0568_search_false :
    search (⟨11,4,8,13,7,17,1,0,0,0,1,1,0,0,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(531, (⟨11,8,17,12,5,12,0,1,1,0,0,1,0,1,1,0⟩ : Ports)),
   (532, (⟨11,8,17,12,5,9,0,1,1,0,1,1,0,1,1,0⟩ : Ports)),
   (533, (⟨11,8,17,12,5,10,0,1,1,0,1,1,0,1,1,0⟩ : Ports)),
   (534, (⟨11,8,17,12,5,11,0,1,1,0,1,1,0,1,1,0⟩ : Ports)),
   (535, (⟨11,8,17,12,5,12,0,1,1,0,1,1,0,1,1,0⟩ : Ports)),
   (549, (⟨11,2,4,9,9,5,1,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (551, (⟨11,2,4,9,9,9,1,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (553, (⟨11,2,4,9,9,0,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (554, (⟨11,2,4,9,9,1,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (555, (⟨11,2,4,9,9,2,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (556, (⟨11,2,4,9,9,4,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (557, (⟨11,2,4,9,9,5,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (558, (⟨11,2,4,9,9,6,1,0,1,0,1,1,0,0,1,0⟩ : Ports)),
   (566, (⟨11,4,8,13,7,13,1,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (567, (⟨11,4,8,13,7,14,1,0,0,0,1,1,0,0,1,0⟩ : Ports)),
   (568, (⟨11,4,8,13,7,17,1,0,0,0,1,1,0,0,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0531_search_false
  · subst q
    exact case_0532_search_false
  · subst q
    exact case_0533_search_false
  · subst q
    exact case_0534_search_false
  · subst q
    exact case_0535_search_false
  · subst q
    exact case_0549_search_false
  · subst q
    exact case_0551_search_false
  · subst q
    exact case_0553_search_false
  · subst q
    exact case_0554_search_false
  · subst q
    exact case_0555_search_false
  · subst q
    exact case_0556_search_false
  · subst q
    exact case_0557_search_false
  · subst q
    exact case_0558_search_false
  · subst q
    exact case_0566_search_false
  · subst q
    exact case_0567_search_false
  · subst q
    exact case_0568_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch08
