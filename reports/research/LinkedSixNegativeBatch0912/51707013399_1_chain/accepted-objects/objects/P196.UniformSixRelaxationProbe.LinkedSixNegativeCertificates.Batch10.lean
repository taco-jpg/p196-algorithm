import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0647_search_false :
    search (⟨11,8,17,16,14,12,1,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0652_search_false :
    search (⟨13,10,0,5,10,10,0,0,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0658_search_false :
    search (⟨13,10,0,7,15,7,0,0,1,1,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0664_search_false :
    search (⟨13,12,5,7,15,7,0,1,0,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0667_search_false :
    search (⟨13,12,5,7,15,5,0,1,1,0,0,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0668_search_false :
    search (⟨13,12,5,7,15,6,0,1,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0669_search_false :
    search (⟨13,12,5,7,15,7,0,1,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0672_search_false :
    search (⟨13,10,0,5,10,10,1,0,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0678_search_false :
    search (⟨13,10,0,7,15,7,1,0,1,1,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0684_search_false :
    search (⟨13,12,5,7,15,7,1,1,0,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0687_search_false :
    search (⟨13,12,5,7,15,5,1,1,1,0,0,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0688_search_false :
    search (⟨13,12,5,7,15,6,1,1,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0689_search_false :
    search (⟨13,12,5,7,15,7,1,1,1,0,1,1,1,0,0,1⟩ : Ports) = false := by
  decide

private theorem case_0696_search_false :
    search (⟨15,12,4,9,9,5,0,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0697_search_false :
    search (⟨15,12,4,9,9,6,0,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0698_search_false :
    search (⟨15,12,4,9,9,7,0,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(647, (⟨11,8,17,16,14,12,1,1,0,1,0,1,0,1,1,1⟩ : Ports)),
   (652, (⟨13,10,0,5,10,10,0,0,1,0,1,1,1,0,0,1⟩ : Ports)),
   (658, (⟨13,10,0,7,15,7,0,0,1,1,1,1,1,0,0,1⟩ : Ports)),
   (664, (⟨13,12,5,7,15,7,0,1,0,0,1,1,1,0,0,1⟩ : Ports)),
   (667, (⟨13,12,5,7,15,5,0,1,1,0,0,1,1,0,0,1⟩ : Ports)),
   (668, (⟨13,12,5,7,15,6,0,1,1,0,1,1,1,0,0,1⟩ : Ports)),
   (669, (⟨13,12,5,7,15,7,0,1,1,0,1,1,1,0,0,1⟩ : Ports)),
   (672, (⟨13,10,0,5,10,10,1,0,1,0,1,1,1,0,0,1⟩ : Ports)),
   (678, (⟨13,10,0,7,15,7,1,0,1,1,1,1,1,0,0,1⟩ : Ports)),
   (684, (⟨13,12,5,7,15,7,1,1,0,0,1,1,1,0,0,1⟩ : Ports)),
   (687, (⟨13,12,5,7,15,5,1,1,1,0,0,1,1,0,0,1⟩ : Ports)),
   (688, (⟨13,12,5,7,15,6,1,1,1,0,1,1,1,0,0,1⟩ : Ports)),
   (689, (⟨13,12,5,7,15,7,1,1,1,0,1,1,1,0,0,1⟩ : Ports)),
   (696, (⟨15,12,4,9,9,5,0,0,1,0,1,1,1,0,1,0⟩ : Ports)),
   (697, (⟨15,12,4,9,9,6,0,0,1,0,1,1,1,0,1,0⟩ : Ports)),
   (698, (⟨15,12,4,9,9,7,0,0,1,0,1,1,1,0,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0647_search_false
  · subst q
    exact case_0652_search_false
  · subst q
    exact case_0658_search_false
  · subst q
    exact case_0664_search_false
  · subst q
    exact case_0667_search_false
  · subst q
    exact case_0668_search_false
  · subst q
    exact case_0669_search_false
  · subst q
    exact case_0672_search_false
  · subst q
    exact case_0678_search_false
  · subst q
    exact case_0684_search_false
  · subst q
    exact case_0687_search_false
  · subst q
    exact case_0688_search_false
  · subst q
    exact case_0689_search_false
  · subst q
    exact case_0696_search_false
  · subst q
    exact case_0697_search_false
  · subst q
    exact case_0698_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch10
