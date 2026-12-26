import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0714_search_false :
    search (⟨15,14,8,17,16,12,0,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0715_search_false :
    search (⟨15,14,8,17,16,13,0,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0716_search_false :
    search (⟨15,14,8,17,16,14,0,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0717_search_false :
    search (⟨15,14,8,17,16,12,0,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0718_search_false :
    search (⟨15,14,8,17,16,13,0,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0719_search_false :
    search (⟨15,14,8,17,16,14,0,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0724_search_false :
    search (⟨15,12,4,9,9,5,1,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0725_search_false :
    search (⟨15,12,4,9,9,6,1,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0726_search_false :
    search (⟨15,12,4,9,9,7,1,0,1,0,1,1,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0742_search_false :
    search (⟨15,14,8,17,16,12,1,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0743_search_false :
    search (⟨15,14,8,17,16,13,1,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0744_search_false :
    search (⟨15,14,8,17,16,14,1,0,1,1,0,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0745_search_false :
    search (⟨15,14,8,17,16,12,1,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0746_search_false :
    search (⟨15,14,8,17,16,13,1,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0747_search_false :
    search (⟨15,14,8,17,16,14,1,0,1,1,1,1,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0754_search_false :
    search (⟨17,8,17,13,7,13,0,0,0,0,1,1,0,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(714, (⟨15,14,8,17,16,12,0,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (715, (⟨15,14,8,17,16,13,0,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (716, (⟨15,14,8,17,16,14,0,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (717, (⟨15,14,8,17,16,12,0,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (718, (⟨15,14,8,17,16,13,0,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (719, (⟨15,14,8,17,16,14,0,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (724, (⟨15,12,4,9,9,5,1,0,1,0,1,1,1,0,1,0⟩ : Ports)),
   (725, (⟨15,12,4,9,9,6,1,0,1,0,1,1,1,0,1,0⟩ : Ports)),
   (726, (⟨15,12,4,9,9,7,1,0,1,0,1,1,1,0,1,0⟩ : Ports)),
   (742, (⟨15,14,8,17,16,12,1,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (743, (⟨15,14,8,17,16,13,1,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (744, (⟨15,14,8,17,16,14,1,0,1,1,0,1,1,0,1,1⟩ : Ports)),
   (745, (⟨15,14,8,17,16,12,1,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (746, (⟨15,14,8,17,16,13,1,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (747, (⟨15,14,8,17,16,14,1,0,1,1,1,1,1,0,1,1⟩ : Ports)),
   (754, (⟨17,8,17,13,7,13,0,0,0,0,1,1,0,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0714_search_false
  · subst q
    exact case_0715_search_false
  · subst q
    exact case_0716_search_false
  · subst q
    exact case_0717_search_false
  · subst q
    exact case_0718_search_false
  · subst q
    exact case_0719_search_false
  · subst q
    exact case_0724_search_false
  · subst q
    exact case_0725_search_false
  · subst q
    exact case_0726_search_false
  · subst q
    exact case_0742_search_false
  · subst q
    exact case_0743_search_false
  · subst q
    exact case_0744_search_false
  · subst q
    exact case_0745_search_false
  · subst q
    exact case_0746_search_false
  · subst q
    exact case_0747_search_false
  · subst q
    exact case_0754_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch11
