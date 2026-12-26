import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0957_search_false :
    search (⟨5,7,15,5,11,6,0,0,0,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0961_search_false :
    search (⟨5,7,15,5,11,6,0,0,0,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0962_search_false :
    search (⟨5,7,15,5,11,8,0,0,0,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0965_search_false :
    search (⟨5,8,17,8,17,8,0,0,1,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0968_search_false :
    search (⟨5,7,15,5,11,6,1,0,0,1,0,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0972_search_false :
    search (⟨5,7,15,5,11,6,1,0,0,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0973_search_false :
    search (⟨5,7,15,5,11,8,1,0,0,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0976_search_false :
    search (⟨5,8,17,8,17,8,1,0,1,1,1,0,0,1,0,1⟩ : Ports) = false := by
  decide

private theorem case_0987_search_false :
    search (⟨8,12,5,10,2,6,0,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0988_search_false :
    search (⟨8,12,5,10,2,8,0,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0996_search_false :
    search (⟨8,13,7,12,6,6,0,0,1,1,0,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_1007_search_false :
    search (⟨8,16,14,9,0,7,0,1,0,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1008_search_false :
    search (⟨8,16,14,9,0,1,0,1,0,1,1,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1012_search_false :
    search (⟨8,16,14,11,4,11,0,1,0,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1020_search_false :
    search (⟨8,16,14,11,4,9,0,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_1021_search_false :
    search (⟨8,16,14,11,4,10,0,1,1,1,0,0,1,1,1,0⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(957, (⟨5,7,15,5,11,6,0,0,0,1,0,0,0,1,0,1⟩ : Ports)),
   (961, (⟨5,7,15,5,11,6,0,0,0,1,1,0,0,1,0,1⟩ : Ports)),
   (962, (⟨5,7,15,5,11,8,0,0,0,1,1,0,0,1,0,1⟩ : Ports)),
   (965, (⟨5,8,17,8,17,8,0,0,1,1,1,0,0,1,0,1⟩ : Ports)),
   (968, (⟨5,7,15,5,11,6,1,0,0,1,0,0,0,1,0,1⟩ : Ports)),
   (972, (⟨5,7,15,5,11,6,1,0,0,1,1,0,0,1,0,1⟩ : Ports)),
   (973, (⟨5,7,15,5,11,8,1,0,0,1,1,0,0,1,0,1⟩ : Ports)),
   (976, (⟨5,8,17,8,17,8,1,0,1,1,1,0,0,1,0,1⟩ : Ports)),
   (987, (⟨8,12,5,10,2,6,0,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (988, (⟨8,12,5,10,2,8,0,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (996, (⟨8,13,7,12,6,6,0,0,1,1,0,0,1,0,1,0⟩ : Ports)),
   (1007, (⟨8,16,14,9,0,7,0,1,0,1,0,0,1,1,1,0⟩ : Ports)),
   (1008, (⟨8,16,14,9,0,1,0,1,0,1,1,0,1,1,1,0⟩ : Ports)),
   (1012, (⟨8,16,14,11,4,11,0,1,0,1,0,0,1,1,1,0⟩ : Ports)),
   (1020, (⟨8,16,14,11,4,9,0,1,1,1,0,0,1,1,1,0⟩ : Ports)),
   (1021, (⟨8,16,14,11,4,10,0,1,1,1,0,0,1,1,1,0⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0957_search_false
  · subst q
    exact case_0961_search_false
  · subst q
    exact case_0962_search_false
  · subst q
    exact case_0965_search_false
  · subst q
    exact case_0968_search_false
  · subst q
    exact case_0972_search_false
  · subst q
    exact case_0973_search_false
  · subst q
    exact case_0976_search_false
  · subst q
    exact case_0987_search_false
  · subst q
    exact case_0988_search_false
  · subst q
    exact case_0996_search_false
  · subst q
    exact case_1007_search_false
  · subst q
    exact case_1008_search_false
  · subst q
    exact case_1012_search_false
  · subst q
    exact case_1020_search_false
  · subst q
    exact case_1021_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch14
