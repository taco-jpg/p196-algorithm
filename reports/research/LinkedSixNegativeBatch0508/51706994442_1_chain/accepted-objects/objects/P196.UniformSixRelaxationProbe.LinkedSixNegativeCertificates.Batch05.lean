import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0338_search_false :
    search (⟨6,12,4,9,9,7,1,0,1,0,1,0,1,0,1,0⟩ : Ports) = false := by
  decide

private theorem case_0354_search_false :
    search (⟨6,14,8,17,16,12,1,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0355_search_false :
    search (⟨6,14,8,17,16,13,1,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0356_search_false :
    search (⟨6,14,8,17,16,14,1,0,1,1,0,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0357_search_false :
    search (⟨6,14,8,17,16,12,1,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0358_search_false :
    search (⟨6,14,8,17,16,13,1,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0359_search_false :
    search (⟨6,14,8,17,16,14,1,0,1,1,1,0,1,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0369_search_false :
    search (⟨8,8,17,13,7,13,0,0,0,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0386_search_false :
    search (⟨8,8,17,13,7,12,0,0,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0387_search_false :
    search (⟨8,8,17,13,7,13,0,0,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0388_search_false :
    search (⟨8,8,17,13,7,14,0,0,1,0,1,0,0,1,1,0⟩ : Ports) = false := by
  decide

private theorem case_0396_search_false :
    search (⟨8,8,17,16,14,11,0,0,1,1,1,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0397_search_false :
    search (⟨8,8,17,16,14,12,0,0,1,1,1,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0398_search_false :
    search (⟨8,8,17,17,16,12,0,0,1,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0399_search_false :
    search (⟨8,8,17,17,16,13,0,0,1,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0400_search_false :
    search (⟨8,8,17,17,16,14,0,0,1,1,0,0,0,1,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(338, (⟨6,12,4,9,9,7,1,0,1,0,1,0,1,0,1,0⟩ : Ports)),
   (354, (⟨6,14,8,17,16,12,1,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (355, (⟨6,14,8,17,16,13,1,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (356, (⟨6,14,8,17,16,14,1,0,1,1,0,0,1,0,1,1⟩ : Ports)),
   (357, (⟨6,14,8,17,16,12,1,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (358, (⟨6,14,8,17,16,13,1,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (359, (⟨6,14,8,17,16,14,1,0,1,1,1,0,1,0,1,1⟩ : Ports)),
   (369, (⟨8,8,17,13,7,13,0,0,0,0,1,0,0,1,1,0⟩ : Ports)),
   (386, (⟨8,8,17,13,7,12,0,0,1,0,1,0,0,1,1,0⟩ : Ports)),
   (387, (⟨8,8,17,13,7,13,0,0,1,0,1,0,0,1,1,0⟩ : Ports)),
   (388, (⟨8,8,17,13,7,14,0,0,1,0,1,0,0,1,1,0⟩ : Ports)),
   (396, (⟨8,8,17,16,14,11,0,0,1,1,1,0,0,1,1,1⟩ : Ports)),
   (397, (⟨8,8,17,16,14,12,0,0,1,1,1,0,0,1,1,1⟩ : Ports)),
   (398, (⟨8,8,17,17,16,12,0,0,1,1,0,0,0,1,1,1⟩ : Ports)),
   (399, (⟨8,8,17,17,16,13,0,0,1,1,0,0,0,1,1,1⟩ : Ports)),
   (400, (⟨8,8,17,17,16,14,0,0,1,1,0,0,0,1,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0338_search_false
  · subst q
    exact case_0354_search_false
  · subst q
    exact case_0355_search_false
  · subst q
    exact case_0356_search_false
  · subst q
    exact case_0357_search_false
  · subst q
    exact case_0358_search_false
  · subst q
    exact case_0359_search_false
  · subst q
    exact case_0369_search_false
  · subst q
    exact case_0386_search_false
  · subst q
    exact case_0387_search_false
  · subst q
    exact case_0388_search_false
  · subst q
    exact case_0396_search_false
  · subst q
    exact case_0397_search_false
  · subst q
    exact case_0398_search_false
  · subst q
    exact case_0399_search_false
  · subst q
    exact case_0400_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch05
