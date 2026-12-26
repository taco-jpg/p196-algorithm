import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

/-! Exact saved negative search certificates. Source only until an actual gate.
Each closed proof reduces the accepted pruned Boolean search, never the
existential Supported decider. Case IDs and every port come from the frozen
query11 result; no old solver or selected outer witness is evaluated. -/

namespace UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07

open UniformSixRelaxationProbe.SharedPredecessorSixLinkedSearch

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem case_0476_search_false :
    search (⟨11,4,8,17,16,12,0,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0477_search_false :
    search (⟨11,4,8,17,16,13,0,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0478_search_false :
    search (⟨11,4,8,17,16,14,0,0,0,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0489_search_false :
    search (⟨11,4,8,16,14,11,0,0,1,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0490_search_false :
    search (⟨11,4,8,16,14,12,0,0,1,1,1,1,0,0,1,1⟩ : Ports) = false := by
  decide

private theorem case_0511_search_false :
    search (⟨11,6,13,4,9,0,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0512_search_false :
    search (⟨11,6,13,4,9,1,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0513_search_false :
    search (⟨11,6,13,4,9,2,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0514_search_false :
    search (⟨11,6,13,4,9,4,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0515_search_false :
    search (⟨11,6,13,4,9,5,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0516_search_false :
    search (⟨11,6,13,4,9,6,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0517_search_false :
    search (⟨11,6,13,4,9,7,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0518_search_false :
    search (⟨11,6,13,4,9,9,0,1,1,0,1,1,0,1,0,0⟩ : Ports) = false := by
  decide

private theorem case_0526_search_false :
    search (⟨11,8,17,16,14,10,0,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0527_search_false :
    search (⟨11,8,17,16,14,11,0,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

private theorem case_0528_search_false :
    search (⟨11,8,17,16,14,12,0,1,0,1,0,1,0,1,1,1⟩ : Ports) = false := by
  decide

/-- Original query case IDs paired with their exact sixteen ports. -/
def rejectedCases : List (Nat × Ports) :=
  [(476, (⟨11,4,8,17,16,12,0,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (477, (⟨11,4,8,17,16,13,0,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (478, (⟨11,4,8,17,16,14,0,0,0,1,1,1,0,0,1,1⟩ : Ports)),
   (489, (⟨11,4,8,16,14,11,0,0,1,1,1,1,0,0,1,1⟩ : Ports)),
   (490, (⟨11,4,8,16,14,12,0,0,1,1,1,1,0,0,1,1⟩ : Ports)),
   (511, (⟨11,6,13,4,9,0,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (512, (⟨11,6,13,4,9,1,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (513, (⟨11,6,13,4,9,2,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (514, (⟨11,6,13,4,9,4,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (515, (⟨11,6,13,4,9,5,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (516, (⟨11,6,13,4,9,6,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (517, (⟨11,6,13,4,9,7,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (518, (⟨11,6,13,4,9,9,0,1,1,0,1,1,0,1,0,0⟩ : Ports)),
   (526, (⟨11,8,17,16,14,10,0,1,0,1,0,1,0,1,1,1⟩ : Ports)),
   (527, (⟨11,8,17,16,14,11,0,1,0,1,0,1,0,1,1,1⟩ : Ports)),
   (528, (⟨11,8,17,16,14,12,0,1,0,1,0,1,0,1,1,1⟩ : Ports))]

theorem all_search_false (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    search q.2 = false := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q
    exact case_0476_search_false
  · subst q
    exact case_0477_search_false
  · subst q
    exact case_0478_search_false
  · subst q
    exact case_0489_search_false
  · subst q
    exact case_0490_search_false
  · subst q
    exact case_0511_search_false
  · subst q
    exact case_0512_search_false
  · subst q
    exact case_0513_search_false
  · subst q
    exact case_0514_search_false
  · subst q
    exact case_0515_search_false
  · subst q
    exact case_0516_search_false
  · subst q
    exact case_0517_search_false
  · subst q
    exact case_0518_search_false
  · subst q
    exact case_0526_search_false
  · subst q
    exact case_0527_search_false
  · subst q
    exact case_0528_search_false

/-- Accepted false-equivalence applied to every closed search certificate. -/
theorem all_not_supported (q : Nat × Ports) (hq : q ∈ rejectedCases) :
    ¬ SupportedFor q.2 :=
  (search_eq_false_iff_not_supported q.2).1 (all_search_false q hq)

#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07.all_search_false
#print axioms UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07.all_not_supported

end UniformSixRelaxationProbe.LinkedSixNegativeCertificates.Batch07
