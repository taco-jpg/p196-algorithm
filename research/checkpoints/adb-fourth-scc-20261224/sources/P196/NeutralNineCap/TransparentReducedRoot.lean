import P196.NeutralNineCap.TransparentStripCycle

namespace NeutralNineCap.TransparentReducedRoot
open Agent120.Neutral NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStripCycle
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The third actual edge alone prevents an empty root in a positive cycle,
    using constant length from the first two complete physical edges. -/
theorem cycle_root_nonempty (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) : Q 0 ≠ [] := by
  intro hnil
  have hlen := headCycleLengths m Q h 2 (by omega)
  have hnil2 : Q 2=[] := List.length_eq_zero_iff.mp (by simpa [hnil] using hlen)
  have h2 := h 2 (by omega)
  have hlow := h2.2.2.1
  simp [entryClock,exitClock,hnil2,norm] at hlow

/-- Removing any common leading nines preserves all actual edges, including
    the closing edge, and terminates at a root with first coefficient zero. -/
theorem reduced_root_exists (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) :
    ∃ R : Nat → List Nat, Cycle m R ∧ R 0 ≠ [] ∧
      (R 0).headD 0=0 ∧ (R 0).length≤(Q 0).length := by
  have hn := cycle_root_nonempty m Q hm h
  rcases (cycle_even_head_constant m Q hm h hn).1 with hz | h9
  · exact ⟨Q,h,hn,hz,Nat.le_refl _⟩
  · have hs := strip_neutral_cycle m Q hm h h9
    obtain ⟨R,hR,hnR,hzR,hle⟩ := reduced_root_exists m (fun t => (Q t).tail) hm hs
    refine ⟨R,hR,hnR,hzR,?_⟩
    cases E : Q 0 with
    | nil => exact False.elim (hn E)
    | cons a A => simp [E] at hle ⊢; omega
termination_by (Q 0).length
decreasing_by
  cases E : Q 0 with
  | nil => simp [E] at h9
  | cons a A => simp [E]

#print axioms cycle_root_nonempty
#print axioms reduced_root_exists
end NeutralNineCap.TransparentReducedRoot
