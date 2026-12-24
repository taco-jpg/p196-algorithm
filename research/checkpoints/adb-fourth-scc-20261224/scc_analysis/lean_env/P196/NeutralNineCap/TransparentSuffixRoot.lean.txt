import P196.NeutralNineCap.TransparentReducedRoot

namespace NeutralNineCap.TransparentSuffixRoot
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle
open NeutralNineCap.TransparentStripCycle NeutralNineCap.TransparentReducedRoot
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Every positive return has a head-zero return obtained by removing a
    common number of leading coefficients from all actual rows. This
    retains all coefficient bounds on each corresponding row. -/
theorem suffix_root_exists (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) :
    ∃ k : Nat, k<(Q 0).length ∧ Cycle m (fun t => (Q t).drop k) ∧
      ((Q 0).drop k).headD 0=0 := by
  have hn := cycle_root_nonempty m Q hm h
  have hlen : 0<(Q 0).length := by
    cases E : Q 0 with
    | nil => exact False.elim (hn E)
    | cons a A => simp
  rcases (cycle_even_head_constant m Q hm h hn).1 with hz | h9
  · exact ⟨0,hlen,by simpa using h,by simpa using hz⟩
  · have hs := strip_neutral_cycle m Q hm h h9
    obtain ⟨k,hk,hR,hzR⟩ := suffix_root_exists m (fun t => (Q t).tail) hm hs
    have hdrop (t : Nat) : ((Q t).tail).drop k = (Q t).drop (1+k) := by
      rw [← List.drop_one,List.drop_drop]
    refine ⟨1+k,?_,?_,?_⟩
    · cases E : Q 0 with
      | nil => exact False.elim (hn E)
      | cons a A => simp [E] at hk ⊢; omega
    · simpa only [hdrop] using hR
    · simpa only [hdrop] using hzR
termination_by (Q 0).length
decreasing_by
  cases E : Q 0 with
  | nil => simp [E] at h9
  | cons a A => simp [E]

/-- In particular, restricting a bounded initial-root census to first
    coefficient zero suffices for existence at width at most the bound.
    No inference about an unfinished census is part of this theorem. -/
theorem bounded_root_reduction (m N : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hw : (Q 0).length≤N)
    (hb : ∀ x ∈ Q 0, x≤18) :
    ∃ R : Nat → List Nat, Cycle m R ∧ R 0 ≠ [] ∧
      (R 0).headD 0=0 ∧ (R 0).length≤N ∧ ∀ x ∈ R 0, x≤18 := by
  obtain ⟨k,hk,hR,hz⟩ := suffix_root_exists m Q hm h
  refine ⟨fun t => (Q t).drop k,hR,cycle_root_nonempty m _ hm hR,hz,?_,?_⟩
  · simp [List.length_drop]; omega
  · intro x hx
    exact hb x (List.mem_of_mem_drop hx)

#print axioms suffix_root_exists
#print axioms bounded_root_reduction
end NeutralNineCap.TransparentSuffixRoot
