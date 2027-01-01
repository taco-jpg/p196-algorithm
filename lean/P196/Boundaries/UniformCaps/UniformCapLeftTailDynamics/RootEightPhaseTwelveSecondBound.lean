import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds

/-! Earlier full-word bound shared by the phase15 branches.
Reuse the accepted numerical seam-four lemma. -/
namespace UniformCapLeftTailDynamics.PhaseTwelveSecondBound
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwelvePrefix
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "phase12_second_seam_four" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
    `UniformCapLeftTailDynamics.seam_four))

/-- The same full phase12 image has second coefficient at most14,
and at most10 in the output-head2 case. -/
theorem phase12_head_two_six_second_bound (P : List Nat)
    (hP : bounded P)
    (hhead : (phase12Prefix P).headD 0=2 ∨
      (phase12Prefix P).headD 0=6) :
    (phase12Prefix P).tail.headD 0≤14 ∧
      ((phase12Prefix P).headD 0=2 →
        (phase12Prefix P).tail.headD 0≤10) := by
  cases P with
  | nil => simp [phase12Prefix,digits,exitCarry] at hhead
  | cons p R =>
    have hp : p≤18 := hP p (by simp)
    have hR : bounded R := by
      intro x hx
      exact hP x (List.mem_cons_of_mem p hx)
    let q := exitCarry R.reverse 0
    have hq : q≤1 := exit_bound R.reverse 0 (by decide)
      (by simpa [bounded] using hR)
    have he : (phase12Prefix (p::R)).headD 0=
        p%10+(2+(p+q)/10) := by
      simp only [phase12Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero,q]
    have hcases : p=0 ∨ p=4 ∨ p=13 := by
      rcases hhead with h2|h6
      · rw [he] at h2
        left
        have hquot_nonneg : 0 ≤ (p+q)/10 := Nat.zero_le _
        omega
      · rw [he] at h6
        exact Or.inr (phase12_second_seam_four p q hp hq (by omega))
    have htwo : (phase12Prefix (p::R)).headD 0=2 → p=0 := by
      intro h2
      rw [he] at h2
      omega
    cases R with
    | nil =>
      rcases hcases with h0|h4|h13 <;> subst p
      all_goals simp [phase12Prefix,digits,exitCarry]
    | cons r T =>
      have hhi : (digits (p::r::T).reverse 0).reverse =
          (p+q)%10::(digits (r::T).reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append,q]
      have hsecond : (phase12Prefix (p::r::T)).tail.headD 0=
          (r+p/10)%10+(p+q)%10 := by
        simp only [phase12Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]
      have hlow : (r+p/10)%10≤9 := by omega
      constructor
      · rw [hsecond]
        rcases hcases with h0|h4|h13 <;> subst p <;> omega
      · intro h2
        have hp0 := htwo h2
        rw [hsecond,hp0]
        omega

/-- Necessary second-cell bounds on the original physical phase13 row.
The earlier full phase12 and phase14 conclusions supply the same P. -/
theorem returning_phase12_two_thirteen_second_bound
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    (Q 13).tail.headD 0≤14 ∧
      ((Q 13).headD 0=2 → (Q 13).tail.headD 0≤10) := by
  obtain ⟨hP,hrow13,_,_,_,_,hends⟩ :=
    returning_phase12_two_phase15_ends Q h P hrow12
  rcases hends with ⟨_,hheads,_,_,_,_⟩
  have hhead : (phase12Prefix P).headD 0=2 ∨
      (phase12Prefix P).headD 0=6 := by
    rcases hheads with ⟨h2,_⟩|⟨h6,_⟩
    · exact Or.inl h2
    · exact Or.inr h6
  have hbound := phase12_head_two_six_second_bound P hP hhead
  simpa only [hrow13] using hbound

#print axioms phase12_head_two_six_second_bound
#print axioms returning_phase12_two_thirteen_second_bound
end UniformCapLeftTailDynamics.PhaseTwelveSecondBound
