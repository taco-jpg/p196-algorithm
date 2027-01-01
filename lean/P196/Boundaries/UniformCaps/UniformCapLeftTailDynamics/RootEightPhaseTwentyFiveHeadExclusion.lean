import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPhysical

/-! The actual consumed phase30 head excludes the phase25 boundary4.
All intermediate words remain the same physical return Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseTwentyFourPrefix PhaseTwentyEightPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem phase28_previous_head_ne_nine
    (P D A : List Nat)
    (hr : exitCarry P.reverse 1=0)
    (hD : D=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hmap : phase28Prefix D=A++[10])
    (hne : A≠[]) (hs : A.headD 0=9 ∨ A.headD 0=10 ∨ A.headD 0=14) :
    P.headD 0≠9 := by
  intro hp9
  cases P with
  | nil => simp at hp9
  | cons p T =>
    change p=9 at hp9
    subst p
    have hc : exitCarry T.reverse 1=0 := by
      have hh : (9+exitCarry T.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hr
      omega
    let R := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
    have hDword : D=9::R := by
      simpa only [aligned_cons,hc,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hD
    cases A with
    | nil => exact False.elim (hne rfl)
    | cons a S =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      rw [hDword] at hh
      change 9+(7+exitCarry (9::R).reverse 1)=a at hh
      change a=9 ∨ a=10 ∨ a=14 at hs
      omega

theorem phase25_head_boundary_exclusion
    (Q : Nat → List Nat)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27)) :
    5≤(Q 25).headD 0 ∧ (Q 25).headD 0≤9 ∧ (Q 27).headD 0≠9 := by
  rcases h23 with ⟨_,_,_,_,_,_,_,_,_,_,_,h26,_,_,hm26,
    hVne,hlow,hhigh,hboundary⟩
  rcases h27 with ⟨_,_,_,hrP,h28,_,hm28,_,_,_,_,_,_,hAne,hcases⟩
  have hs : (Q 29).headD 0=9 ∨ (Q 29).headD 0=10 ∨ (Q 29).headD 0=14 := by
    rcases hcases with ⟨h9,_,_⟩|⟨h10,_⟩|⟨h14,_,_⟩
    · exact Or.inl h9
    · exact Or.inr (Or.inl h10)
    · exact Or.inr (Or.inr h14)
  have hnine := phase28_previous_head_ne_nine (Q 27) (Q 28) (Q 29)
    hrP h28 hm28 hAne hs
  have hPne : Q 27≠[] := by
    intro hz
    simp [hz,exitCarry] at hrP
  have hnot4 : (Q 25).headD 0≠4 := by
    intro h4
    cases hVword : Q 25 with
    | nil => exact False.elim (hVne hVword)
    | cons v T =>
      have hv : v=4 := by simpa only [hVword,List.headD_cons] using h4
      have hc : exitCarry T.reverse 0=1 := by
        simpa only [hVword,List.tail_cons] using (hboundary h4).1
      have hDword : Q 26=9::N152CarrySeparation.NeutralRunInverse.aligned T 0 0 := by
        rw [h26,hVword]
        simp only [aligned_cons,hv,hc,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hh := congrArg (fun L : List Nat => L.headD 0) hm26
      rw [hDword] at hh
      cases hPword : Q 27 with
      | nil => exact False.elim (hPne hPword)
      | cons p S =>
        rw [hPword] at hh
        change 9=p at hh
        have hp9 : (Q 27).headD 0=9 := by
          simpa only [hPword,List.headD_cons] using hh.symm
        exact hnine hp9
  exact ⟨by omega,hhigh,hnine⟩

theorem returning_phase12_two_phase25_head_exclusion
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (U : List Nat) (hrow12 : Q 12=U++[2]) :
    let V := phase12Prefix U
    PhaseFourteenEnds Q V ∧
      ∃ B, PhaseSixteenEighteenTrace Q B ∧
        PhaseNineteenHeadTrace Q
          (N152CarrySeparation.NeutralRunInverse.aligned
            (phase16Prefix
              (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) ∧
        PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
        PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
        5≤(Q 25).headD 0 ∧ (Q 25).headD 0≤9 ∧ (Q 27).headD 0≠9 := by
  obtain ⟨hends,B,h16,h19,h23,h27⟩ := returning_phase12_two_thirty_one_trace Q h U hrow12
  exact ⟨hends,B,h16,h19,h23,h27,phase25_head_boundary_exclusion Q h23 h27⟩

#print axioms phase28_previous_head_ne_nine
#print axioms phase25_head_boundary_exclusion
#print axioms returning_phase12_two_phase25_head_exclusion
end UniformCapLeftTailDynamics
