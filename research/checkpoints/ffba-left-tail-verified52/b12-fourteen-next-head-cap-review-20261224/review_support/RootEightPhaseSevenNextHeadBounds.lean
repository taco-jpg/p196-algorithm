import P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront

/-! Conditional next-head bounds from the same complete phase6 residual.
The original terminal4 remains in the peeled equation. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenNextHeadBounds
open PhaseSixSevenComplete

macro "ffba_next_head_residual_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront
    `UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons))

private theorem residual_small_pad_head
    (G : List Nat) (m d : Nat) (hG : bounded G)
    (hd : 1≤d) (hd8 : d≤8) (hm : m=d ∨ m=d+9) :
    (phase6Residual G m).headD 0≤d+10 := by
  cases G with
  | nil =>
    simp only [phase6Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.headD_cons,Nat.add_zero]
    rcases hm with rfl|rfl <;> omega
  | cons r F =>
    have hc : exitCarry (r::F).reverse 0≤1 :=
      exit_bound (r::F).reverse 0 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hh : (m+exitCarry (r::F).reverse 0)%10≤d+1 := by
      rcases hm with rfl|rfl <;> omega
    change (r+m/10)%10+(m+exitCarry (r::F).reverse 0)%10≤d+10
    omega

/-- The accepted digit-preimage pair fixes the same source head.
The low carry agrees with its original quotient at both retained heads,
so the existing exact residual-cons theorem peels the whole word. -/
theorem phase6_head_pair_complete_next_bound
    (A U : List Nat) (a d : Nat) (hA : bounded A) (hAne : A≠[])
    (ha : a=7 ∨ a=16) (hd : 1≤d) (hd8 : d≤8)
    (hfull : phase6Residual A a=U++[4])
    (hhead : U.headD 0=d+7) :
    ∃ m G, bounded G ∧ A=m::G ∧ (m=d ∨ m=d+9) ∧
      phase6Residual G m=U.tail++[4] ∧ U.tail.headD 0≤d+10 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons m G =>
    have hm18 : m≤18 := hA m List.mem_cons_self
    have hG : bounded G := by
      intro x hx
      exact hA x (List.mem_cons_of_mem m hx)
    cases U with
    | nil =>
      simp only [List.headD_nil] at hhead
      omega
    | cons u V =>
      let c := exitCarry G.reverse 0
      have hc : c≤1 := exit_bound G.reverse 0 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
      have hrev : exitCarry (m::G).reverse 0=(m+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hcell : (m+a/10)%10+(a+(m+c)/10)%10=d+7 := by
        have hh : (phase6Residual (m::G) a).headD 0=d+7 := by
          rw [hfull]
          simpa only [List.cons_append,List.headD_cons] using hhead
        change (m+a/10)%10+(a+exitCarry (m::G).reverse 0)%10=d+7 at hh
        simpa only [hrev] using hh
      have hq : (m+c)/10≤1 := by omega
      have hm : m=d ∨ m=d+9 := by
        apply ffba_phase6_digit_preimage m c d hm18 hc hd8
        rcases ha with rfl|rfl
        · left
          simp only [Nat.reduceDiv,Nat.add_zero] at hcell
          omega
        · right
          simp only [Nat.reduceDiv] at hcell
          omega
      have hk : (m+a/10)/10=m/10 := by
        rcases ha with rfl|rfl <;> rcases hm with rfl|rfl <;> omega
      have hraw := ffba_next_head_residual_cons G m a hk
      have htail : phase6Residual G m=V++[4] := by
        have he := congrArg List.tail hfull
        simpa only [hraw,List.cons_append,List.tail_cons] using he
      have hb := residual_small_pad_head G m d hG hd hd8 hm
      have hnext : V.headD 0≤d+10 := by
        cases V with
        | nil => simp
        | cons v F =>
          rw [htail] at hb
          simpa only [List.cons_append,List.headD_cons] using hb
      exact ⟨m,G,hG,rfl,hm,htail,hnext⟩

end PhaseSevenNextHeadBounds

/-- Every original phase6/7/8 word is preserved before the new complete
one-cell peel and actual phase7 third-coefficient bound are appended. -/
theorem returning_phase7_complete_next_head_bound
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (d : Nat) (hd : 1≤d) (hd8 : d≤8)
    (hs : (Q 7).tail.headD 0=d+7) :
    ∃ U a A, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      ∃ m G, bounded G ∧ A=m::G ∧ (m=d ∨ m=d+9) ∧
        PhaseSixSevenComplete.phase6Residual G m=U.tail++[4] ∧
        (Q 7).tail.tail.headD 0≤d+10 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
      h6word,ha,hmap6,hfull6,h6f,h6r⟩ :=
    returning_phase6_seven_complete_cut Q h
  have hhead : U.headD 0=d+7 := by
    simpa only [h7,List.tail_cons] using hs
  obtain ⟨m,G,hG,hAword,hm,hpeel,hbound⟩ :=
    PhaseSevenNextHeadBounds.phase6_head_pair_complete_next_bound
      A U a d hA hAne ha hd hd8 hfull6 hhead
  have hphysical : (Q 7).tail.tail.headD 0≤d+10 := by
    simpa only [h7,List.tail_cons] using hbound
  exact ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,ha,
    hmap6,hfull6,h6f,h6r,m,G,hG,hAword,hm,hpeel,hphysical⟩

theorem returning_phase7_second_eleven_third_le_fourteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hs : (Q 7).tail.headD 0=11) :
    (Q 7).tail.tail.headD 0≤14 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,ha,
      hmap6,hfull6,h6f,h6r,m,G,hG,hAword,hm,hpeel,hphysical⟩ :=
    returning_phase7_complete_next_head_bound Q h 4 (by decide) (by decide) hs
  exact hphysical

theorem returning_phase7_second_thirteen_third_le_sixteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hs : (Q 7).tail.headD 0=13) :
    (Q 7).tail.tail.headD 0≤16 := by
  obtain ⟨U,a,A,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6word,ha,
      hmap6,hfull6,h6f,h6r,m,G,hG,hAword,hm,hpeel,hphysical⟩ :=
    returning_phase7_complete_next_head_bound Q h 6 (by decide) (by decide) hs
  exact hphysical

#print axioms PhaseSevenNextHeadBounds.phase6_head_pair_complete_next_bound
#print axioms returning_phase7_complete_next_head_bound
#print axioms returning_phase7_second_eleven_third_le_fourteen
#print axioms returning_phase7_second_thirteen_third_le_sixteen
end UniformCapLeftTailDynamics
