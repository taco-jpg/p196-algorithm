import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSevenNonneutralFront
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFourComplete

/-! The complete phase4 residual bounds the same original phase5 second
coefficient in the head7 arm. The value16 forces the original phase4 head6.
The nonneutral seven-row refinement keeps the entire earlier producer
and extends its same witnesses through the complete phase4/phase3 maps. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiveSevenNonneutralUpper

abbrev SevenFronts (a b d m t c : Nat) : Prop :=
  (a=7 ∧ b=3 ∧ d=4 ∧ m=4 ∧ t=2 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ d=4 ∧ m=13 ∧ t=6 ∧ c=1) ∨
  (a=7 ∧ b=3 ∧ d=6 ∧ m=6 ∧ t=3 ∧ c=0) ∨
  (a=7 ∧ b=3 ∧ d=6 ∧ m=15 ∧ t=7 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ d=4 ∧ m=4 ∧ t=12 ∧ c=0) ∨
  (a=16 ∧ b=7 ∧ d=4 ∧ m=13 ∧ t=16 ∧ c=1) ∨
  (a=16 ∧ b=7 ∧ d=6 ∧ m=6 ∧ t=13 ∧ c=0)

private theorem residual_head_bounds
    (C : List Nat) (v : Nat) (hC : bounded C) (hv : v=6 ∨ v=15) :
    (PhaseFourFiveComplete.phase4Residual C v).headD 0≤16 ∧
      (v=15 → (PhaseFourFiveComplete.phase4Residual C v).headD 0≤15) := by
  cases C with
  | nil =>
    rcases hv with rfl|rfl <;>
      simp [PhaseFourFiveComplete.phase4Residual,digits,exitCarry]
  | cons w D =>
    let c := exitCarry (w::D).reverse 1
    have hc : c≤1 := exit_bound (w::D).reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hhead :
        (PhaseFourFiveComplete.phase4Residual (w::D) v).headD 0=
          (w+v/10)%10+(v+c)%10 := by
      rfl
    have hlo : (w+v/10)%10<10 := Nat.mod_lt _ (by decide)
    rw [hhead]
    rcases hv with rfl|rfl <;> omega

/-- Both bounds use the complete original residual equation, including
its terminal10. No nonempty-C assumption is introduced. -/
theorem phase4_seven_complete_second_bound
    (C B : List Nat) (v : Nat) (hC : bounded C) (hBne : B≠[])
    (hv : v=6 ∨ v=15)
    (hmap : PhaseFourFiveComplete.phase4Residual C v=B++[10]) :
    B.headD 0≤16 ∧ (B.headD 0=16 → v=6) := by
  obtain ⟨h16,h15⟩ := residual_head_bounds C v hC hv
  have hhead :
      (PhaseFourFiveComplete.phase4Residual C v).headD 0=B.headD 0 := by
    rw [hmap]
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons t H => rfl
  rw [hhead] at h16 h15
  refine ⟨h16,?_⟩
  intro ht
  rcases hv with h6|h15v
  · exact h6
  · have hb := h15 h15v
    omega

private theorem seven_from_eight
    (a b d m t c : Nat)
    (hrow : PhaseFiveSevenNonneutralFront.EightFronts a b d m t c)
    (hupper : b=7 → t≤16) :
    SevenFronts a b d m t c := by
  unfold PhaseFiveSevenNonneutralFront.EightFronts at hrow
  unfold SevenFronts
  rcases hrow with h1|h2|h3|h4|h5|h6|h7|h8
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h7))))))
  · have ht : t≤16 := hupper h8.2.1
    have ht17 : t=17 := h8.2.2.2.2.1
    omega

end PhaseFiveSevenNonneutralUpper

/-- These are actual coefficients of the same returning family.
The stronger v15 residual bound excludes it when the phase5 second is16. -/
theorem returning_phase5_seven_second_upper
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hseven : (Q 5).headD 0=7) :
    (Q 5).tail.headD 0≤16 ∧
      ((Q 5).tail.headD 0=16 → (Q 4).headD 0=6) := by
  obtain ⟨U,a,A,b,B,v,C,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5,hfront5,hBf,hrest5,
      hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r⟩ :=
    returning_phase4_five_six_seven_complete_cut Q h
  have hb7 : b=7 := by
    simpa only [h5,List.headD_cons] using hseven
  have hv : v=6 ∨ v=15 := by
    rcases hfront4 with h3|h7
    · omega
    · exact h7.2
  obtain ⟨hbound,hforce⟩ :=
    PhaseFiveSevenNonneutralUpper.phase4_seven_complete_second_bound
      C B v hC hBne hv hfull4
  refine ⟨?_,?_⟩
  · simpa only [h5,List.tail_cons] using hbound
  · intro h16
    have ht16 : B.headD 0=16 := by
      simpa only [h5,List.tail_cons] using h16
    have hv6 := hforce ht16
    simpa only [h4word,List.headD_cons] using hv6

/-- The entire eight-row physical output is retained before the new
seven-row consequence. Phase4 and phase3 are attached by their existing
raw APIs to the original B and then to its actual C, preserving all ports. -/
theorem returning_phase3_seven_nonneutral_seven_fronts
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (d : Nat) (hd : d=4 ∨ d=6)
    (hs : (Q 7).tail.headD 0=d+7) :
    ∃ U a A b B, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      ∃ m G t H, bounded G ∧ bounded H ∧ A=m::G ∧ B=t::H ∧
        PhaseFiveSevenNonneutralFront.EightFronts a b d m t
          (exitCarry H.reverse 1) ∧
        exitCarry H (t/10)=1 ∧
        G=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G m=U.tail++[4] ∧
        U.tail.headD 0≤d+10 ∧
        PhaseFiveSevenNonneutralUpper.SevenFronts a b d m t
          (exitCarry H.reverse 1) ∧
        (b=7 → t≤16) ∧
        ∃ v C u D, bounded C ∧ C≠[] ∧ Q 4=v::C ∧
          ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
          PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
          PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
          exitCarry (Q 4) 0=exitCarry C (v/10) ∧
          exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
          Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
          exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
          bounded D ∧ D≠[] ∧ Q 3=u::D ∧
          ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
           (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
           (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
           (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
          exitCarry D 1=1 ∧
          C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
          (t=16 → v=6) := by
  obtain ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
      hA,hAne,h6,hfront,hmap6,hfull6,h6f,h6r,
      hmap5,h5f,h5r,hB,hBne,h5,hfront5,hBf,hrest5,
      m,G,t,H,hG,hH,hAword,hBword,hrow,hHf,hGword,hres,hnext⟩ :=
    returning_phase5_seven_nonneutral_complete_front Q h d hd hs
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  have hQ4 : bounded (Q 4) := by
    intro x hx
    exact h4.1 x (List.mem_append_left _ hx)
  have hmap4 := PhaseFourFiveComplete.phase4_ten_complete_prefix (Q 4) (Q 5) h4
  have hb : b=3 ∨ b=7 := by
    rcases hfront5 with he|he
    · exact Or.inl he.2.1
    · exact Or.inr he.2.1
  have hmap4' : PhaseFourFiveComplete.phase4Prefix (Q 4)=(b::B)++[10] := by
    simpa only [h5] using hmap4
  obtain ⟨v,C,hC,hCne,h4word,hfront4,hfull4,h4f,h4r⟩ :=
    PhaseFourFiveComplete.phase4_three_seven_complete_predecessor
      (Q 4) B b hQ4 hBne hb hmap4'
  have hupper : b=7 → t≤16 := by
    intro hb7
    have hv : v=6 ∨ v=15 := by
      rcases hfront4 with h3|h7
      · omega
      · exact h7.2
    have hh :=
      PhaseFiveSevenNonneutralUpper.phase4_seven_complete_second_bound
        C B v hC hBne hv hfull4
    simpa only [hBword,List.headD_cons] using hh.1
  have hseven :=
    PhaseFiveSevenNonneutralUpper.seven_from_eight
      a b d m t (exitCarry H.reverse 1) hrow hupper
  have hforce : t=16 → v=6 := by
    intro ht16
    have hb7 : b=7 := by
      have he := hrow
      simp only [PhaseFiveSevenNonneutralFront.EightFronts] at he
      omega
    have hv : v=6 ∨ v=15 := by
      rcases hfront4 with h3|h7
      · omega
      · exact h7.2
    have hh :=
      PhaseFiveSevenNonneutralUpper.phase4_seven_complete_second_bound
        C B v hC hBne hv hfull4
    apply hh.2
    simpa only [hBword,List.headD_cons] using ht16
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  have hQ3 : bounded (Q 3) := by
    intro x hx
    exact h3.1 x (List.mem_append_left _ hx)
  obtain ⟨hmap3,h3f,h3r⟩ :=
    PhaseThreeFourComplete.phase3_complete_alignment (Q 3) (Q 4) h3
  have hv : v=2 ∨ v=11 ∨ v=6 ∨ v=15 := by
    rcases hfront4 with hb3|hb7
    · rcases hb3.2 with hv2|hv11
      · exact Or.inl hv2
      · exact Or.inr (Or.inl hv11)
    · rcases hb7.2 with hv6|hv15
      · exact Or.inr (Or.inr (Or.inl hv6))
      · exact Or.inr (Or.inr (Or.inr hv15))
  have hmap3' : N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1=v::C :=
    hmap3.symm.trans h4word
  obtain ⟨u,D,hD,hDne,h3word,hfront3,hDf,hrest3⟩ :=
    PhaseThreeFourComplete.phase3_two_eleven_six_fifteen_predecessor
      (Q 3) C v hQ3 hCne h3f h3r hv hmap3'
  exact ⟨U,a,A,b,B,hU,hUne,h7,hUr,hUf,h8,h8f,
    hA,hAne,h6,hfront,hmap6,hfull6,h6f,h6r,
    hmap5,h5f,h5r,hB,hBne,h5,hfront5,hBf,hrest5,
    m,G,t,H,hG,hH,hAword,hBword,hrow,hHf,hGword,hres,hnext,
    hseven,hupper,v,C,u,D,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,
    hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hforce⟩

#print axioms PhaseFiveSevenNonneutralUpper.phase4_seven_complete_second_bound
#print axioms returning_phase5_seven_second_upper
#print axioms returning_phase3_seven_nonneutral_seven_fronts
end UniformCapLeftTailDynamics
