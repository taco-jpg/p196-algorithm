import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadTwelveSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadTenSecondPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwelveSecondBound
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroExclusion

/-! Physical head12 second-cell restriction on the original returning
left cap. The existential B and every earlier trace remain unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseSixteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadTenSecond PhaseTwelveSecondBound
open PhaseFourteenHeadTwelveSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem head_twelve_phase17_reverse_zero (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=12) : c=0 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,hc,_,_⟩|⟨_,_,_,h10,_⟩|
    ⟨_,_,_,h14,_⟩|⟨_,_,hc,_,_⟩ <;> omega

abbrev PhaseFifteenHeadTwelveSecond (Q : Nat → List Nat) (V : List Nat) : Prop :=
  V.tail.tail≠[] ∧
    HeadTwelveSecondState (V.headD 0) (V.tail.headD 0)
      (exitCarry V.tail.tail.reverse 0) ((Q 14).headD 0)
      ((Q 14).tail.headD 0) (exitCarry (Q 14).tail.reverse 0)

theorem returning_phase15_head_twelve_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12) :
    PhaseFifteenNineteenHeadTrace Q V B ∧ PhaseFifteenHeadTwelveSecond Q V := by
  have ht := htrace
  rcases ht with ⟨hends,h16,_,hstate,_⟩
  rcases hends with ⟨_,hhead,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_,_,_,_,hrow17,_⟩
  have htail17 : exitCarry (Q 17).tail.reverse 1=0 :=
    head_twelve_phase17_reverse_zero _ _ _ _ _ hstate hB12
  have hEtail : exitCarry (phase16Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)).tail.reverse 1=0 := by
    simpa only [hrow17] using htail17
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  have hV : bounded V := by
    intro x hx
    apply h13.1 x
    rw [hrow13]
    exact List.mem_append_left _ hx
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hU : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  exact ⟨htrace,phase14_head_twelve_second_states V (Q 14) B hV hU hhead
    hrow14 hB12 hEtail hmap⟩

abbrev PhaseThirteenHeadSecondState (v0 v b : Nat) : Prop :=
  (b=10 ∧ ((v0=2 ∧ v=3) ∨ (v0=2 ∧ v=7) ∨ (v0=6 ∧ v=13))) ∨
  (b=12 ∧ ((v0=2 ∧ v=4) ∨ (v0=2 ∧ v=8) ∨ (v0=6 ∧ v=14)))

/-- Derive both surviving early branches from the SAME existential B.
The full traces, later paired states, and actual second-cell carries
survive the earlier phase12 bound. -/
theorem returning_phase12_two_six_head_second_states
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      B.headD 0≠14 ∧ B.headD 0≠9 ∧
      (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
       ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
      ((B.headD 0=10 ∧ PhaseFifteenHeadTenSecond Q V) ∨
       (B.headD 0=12 ∧ PhaseFifteenHeadTwelveSecond Q V)) ∧
      PhaseThirteenHeadSecondState ((Q 13).headD 0)
        ((Q 13).tail.headD 0) (B.headD 0) ∧
      (Q 19).headD 0=13 ∧ (Q 21).headD 0=7 ∧
      exitCarry (Q 19).tail.reverse 0=0 ∧
      exitCarry (Q 21).tail.reverse 1=1 := by
  obtain ⟨B,htrace,hnot14,hnot9,hrows,h19,h21,h19tail,h21tail⟩ :=
    returning_phase12_two_phase19_head_thirteen Q h P hrow12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hbound := (returning_phase12_two_thirteen_second_bound Q h P hrow12).1
  have hVbound : (phase12Prefix P).tail.headD 0≤14 := by
    simpa only [hrow13] using hbound
  have hBcases : B.headD 0=10 ∨ B.headD 0=12 := by
    rcases hrows with hr|hr
    · left
      exact congrArg (fun p : Nat×Nat×Nat×Nat×Nat => p.2.2.2.1) hr
    · right
      exact congrArg (fun p : Nat×Nat×Nat×Nat×Nat => p.2.2.2.1) hr
  have hpaired :
      ((B.headD 0=10 ∧ PhaseFifteenHeadTenSecond Q (phase12Prefix P)) ∨
       (B.headD 0=12 ∧ PhaseFifteenHeadTwelveSecond Q (phase12Prefix P))) ∧
      PhaseThirteenHeadSecondState ((phase12Prefix P).headD 0)
        ((phase12Prefix P).tail.headD 0) (B.headD 0) := by
    rcases hBcases with h10|h12
    · have hs := (returning_phase15_head_ten_second Q h (phase12Prefix P)
        B hrow13 hrow14 htrace h10).2
      refine ⟨Or.inl ⟨h10,hs⟩,Or.inl ⟨h10,?_⟩⟩
      have hr := hs.2
      rcases hr with ⟨hv,hv2,_,_,_,_⟩|⟨hv,hv2,_,_,_,_⟩|
        ⟨hv,hv2,_,_,_,_⟩|⟨_,hv2,_,_,_,_⟩
      · exact Or.inl ⟨hv,hv2⟩
      · exact Or.inr (Or.inl ⟨hv,hv2⟩)
      · exact Or.inr (Or.inr ⟨hv,hv2⟩)
      · omega
    · have hs := (returning_phase15_head_twelve_second Q h (phase12Prefix P)
        B hrow13 hrow14 htrace h12).2
      refine ⟨Or.inr ⟨h12,hs⟩,Or.inr ⟨h12,?_⟩⟩
      have hr := hs.2
      rcases hr with ⟨hv,hv2,_,_,_,_⟩|⟨hv,hv2,_,_,_,_⟩|
        ⟨hv,hv2,_,_,_,_⟩|⟨_,hv2,_,_,_,_⟩
      · exact Or.inl ⟨hv,hv2⟩
      · exact Or.inr (Or.inl ⟨hv,hv2⟩)
      · exact Or.inr (Or.inr ⟨hv,hv2⟩)
      · omega
  refine ⟨B,htrace,hnot14,hnot9,hrows,hpaired.1,?_,h19,h21,h19tail,h21tail⟩
  simpa only [hrow13] using hpaired.2

#print axioms returning_phase15_head_twelve_second
#print axioms returning_phase12_two_six_head_second_states
end UniformCapLeftTailDynamics
