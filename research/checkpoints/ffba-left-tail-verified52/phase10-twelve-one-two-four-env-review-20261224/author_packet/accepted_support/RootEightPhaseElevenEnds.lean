import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelvePorts
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenEnds
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveHeadPullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveLastPullback

/-! Both boundary restrictions belong to the same phase-eleven prefix.
The phase14/15 physical producer is used once, with all full intermediate
rows retained. The head alternatives supply the nonemptiness required by
the last-end pullback; the empty-word exception is not discarded. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseElevenEnds (S : List Nat) : Prop :=
  ∃ A B : List Nat, bounded A ∧ bounded B ∧
    ((S=9::A ∧ exitCarry A.reverse 1=1) ∨
     (S=11::A ∧ exitCarry A.reverse 1=1) ∨
     (S=16::A ∧ exitCarry A.reverse 1=0)) ∧
    ((S=B++[10] ∧ exitCarry B 1=1) ∨
     (S=B++[12] ∧ exitCarry B 1=1) ∨
     (S=B++[15] ∧ exitCarry B 1=0) ∨
     (S=B++[17] ∧ exitCarry B 1=0))

/-- The true phase-eleven word has both boundary classifications at once. -/
theorem returning_phase10_two_sided_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let S := phase10Prefix R z
    let U := aligned S 1 1
    let V := phase12Prefix U
    bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
      exitCarry S 1=1 ∧ exitCarry S.reverse 1=1 ∧ Q 12=U++[2] ∧
      bounded U ∧ Q 13=V ∧ bounded V ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧ Q 14=aligned V 0 0 ∧
      PhaseFourteenEnds Q V ∧ S≠[] ∧ PhaseElevenEnds S := by
  let S := phase10Prefix R z
  let U := aligned S 1 1
  let V := phase12Prefix U
  obtain ⟨hR,h11,hS,hSf,hSr,h12⟩ :=
    returning_phase10_five_or_fourteen_twelve_ports Q h R z hz hrow10
  obtain ⟨hU,h13,hV,hVf,hVr,h14,hends⟩ :=
    returning_phase12_two_phase15_ends Q h U h12
  have hhead : V.headD 0=2 ∨ V.headD 0=6 := by
    rcases hends.2.1 with h2|h6
    · exact Or.inl h2.1
    · exact Or.inr h6.1
  have hlast : V.getLastD 0=4 ∨ V.getLastD 0=8 := by
    rcases hends.2.2.1 with h4|h8
    · exact Or.inl h4.1
    · exact Or.inr h8.1
  obtain ⟨A,hA,hfirst⟩ :=
    phase12_head_two_or_six_predecessor S hS hSr hU hhead
  have hSne : S≠[] := by
    rcases hfirst with h9|h11|h16
    · rw [h9.1]
      exact List.cons_ne_nil _ _
    · rw [h11.1]
      exact List.cons_ne_nil _ _
    · rw [h16.1]
      exact List.cons_ne_nil _ _
  obtain ⟨B,hB,hlastS⟩ :=
    phase12_last_four_or_eight_predecessor S hS hSne hSf hU hlast
  exact ⟨hR,h11,hS,hSf,hSr,h12,hU,h13,hV,hVf,hVr,h14,hends,hSne,
    A,B,hA,hB,hfirst,hlastS⟩

#print axioms returning_phase10_two_sided_prefix
end UniformCapLeftTailDynamics
