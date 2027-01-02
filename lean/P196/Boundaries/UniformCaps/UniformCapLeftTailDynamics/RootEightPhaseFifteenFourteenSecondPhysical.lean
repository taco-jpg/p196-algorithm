import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenSecondPullback
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineteenHeadPhysical

/-! The same actual head14 row fixes the next two complete prefixes.
All earlier and later trace conditions stay attached to the original Q. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFourteenSecondPullback
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseFourteenSecondPullbackTrace (Q : Nat → List Nat) : Prop :=
  ∃ X, bounded X ∧ X≠[] ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) ∧
    Q 13=2::4::X ∧
    Q 14=4::9::N152CarrySeparation.NeutralRunInverse.aligned X 0 0 ∧
    exitCarry X.reverse 0=1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=1 ∧
    exitCarry (Q 14).tail.reverse 0=1

theorem returning_phase15_head_fourteen_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B) (hB14 : B.headD 0=14) :
    PhaseFifteenNineteenHeadTrace Q V B ∧ PhaseFourteenSecondPullbackTrace Q := by
  have ht := htrace
  rcases ht with ⟨hends,h16,_,_,hV2rule⟩
  have hV2 := hV2rule hB14
  rcases hends with ⟨_,hVheads,_,hmap14,_,_⟩
  have hVtail : exitCarry V.tail.reverse 0=0 := by
    rcases hVheads with ⟨_,h0⟩|⟨h6,_⟩
    · exact h0
    · exact False.elim ((by decide : (2 : Nat)≠6) (hV2.symm.trans h6))
  rcases h16 with ⟨_,hBne,hrow15,_⟩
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
  have hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    intro x hx
    apply h14.1 x
    rw [hrow14]
    exact List.mem_append_left _ hx
  have hmap :
      phase14Prefix (N152CarrySeparation.NeutralRunInverse.aligned V 0 0)=
        (11::B)++[16] := by
    simpa only [hrow15] using hmap14
  obtain ⟨X,hVX,hUX,hX,hXne,hAX,hXone,hAXone,hUtail⟩ :=
    phase14_head_fourteen_second_pullback V
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) B
      hV hU hV2 hVtail rfl hBne hB14 hmap
  refine ⟨htrace,X,hX,hXne,hAX,hrow13.trans hVX,hrow14.trans hUX,
    hXone,hAXone,?_⟩
  simpa only [hrow14] using hUtail

theorem returning_phase12_two_head_fourteen_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      (B.headD 0=14 → PhaseFourteenSecondPullbackTrace Q) := by
  obtain ⟨B,htrace⟩ := returning_phase12_two_fifteen_nineteen_head_trace Q h P hrow12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ := returning_phase12_two_fourteen_prefix Q h P hrow12
  refine ⟨B,htrace,?_⟩
  intro hB14
  exact (returning_phase15_head_fourteen_second Q h (phase12Prefix P) B
    hrow13 hrow14 htrace hB14).2

#print axioms returning_phase15_head_fourteen_second
#print axioms returning_phase12_two_head_fourteen_second
end UniformCapLeftTailDynamics
