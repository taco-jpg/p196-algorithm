import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineLater
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecondPhysical

/-! Exclude the remaining head9 alternative using the actual phase19
and phase21 reverse-tail guards, retaining the original complete trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix
open PhaseFifteenNineteenHead PhaseFifteenNineLater
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem nine_row_later_ports (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=9) :
    a=11 ∧ c=1 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨ha,_,hc,_,_⟩|⟨_,_,_,h12,_⟩|⟨_,_,_,h10,_⟩|
    ⟨_,_,_,h14,_⟩|⟨_,_,_,h12,_⟩
  · exact ⟨ha,hc⟩
  · exact False.elim ((by decide : (9:Nat)≠12) (hx.symm.trans h12))
  · exact False.elim ((by decide : (9:Nat)≠10) (hx.symm.trans h10))
  · exact False.elim ((by decide : (9:Nat)≠14) (hx.symm.trans h14))
  · exact False.elim ((by decide : (9:Nat)≠12) (hx.symm.trans h12))

theorem returning_phase15_head_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B) (hB9 : B.headD 0=9) :
    False := by
  obtain ⟨X,_,_,_,_,hQ16⟩ := returning_phase15_head_nine_second
    Q h V B hrow14 htrace hB9
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  let U := N152CarrySeparation.NeutralRunInverse.aligned E 1 1
  let K := N152CarrySeparation.NeutralRunInverse.aligned X 1 1
  have ht := htrace
  rcases ht with ⟨_,h16,h19,hstate,_⟩
  have hports := nine_row_later_ports _ _ _ _ _ hstate hB9
  rcases h16 with ⟨_,_,_,_,_,hD,hrow16,hrow17,hE,hrow18,_⟩
  have hDfront : N152CarrySeparation.NeutralRunInverse.aligned B 1 1=0::9::K :=
    List.append_cancel_right (hrow16.symm.trans hQ16)
  have hK : bounded K := by
    intro x hx
    exact hD x (by rw [hDfront]; simp [hx])
  have hEbound : bounded (Q 17) := by
    rw [hrow17]
    exact hE
  have hEform : Q 17=phase16Prefix (0::9::K) := by
    simpa only [hDfront] using hrow17
  have hUform :
      Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
    rw [hrow17]
    exact hrow18
  rcases h19 with ⟨h18trace,h20trace,h19heads⟩
  rcases h18trace with ⟨hU,he18,hA,_,hmap18,hrow20,_,_,_⟩
  rcases h20trace with ⟨hW,_,_,hmap20,_,_,_,_,_,_,h21heads⟩
  have hUbound : bounded (Q 18) := by
    rw [he18]
    exact hU
  have hWbound : bounded (Q 20) := by
    rw [hrow20]
    exact hW
  have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
    rw [he18]
    exact hmap18
  have hm20 : phase20Prefix (Q 20)=Q 21++[16] := by
    rw [hrow20]
    exact hmap20
  have hp19 : exitCarry (Q 19).tail.reverse 0=0 ∧ (Q 21).headD 0=3 := by
    rcases h19heads with ⟨_,hc,hs⟩|⟨h13,_,_⟩
    · exact ⟨hc,hs⟩
    · exact False.elim ((by decide : (11:Nat)≠13) (hports.1.symm.trans h13))
  have htail21 : exitCarry (Q 21).tail.reverse 1=0 := by
    rcases h21heads with ⟨_,hc⟩|⟨h7,_⟩
    · exact hc
    · exact False.elim ((by decide : (3:Nat)≠7) (hp19.2.symm.trans h7))
  exact phase16_zero_nine_twenty_rejected K (Q 17) (Q 18) (Q 19) (Q 20) (Q 21)
    hK hEbound hUbound hA hWbound hEform hports.2 hUform hm18
    hports.1 hp19.1 hrow20 hm20 hp19.2 htail21

/-- The SAME existential B and every complete preceding trace remain.
The two excluded rows leave only phase15 tail heads10 and12. -/
theorem returning_phase12_two_heads_ten_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      B.headD 0≠14 ∧ B.headD 0≠9 ∧ B.headD 0∈[10,12] := by
  obtain ⟨B,htrace,hnot14⟩ := returning_phase12_two_head_fourteen_excluded
    Q h P hrow12
  obtain ⟨_,_,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hnot9 : B.headD 0≠9 := by
    intro hB9
    exact returning_phase15_head_nine_rejected Q h (phase12Prefix P) B
      hrow14 htrace hB9
  have hs := htrace.2.2.2.1
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  have hsupport : B.headD 0∈[10,12] := by
    rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,_,h12,_⟩|⟨_,_,_,h10,_⟩|
      ⟨_,_,_,h14,_⟩|⟨_,_,_,h12,_⟩
    · exact False.elim (hnot9 h9)
    · simpa only [h12] using (by decide : (12:Nat)∈[10,12])
    · simpa only [h10] using (by decide : (10:Nat)∈[10,12])
    · exact False.elim (hnot14 h14)
    · simpa only [h12] using (by decide : (12:Nat)∈[10,12])
  exact ⟨B,htrace,hnot14,hnot9,hsupport⟩

#print axioms returning_phase15_head_nine_rejected
#print axioms returning_phase12_two_heads_ten_twelve
end UniformCapLeftTailDynamics
