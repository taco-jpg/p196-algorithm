import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenNineSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadFourteenExclusion

/-! The remaining head9 row has a forced next coefficient14 on the
SAME phase15 tail. All earlier complete traces and the head14 exclusion
survive; this is a necessary restriction, not a branch exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseSixteenPrefix
open PhaseFifteenNineteenHead PhaseFifteenNineSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem nine_row_reverse_ports (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=9) :
    c=1 ∧ b=1 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,hc,_,hb⟩|⟨_,_,_,h12,_⟩|⟨_,_,_,h10,_⟩|
    ⟨_,_,_,h14,_⟩|⟨_,_,_,h12,_⟩
  · exact ⟨hc,hb⟩
  · exact False.elim ((by decide : (9:Nat)≠12) (hx.symm.trans h12))
  · exact False.elim ((by decide : (9:Nat)≠10) (hx.symm.trans h10))
  · exact False.elim ((by decide : (9:Nat)≠14) (hx.symm.trans h14))
  · exact False.elim ((by decide : (9:Nat)≠12) (hx.symm.trans h12))

theorem returning_phase15_head_nine_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B) (hB9 : B.headD 0=9) :
    ∃ X, B=9::14::X ∧ bounded X ∧ exitCarry X.reverse 1=0 ∧
      Q 15=11::9::14::X ∧
      Q 16=(0::9::N152CarrySeparation.NeutralRunInverse.aligned X 1 1)++[14] := by
  let U := N152CarrySeparation.NeutralRunInverse.aligned V 0 0
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
  let E := phase16Prefix D
  have ht := htrace
  rcases ht with ⟨hends,h16,_,hstate,_⟩
  have hports := nine_row_reverse_ports _ _ _ _ _ hstate hB9
  rcases hends with ⟨hVne,hVhead,_,hmap14,_,_⟩
  rcases h16 with ⟨hB,_,hrow15,_,_,hD,hrow16,hrow17,hE,_⟩
  have h14 := h 14 (by decide)
  have hU : bounded U := by
    intro x hx
    apply h14.1 x
    rw [hrow14]
    exact List.mem_append_left _ hx
  have hu : U.headD 0=4 ∨ U.headD 0=13 := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons v T =>
      rcases hVhead with ⟨hv,hc⟩|⟨hv,hc⟩
      · change v=2 at hv
        change exitCarry T.reverse 0=0 at hc
        left
        simp only [U,aligned_cons,hv,hc,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,List.headD_cons]
      · change v=6 at hv
        change exitCarry T.reverse 0=1 at hc
        right
        simp only [U,aligned_cons,hv,hc,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceMod,List.headD_cons]
  have hm : phase14Prefix U=(11::B)++[16] := by
    simpa only [hrow15] using hmap14
  have he : exitCarry E.tail.reverse 1=1 := by
    simpa only [hrow17,E,D] using hports.1
  obtain ⟨X,hBx,hX,hXzero⟩ := phase14_sixteen_head_nine_second
    U B D E hU hB hD hE hu hB9 hports.2 hm rfl rfl he
  have hDword :
      D=0::9::N152CarrySeparation.NeutralRunInverse.aligned X 1 1 := by
    simp only [D,hBx,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hXzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
  refine ⟨X,hBx,hX,hXzero,?_,?_⟩
  · simpa only [hBx] using hrow15
  · change Q 16=D++[14] at hrow16
    simpa only [hDword] using hrow16

/-- The original existential B, every full preceding trace and the
already reviewed head14 exclusion are preserved. -/
theorem returning_phase12_two_head_nine_second
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧ B.headD 0≠14 ∧
      (B.headD 0=9 →
        ∃ X, B=9::14::X ∧ bounded X ∧ exitCarry X.reverse 1=0 ∧
          Q 15=11::9::14::X ∧
          Q 16=(0::9::N152CarrySeparation.NeutralRunInverse.aligned X 1 1)++[14]) := by
  obtain ⟨B,htrace,hnot14⟩ := returning_phase12_two_head_fourteen_excluded
    Q h P hrow12
  obtain ⟨_,_,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  exact ⟨B,htrace,hnot14,returning_phase15_head_nine_second
    Q h (phase12Prefix P) B hrow14 htrace⟩

#print axioms returning_phase15_head_nine_second
#print axioms returning_phase12_two_head_nine_second
end UniformCapLeftTailDynamics
