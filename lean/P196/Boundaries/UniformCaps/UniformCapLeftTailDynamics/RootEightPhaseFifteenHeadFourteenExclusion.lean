import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenFourteenSecondPhysical

/-! Exclude the correlated phase15 head14 row on the original Q.
The full phase14 image and its terminal16 identify the same remaining
target tail whose actual reverse inlet1 is already fixed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseFourteenPrefix PhaseFifteenNineteenHead
open PhaseFourteenHeadFourteenReset
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem fourteen_row_reverse_one (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=14) :
    b=1 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,_,h12,_⟩|⟨_,_,_,h10,_⟩|
    ⟨_,_,_,_,hb⟩|⟨_,_,_,h12,_⟩
  · exact False.elim ((by decide : (14 : Nat)≠9) (hx.symm.trans h9))
  · exact False.elim ((by decide : (14 : Nat)≠12) (hx.symm.trans h12))
  · exact False.elim ((by decide : (14 : Nat)≠10) (hx.symm.trans h10))
  · exact hb
  · exact False.elim ((by decide : (14 : Nat)≠12) (hx.symm.trans h12))

theorem returning_phase15_head_fourteen_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (hrow13 : Q 13=V)
    (hrow14 : Q 14=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B) (hB14 : B.headD 0=14) :
    False := by
  have hsecond := (returning_phase15_head_fourteen_second
    Q h V B hrow13 hrow14 htrace hB14).2
  obtain ⟨X,_,_,hR,_,hUword,_,hRcarry,_⟩ := hsecond
  have ht := htrace
  rcases ht with ⟨hends,h16,_,hstate,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨hB,hBne,hrow15,_⟩
  have hc : exitCarry B.tail.reverse 1=1 :=
    fourteen_row_reverse_one _ _ _ _ _ hstate hB14
  have hBword : B=14::B.tail := by
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b C =>
      have hb : b=14 := by simpa only [List.headD_cons] using hB14
      simp only [List.tail_cons,hb]
  have hC : bounded B.tail := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem 14 hx
  have hmapQ : phase14Prefix (Q 14)=Q 15++[16] := by
    simpa only [hrow14] using hmap14
  have hmapR :
      phase14Prefix (4::9::N152CarrySeparation.NeutralRunInverse.aligned X 0 0)=
        (11::B)++[16] := by
    simpa only [hUword,hrow15] using hmapQ
  have hfull :
      phase14Prefix (4::9::N152CarrySeparation.NeutralRunInverse.aligned X 0 0)=
        (11::14::B.tail)++[16] :=
    hmapR.trans (congrArg (fun L : List Nat => (11::L)++[16]) hBword)
  have hzero := (phase14_four_nine_tail_zero
    (N152CarrySeparation.NeutralRunInverse.aligned X 0 0)
    B.tail hR hC hRcarry hfull).2
  exact False.elim ((by decide : (0 : Nat)≠1) (hzero.symm.trans hc))

/-- The original complete traces survive. Only their head14 alternative
is removed; the original Q and existential B are unchanged. -/
theorem returning_phase12_two_head_fourteen_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧ B.headD 0≠14 := by
  obtain ⟨B,htrace⟩ := returning_phase12_two_fifteen_nineteen_head_trace
    Q h P hrow12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  refine ⟨B,htrace,?_⟩
  intro hB14
  exact returning_phase15_head_fourteen_rejected Q h (phase12Prefix P) B
    hrow13 hrow14 htrace hB14

#print axioms returning_phase15_head_fourteen_rejected
#print axioms returning_phase12_two_head_fourteen_excluded
end UniformCapLeftTailDynamics
