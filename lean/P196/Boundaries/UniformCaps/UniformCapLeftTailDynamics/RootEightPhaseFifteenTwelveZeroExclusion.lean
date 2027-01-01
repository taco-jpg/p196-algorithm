import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveZeroLater
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenHeadNineExclusion

/-! Exclude only the phase15 head12/reverse-tail0 row, retaining the
same B and the two surviving correlated actual phase17/19/21 rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwelvePrefix PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseFifteenNineteenHead PhaseFifteenTwelveZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem twelve_zero_row_ports (a e c x b : Nat)
    (hs : PhaseFifteenNineteenHeadState a e c x b) (hx : x=12) (hb : b=0) :
    a=11 ∧ c=0 := by
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨_,_,_,h9,_⟩|⟨ha,_,hc,_,_⟩|⟨_,_,_,h10,_⟩|
    ⟨_,_,_,h14,_⟩|⟨_,_,_,_,hb1⟩
  · exact False.elim ((by decide : (12:Nat)≠9) (hx.symm.trans h9))
  · exact ⟨ha,hc⟩
  · exact False.elim ((by decide : (12:Nat)≠10) (hx.symm.trans h10))
  · exact False.elim ((by decide : (12:Nat)≠14) (hx.symm.trans h14))
  · exact False.elim ((by decide : (0:Nat)≠1) (hb.symm.trans hb1))

theorem returning_phase15_head_twelve_zero_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (V B : List Nat) (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hB12 : B.headD 0=12) (hBtail : exitCarry B.tail.reverse 1=0) :
    False := by
  have _ := h
  cases B with
  | nil =>
    change (0:Nat)=12 at hB12
    exact False.elim ((by decide : (0:Nat)≠12) hB12)
  | cons b C =>
    have hb : b=12 := by simpa only [List.headD_cons] using hB12
    subst b
    let D := N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1
    have ht := htrace
    rcases ht with ⟨_,h16,h19,hstate,_⟩
    have hports := twelve_zero_row_ports _ _ _ _ _ hstate hB12 hBtail
    rcases h16 with ⟨hB,_,_,_,_,hD,_,hrow17,hE,hrow18,_⟩
    have hC : bounded C := by
      intro y hy
      exact hB y (List.mem_cons_of_mem 12 hy)
    have hCrev : exitCarry C.reverse 1=0 := by
      simpa only [List.tail_cons] using hBtail
    have hEbound : bounded (Q 17) := by
      rw [hrow17]
      exact hE
    have hEform : Q 17=phase16Prefix D := hrow17
    have hUform :
        Q 18=N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1 := by
      rw [hrow17]
      exact hrow18
    rcases h19 with ⟨h18trace,_,h19heads⟩
    rcases h18trace with ⟨hU,he18,_,_,hmap18,_,_,_,_⟩
    have hUbound : bounded (Q 18) := by
      rw [he18]
      exact hU
    have hm18 : phase18Prefix (Q 18)=Q 19++[4] := by
      rw [he18]
      exact hmap18
    have hAtail : exitCarry (Q 19).tail.reverse 0=0 := by
      rcases h19heads with ⟨_,hc,_⟩|⟨_,hc,_⟩ <;> exact hc
    exact phase16_twelve_zero_eighteen_rejected C D (Q 17) (Q 18) (Q 19)
      hC hD hEbound hUbound hCrev rfl hEform hports.2 hUform hm18
      hports.1 hAtail

/-- The same existential B and every full trace are retained. The
remaining paired states fix actual phase19 and phase21 heads and ports. -/
theorem returning_phase12_two_phase19_head_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) :
    let V := phase12Prefix P
    ∃ B, PhaseFifteenNineteenHeadTrace Q V B ∧
      B.headD 0≠14 ∧ B.headD 0≠9 ∧
      (((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
       ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
          B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1)) ∧
      (Q 19).headD 0=13 ∧ (Q 21).headD 0=7 ∧
      exitCarry (Q 19).tail.reverse 0=0 ∧
      exitCarry (Q 21).tail.reverse 1=1 := by
  obtain ⟨B,htrace,hnot14,hnot9,_⟩ :=
    returning_phase12_two_heads_ten_twelve Q h P hrow12
  have hs := htrace.2.2.2.1
  simp only [PhaseFifteenNineteenHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  have hrows :
      ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
        B.headD 0,exitCarry B.tail.reverse 1)=(13,4,0,10,0) ∨
      ((Q 19).headD 0,(Q 17).headD 0,exitCarry (Q 17).tail.reverse 1,
        B.headD 0,exitCarry B.tail.reverse 1)=(13,9,0,12,1) := by
    rcases hs with ⟨_,_,_,h9,_⟩|⟨_,_,_,h12,hb0⟩|
      ⟨ha,he,hc,h10,hb⟩|⟨_,_,_,h14,_⟩|⟨ha,he,hc,h12,hb⟩
    · exact False.elim (hnot9 h9)
    · exact False.elim (returning_phase15_head_twelve_zero_rejected
        Q h (phase12Prefix P) B htrace h12 hb0)
    · left
      simp only [ha,he,hc,h10,hb]
    · exact False.elim (hnot14 h14)
    · right
      simp only [ha,he,hc,h12,hb]
  have h19head : (Q 19).headD 0=13 := by
    rcases hrows with hr|hr <;>
      exact congrArg (fun p : Nat×Nat×Nat×Nat×Nat => p.1) hr
  have h19trace := htrace.2.2.1
  rcases h19trace with ⟨_,h20trace,h19heads⟩
  have hp19 : exitCarry (Q 19).tail.reverse 0=0 ∧ (Q 21).headD 0=7 := by
    rcases h19heads with ⟨h11,_,_⟩|⟨_,hc,hs⟩
    · exact False.elim ((by decide : (13:Nat)≠11) (h19head.symm.trans h11))
    · exact ⟨hc,hs⟩
  rcases h20trace with ⟨_,_,_,_,_,_,_,_,_,_,h21heads⟩
  have htail21 : exitCarry (Q 21).tail.reverse 1=1 := by
    rcases h21heads with ⟨h3,_⟩|⟨_,hc⟩
    · exact False.elim ((by decide : (7:Nat)≠3) (hp19.2.symm.trans h3))
    · exact hc
  exact ⟨B,htrace,hnot14,hnot9,hrows,h19head,hp19.2,hp19.1,htail21⟩

#print axioms returning_phase15_head_twelve_zero_rejected
#print axioms returning_phase12_two_phase19_head_thirteen
end UniformCapLeftTailDynamics
