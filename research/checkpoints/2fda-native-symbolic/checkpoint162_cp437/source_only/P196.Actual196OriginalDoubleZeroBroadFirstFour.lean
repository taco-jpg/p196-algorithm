import Lean
import P196.Actual196OriginalDoubleZeroFirstFour

/-! The same complete C frame with C25>=15. The boundary range is propagated
without assuming C25=15; existing carry-window authority is imported. -/
namespace Actual196OriginalDoubleZeroBroadFirstFour
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


macro "doubleZeroBroadPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OriginalDoubleZeroFirstFour
    (`Actual196OriginalDoubleZeroFirstFour ++ n.getId)))

theorem same_successor_double_zero_broad_first_four
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 29<V) (hC10 : C 10=0) (hC11 : C 11=10)
    (hblock : ∀ j, 12≤j → j≤21 → C j=18)
    (hC22 : C 22=12) (hC23 : C 23=7) (hC24 : C 24=12) (hC25 : 9≤C 25) :
    S 0=10 ∧ S 1=4 ∧ S 2=14 ∧ S 3=16 ∧ S 4=11 ∧
    S 12=13 ∧ S 13=15 ∧ (∀ j, 14≤j → j≤20 → S j=18) ∧
    S 21=16 ∧ S 22=13 ∧ S 23=12 ∧ 6≤S 24 ∧ S 24≤12 := by
  have hC12 : C 12=18 := hblock 12 (by decide) (by decide)
  have hC13 : C 13=18 := hblock 13 (by decide) (by decide)
  have hC14 : C 14=18 := hblock 14 (by decide) (by decide)
  have hC15 : C 15=18 := hblock 15 (by decide) (by decide)
  have hC16 : C 16=18 := hblock 16 (by decide) (by decide)
  have hC17 : C 17=18 := hblock 17 (by decide) (by decide)
  have hC18 : C 18=18 := hblock 18 (by decide) (by decide)
  have hC19 : C 19=18 := hblock 19 (by decide) (by decide)
  have hC20 : C 20=18 := hblock 20 (by decide) (by decide)
  have hC21 : C 21=18 := hblock 21 (by decide) (by decide)
  have hVW := frame.width_RS
  have hB10 : B 10≤2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 10 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 10 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 10 (by omega)] at he
    rw [show V-1-10=V-11 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB11 : B 11=1 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 11 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 11 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 11 (by omega)] at he
    rw [show V-1-11=V-12 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB12 : B 12=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 12 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 12 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 12 (by omega)] at he
    rw [show V-1-12=V-13 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB13 : B 13=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 13 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 13 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 13 (by omega)] at he
    rw [show V-1-13=V-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB14 : B 14=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 14 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 14 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 14 (by omega)] at he
    rw [show V-1-14=V-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB15 : B 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 15 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 15 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 15 (by omega)] at he
    rw [show V-1-15=V-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB16 : B 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 16 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 16 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 16 (by omega)] at he
    rw [show V-1-16=V-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB17 : B 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 17 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 17 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 17 (by omega)] at he
    rw [show V-1-17=V-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB18 : B 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 18 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 18 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 18 (by omega)] at he
    rw [show V-1-18=V-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB19 : B 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 19 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 19 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 19 (by omega)] at he
    rw [show V-1-19=V-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB20 : B 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 20 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 20 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 20 (by omega)] at he
    rw [show V-1-20=V-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB21 : B 21=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 21 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 21 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 21 (by omega)] at he
    rw [show V-1-21=V-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB22 : B 22=5 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 22 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 22 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 22 (by omega)] at he
    rw [show V-1-22=V-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB23 : B 23=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 23 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 23 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 23 (by omega)] at he
    rw [show V-1-23=V-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB24eq : B 24=4+carry C (V-25) := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 24 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 24 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 24 (by omega)] at he
    rw [show V-1-24=V-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hB24 : 4≤B 24 ∧ B 24≤5 := by
    have hb := carry_bounded C V frame.admissible_C.2.2.1 (V-25) (by omega)
    omega
  have hB25 : B 24=4 → B 25=9 := by
    intro hB24four
    have hbound := frame.admissible_C.2.2.1 25 (by omega)
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) C V 25 frame.admissible_C (by decide) (by omega)
    have he := folded_emission_no_overflow C V 25 (by omega) frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 25 (by omega)] at he
    rw [show V-1-25=V-26 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD10 : D 10≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 10 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 10 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 10 (by omega)] at he
    rw [show V-1-10=V-11 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD11 : D 11=3 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 11 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 11 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 11 (by omega)] at he
    rw [show V-1-11=V-12 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD12 : D 12=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 12 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 12 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 12 (by omega)] at he
    rw [show V-1-12=V-13 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD13 : D 13=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 13 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 13 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 13 (by omega)] at he
    rw [show V-1-13=V-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD14 : D 14=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 14 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 14 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 14 (by omega)] at he
    rw [show V-1-14=V-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD15 : D 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 15 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 15 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 15 (by omega)] at he
    rw [show V-1-15=V-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD16 : D 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 16 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 16 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 16 (by omega)] at he
    rw [show V-1-16=V-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD17 : D 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 17 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 17 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 17 (by omega)] at he
    rw [show V-1-17=V-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD18 : D 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 18 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 18 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 18 (by omega)] at he
    rw [show V-1-18=V-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD19 : D 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 19 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 19 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 19 (by omega)] at he
    rw [show V-1-19=V-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD20 : D 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 20 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 20 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 20 (by omega)] at he
    rw [show V-1-20=V-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD21 : D 21=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 21 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 21 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 21 (by omega)] at he
    rw [show V-1-21=V-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD22 : D 22=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 22 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 22 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 22 (by omega)] at he
    rw [show V-1-22=V-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD23 : D 23=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 23 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 23 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 23 (by omega)] at he
    rw [show V-1-23=V-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD24 : 9≤D 24 ∧ D 24≤12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) B V 24 frame.admissible_B (by decide) (by omega)
    have he := folded_emission_no_overflow B V 24 (by omega) frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 24 (by omega)] at he
    rw [show V-1-24=V-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hD25 : D 24=9 → D 25=18 := by
    intro hD24nine
    have hl24 : carry B 24=1 := by
      have hb := carry_bounded B V frame.admissible_B.2.2.1 23 (by omega)
      change (B 23+carry B 23)/10=1
      rw [hB23]
      omega
    have hr25 := carry_bounded B V frame.admissible_B.2.2.1 (V-25) (by omega)
    have he24 := folded_emission_no_overflow B V 24 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 24 (by omega)] at he24
    change D 24=(B 24+carry B 24)%10+(B 24+carry B (V-1-24))%10 at he24
    rw [show V-1-24=V-25 by omega,hl24] at he24
    have hB24four : B 24=4 := by omega
    have hrev25 : carry B (V-25)=0 := by omega
    have hB25nine : B 25=9 := hB25 hB24four
    have hl25 : carry B 25=0 := by
      change (B 24+carry B 24)/10=0
      rw [hB24four,hl24]
      decide
    have hrev26 : carry B (V-26)=0 := by
      have hb := carry_bounded B V frame.admissible_B.2.2.1 (V-26) (by omega)
      have ht := (folded_carry_transition B V 25 (by omega) frame.admissible_B.2.2.2.1).2
      rw [show V-1-25=V-26 by omega,hB25nine,hrev25] at ht
      omega
    have he25 := folded_emission_no_overflow B V 25 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 25 (by omega)] at he25
    change D 25=(B 25+carry B 25)%10+(B 25+carry B (V-1-25))%10 at he25
    rw [hB25nine,hl25,show V-1-25=V-26 by omega,hrev26] at he25
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he25
  have hD24branch : (D 24=9 ∧ D 25=18) ∨ 10≤D 24 := by
    by_cases h9 : D 24=9
    · exact Or.inl ⟨h9,hD25 h9⟩
    · exact Or.inr (by omega)
  have hR11 : R 11=7 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 11 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 11 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 11 (by omega)] at he
    rw [show V-1-11=V-12 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR12 : R 12=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 12 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 12 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 12 (by omega)] at he
    rw [show V-1-12=V-13 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR13 : R 13=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 13 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 13 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 13 (by omega)] at he
    rw [show V-1-13=V-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR14 : R 14=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 14 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 14 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 14 (by omega)] at he
    rw [show V-1-14=V-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR15 : R 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 15 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 15 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 15 (by omega)] at he
    rw [show V-1-15=V-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR16 : R 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 16 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 16 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 16 (by omega)] at he
    rw [show V-1-16=V-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR17 : R 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 17 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 17 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 17 (by omega)] at he
    rw [show V-1-17=V-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR18 : R 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 18 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 18 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 18 (by omega)] at he
    rw [show V-1-18=V-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR19 : R 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 19 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 19 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 19 (by omega)] at he
    rw [show V-1-19=V-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR20 : R 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 20 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 20 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 20 (by omega)] at he
    rw [show V-1-20=V-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR21 : R 21=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 21 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 21 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 21 (by omega)] at he
    rw [show V-1-21=V-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR22 : R 22=6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 22 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 22 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 22 (by omega)] at he
    rw [show V-1-22=V-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hR23 : R 23=6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 23 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 23 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 23 (by omega)] at he
    rw [show V-1-23=V-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    rcases hD24branch with ⟨h9,h25⟩ | hhi <;> omega
  have hR24 : R 24≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) D V 24 frame.admissible_D (by decide) (by omega)
    have he := folded_emission_no_overflow D V 24 (by omega) frame.admissible_D.2.2.2.1 frame.mode_D
    rw [frame.map_DR 24 (by omega)] at he
    rw [show V-1-24=V-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    rcases hD24branch with ⟨h9,h25⟩ | hhi <;> omega
  have hR0 : R 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_R
  have hR1 : R 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) frame.prefix_R
  have hR2 : R 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) frame.prefix_R
  have hR3 : R 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) frame.prefix_R
  have hR4 : R 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) frame.prefix_R
  have hRcarry1 : carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hR0]
    all_goals decide +kernel
  have hS0 : S 0=10 := by
    have he := next_column_overflow_outer R V frame.admissible_R.1 frame.mode_R
    rw [frame.map_RS 0 (by omega),hRcarry1,hR0] at he
    omega
  have hS1 : S 1=4 := by
    have z0 : carry R 0=0 := rfl
    have l0 := carry_bounded R V frame.admissible_R.2.2.1 0 (by omega)
    have l1 := carry_bounded R V frame.admissible_R.2.2.1 1 (by omega)
    have t1 : carry R 1=(R 0+carry R 0)/10 := rfl
    have r1 := carry_bounded R V frame.admissible_R.2.2.1 (V-1) (by omega)
    have r2 := carry_bounded R V frame.admissible_R.2.2.1 (V-2) (by omega)
    have r3 := carry_bounded R V frame.admissible_R.2.2.1 (V-3) (by omega)
    have r4 := carry_bounded R V frame.admissible_R.2.2.1 (V-4) (by omega)
    have b1 := (folded_carry_transition R V 1 (by omega) frame.admissible_R.2.2.2.1).2
    rw [show V-1-1=V-2 by omega] at b1
    have b2 := (folded_carry_transition R V 2 (by omega) frame.admissible_R.2.2.2.1).2
    rw [show V-1-2=V-3 by omega] at b2
    have b3 := (folded_carry_transition R V 3 (by omega) frame.admissible_R.2.2.2.1).2
    rw [show V-1-3=V-4 by omega] at b3
    have he := (eThreeSevenFolded% growing_emission) R V 1 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 1 (by omega)] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    omega
  have hS2 : S 2=14 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 2 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 2 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 2 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS3 : S 3=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 3 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 3 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 3 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS4 : S 4=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 4 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 4 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 4 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS12 : S 12=13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 12 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 12 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 12 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS13 : S 13=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 13 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 13 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 13 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS14 : S 14=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 14 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 14 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 14 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS15 : S 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 15 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 15 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 15 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS16 : S 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 16 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 16 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 16 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS17 : S 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 17 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 17 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 17 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS18 : S 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 18 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 18 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 18 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS19 : S 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 19 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 19 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 19 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS20 : S 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 20 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 20 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 20 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS21 : S 21=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 21 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 21 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 21 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS22 : S 22=13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 22 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 22 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 22 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS23 : S 23=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 23 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 23 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 23 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hS24 : 6≤S 24 ∧ S 24≤12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroBroadPrior% local_carry_window) R V 24 frame.admissible_R (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) R V 24 frame.admissible_R (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 24 (by omega)] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  refine ⟨hS0,hS1,hS2,hS3,hS4,hS12,hS13,?_,hS21,hS22,hS23,hS24⟩
  intro j hj hk
  have cases : j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 := by omega
  rcases cases with h | h | h | h | h | h | h <;> subst j <;> assumption


#print axioms Actual196OriginalDoubleZeroBroadFirstFour.same_successor_double_zero_broad_first_four

end Actual196OriginalDoubleZeroBroadFirstFour
