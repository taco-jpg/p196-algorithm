import P196.Actual196FiveFamilyFinalFBalances

/-!
Exact nongrowing relations for the retained FinalF zero arm.
These five-column proofs preserve every emitted-nine alternative.
The complete actual maps and original caller are attached separately.
Source-only preparation; no native execution has occurred.
-/
namespace Actual196FiveFamilyFinalFZeroBalances

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ng_final_f_zero
    (src : List Nat) (h : NoOverflow [16,10,14,4,0] src 0 0) :
    src = [8,5,7,2,0] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 8 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 5 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 7 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 7 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 2 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem ng_final_f_zero_eight
    (src : List Nat) (h : NoOverflow [8,5,7,2,0] src 0 0) :
    src = [4,2,13,10,9] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 4 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 2 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 13 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 13 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 10 ∧ z3 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 10 1 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 9 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rw [hlast]

theorem ng_final_f_zero_four
    (src : List Nat) (h : NoOverflow [4,2,13,10,9] src 0 0) :
    src = [2,1,6,15,4] ∨ src = [2,1,6,15,9] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 1 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 6 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 6 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 15 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 15 0 = 1 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 4 ∨ a4 = 9 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl <;> simp

theorem ng_final_f_zero_two
    (E : Nat) (hE : E = 4 ∨ E = 9)
    (src : List Nat) (h : NoOverflow [2,1,6,15,E] src 0 0) :
    src = [1,0,13,7,2] ∨ src = [1,0,13,7,4] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 1 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 1 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 0 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 0 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 13 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 13 0 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 7 ∧ z3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  rcases h3 with ⟨rfl,rfl⟩
  have hl3 : SevenColumn.carry 7 1 = 0 := by decide
  rw [hl3] at tail3
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlast : a4 = 2 ∨ a4 = 4 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases hlast with rfl | rfl <;> simp

theorem ng_final_f_zero_ten_prefix
    (src : List Nat) (h : NoOverflow [10,9,3] src 0 0) :
    src = [5,4,11] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 4 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 4 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hlast : a2 = 11 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  cases tail2
  rw [hs0,hs1,hs2]
  rw [hlast]

theorem ng_final_f_zero_nine_cases
    (C E : Nat)
    (hcase : (C = 0 ∧ E = 0) ∨ (C = 9 ∧ E = 9) ∨
      (C = 18 ∧ E = 0) ∨ (C = 18 ∧ E = 9))
    (src : List Nat) (h : NoOverflow [9,9,13,C,E] src 0 0) :
    (∃ A B, src = [4,9,16,A,B]) ∨
      src = [4,14,16,4,4] ∨ src = [4,14,16,9,4] ∨
      src = [4,14,16,9,9] ∨ src = [4,14,16,8,10] ∨
      src = [4,14,16,8,9] ∨ src = [4,14,16,8,14] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hz0',hl0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hl0,hz0'] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : (a1 = 9 ∧ z1 = 1) ∨ (a1 = 14 ∧ z1 = 1) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hl1 : SevenColumn.carry 9 0 = 0 := by decide
    rw [hl1] at tail1
    obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have h2 : a2 = 16 ∧ z2 = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases h2 with ⟨rfl,rfl⟩
    obtain ⟨a3,z3,_r3,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨a4,z4,_r4,hs4,_ha4,_hz4,_hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
    cases tail4
    exact Or.inl ⟨a3,a4,by rw [hs0,hs1,hs2,hs3,hs4,h0]⟩
  · have hl1 : SevenColumn.carry 14 0 = 1 := by decide
    rw [hl1] at tail1
    obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have h2 : a2 = 16 ∧ z2 = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases h2 with ⟨rfl,rfl⟩
    have hl2 : SevenColumn.carry 16 1 = 1 := by decide
    rw [hl2] at tail2
    obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have h3 : (C = 9 ∧ a3 = 4 ∧ z3 = 0) ∨
        (C = 9 ∧ a3 = 9 ∧ z3 = 0) ∨ (C = 18 ∧ a3 = 8 ∧ z3 = 1) := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have h34 : (a3 = 4 ∧ a4 = 4) ∨ (a3 = 9 ∧ a4 = 4) ∨
        (a3 = 9 ∧ a4 = 9) ∨ (a3 = 8 ∧ a4 = 10) ∨
        (a3 = 8 ∧ a4 = 9) ∨ (a3 = 8 ∧ a4 = 14) := by
      rcases h3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
      · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
        omega
    cases tail4
    rw [hs0,hs1,hs2,hs3,hs4,h0]
    rcases h34 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem ng_final_f_zero_fourteen_cases
    (D E : Nat)
    (hcase : (D = 4 ∧ E = 4) ∨ (D = 9 ∧ E = 4) ∨
      (D = 9 ∧ E = 9) ∨ (D = 8 ∧ E = 10) ∨
      (D = 8 ∧ E = 9) ∨ (D = 8 ∧ E = 14))
    (src : List Nat) (h : NoOverflow [4,14,16,D,E] src 0 0) :
    src = [2,7,8,2,2] ∨ src = [2,7,8,4,12] ∨
      src = [2,7,8,4,9] ∨ src = [2,7,8,4,14] ∨
      src = [2,7,8,4,5] ∨ src = [2,7,8,4,4] ∨ src = [2,7,8,4,7] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 2 ∧ z0 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 2 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 7 ∧ z1 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 7 0 = 0 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 8 ∧ z2 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 8 0 = 0 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : (D = 4 ∧ a3 = 2 ∧ z3 = 0) ∨
      (D = 9 ∧ a3 = 4 ∧ z3 = 1) ∨ (D = 8 ∧ a3 = 4 ∧ z3 = 0) := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  obtain ⟨a4,z4,_r4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have h34 : (a3 = 2 ∧ a4 = 2) ∨ (a3 = 4 ∧ a4 = 12) ∨
      (a3 = 4 ∧ a4 = 9) ∨ (a3 = 4 ∧ a4 = 14) ∨
      (a3 = 4 ∧ a4 = 5) ∨ (a3 = 4 ∧ a4 = 4) ∨ (a3 = 4 ∧ a4 = 7) := by
    rcases h3 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4]
  rcases h34 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

end Actual196FiveFamilyFinalFZeroBalances

#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_eight
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_four
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_two
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_ten_prefix
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_nine_cases
#print axioms Actual196FiveFamilyFinalFZeroBalances.ng_final_f_zero_fourteen_cases
