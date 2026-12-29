import P196.Actual196FourteenETinyFifthObstruction

/-!
Exact five-column balances after the SAME retained Q=[11,5,12,1+9*c,E-1+9*d].
The exceptional source-nine value is excluded only by the explicit fifth set.
The complete terminal reverse carry remains in both relations.
Source-only preparation; no native execution or inverse enumeration.
-/
namespace Actual196FiveFamilyFinalFZeroQContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem final_f_zero_q_nongrowing_source
    (c d E : Nat) (hc : c < 2) (hd : d < 2)
    (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (src : List Nat)
    (h : NoOverflow [11,5,12,1+9*c,E-1+9*d] src 0 0) :
    ∃ X n, X < 19 ∧ n < 2 ∧
      src = [5,12,15,10+4*c,X] ∧
      SevenColumn.carry X n = c ∧
      E-1+9*d = lowDigit X 1 + lowDigit X n ∧
      10*c+1 ≤ X ∧ X ≤ 10*c+8 ∧
      E-1+9*d = 2*(X-10*c)+1+n := by
  have _hd_preserved := hd
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have h0 : a0 = 5 ∧ z0 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  rcases h0 with ⟨rfl,rfl⟩
  have hl0 : SevenColumn.carry 5 0 = 0 := by decide
  rw [hl0] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have h1 : a1 = 12 ∧ z1 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases h1 with ⟨rfl,rfl⟩
  have hl1 : SevenColumn.carry 12 0 = 1 := by decide
  rw [hl1] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 15 ∧ z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  rcases h2 with ⟨rfl,rfl⟩
  have hl2 : SevenColumn.carry 15 1 = 1 := by decide
  rw [hl2] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 10+4*c ∧ z3 = c := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 1 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨X,n,_r4,hs4,hX,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hDlow : 3 ≤ E-1+9*d := by
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  have hDne : E-1+9*d ≠ 9 := by
    rcases hE with rfl | rfl | rfl | rfl <;> omega
  have hshape : 10*c+1 ≤ X ∧ X ≤ 10*c+8 ∧
      E-1+9*d = 2*(X-10*c)+1+n := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with hc0 | hc1
    · have hsum : X+n < 10 := by
        simp only [hc0,SevenColumn.carry] at hy4
        omega
      have hXne : X ≠ 9 := by
        intro hX9
        simp only [hX9,SevenColumn.lowDigit] at hv4
        omega
      have hl : X+1 < 10 := by omega
      have hv := hv4
      simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hl,
        Nat.mod_eq_of_lt hsum] at hv
      simp only [hc0,Nat.mul_zero,Nat.zero_add,Nat.sub_zero]
      omega
    · have hsum : 10 ≤ X+n ∧ X+n < 20 := by
        simp only [hc1,SevenColumn.carry] at hy4
        omega
      have hXlow : 10 ≤ X := by
        by_cases hsmall : 10 ≤ X
        · exact hsmall
        · have hX9 : X = 9 := by omega
          have hn1 : n = 1 := by omega
          simp only [hX9,hn1,SevenColumn.lowDigit] at hv4
          omega
      have hmod1 : (X+1)%10 = X-9 := by omega
      have hmodn : (X+n)%10 = X+n-10 := by omega
      have hv := hv4
      simp only [SevenColumn.lowDigit,hmod1,hmodn] at hv
      simp only [hc1,Nat.mul_one]
      omega
  cases tail4
  refine ⟨X,n,hX,hn,?_,hy4,hv4,hshape.1,hshape.2.1,hshape.2.2⟩
  rw [hs0,hs1,hs2,hs3,hs4,h3.1]

theorem final_f_zero_q_middle_growing_source
    (c X : Nat) (hc : c < 2) (src : List Nat)
    (h : OverflowTail [12,15,10+4*c,X] src 14 1 1) :
    ∃ u v w Y y n, u < 2 ∧ v < 2 ∧ w < 2 ∧ y < 2 ∧ n < 2 ∧
      Y < 19 ∧ src = [7+9*u,8+9*v,2+4*c+9*w,Y] ∧
      SevenColumn.carry (2+4*c+9*w) y = w ∧
      SevenColumn.carry Y n = y ∧
      X = lowDigit Y w + lowDigit (2+4*c+9*w) y ∧ X ≤ 12+4*c := by
  obtain ⟨a,u,_s1,hs1,ha,hu,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨haeq,hlowa⟩ := growing_source_balance 5 7 1 a u r1
    (by decide) (by decide) (by decide) ha hu hr1 hy1 hv1 hrev1
  rw [hlowa,haeq] at tail1
  obtain ⟨b,v,_s2,hs2,hb,hv,hy2,hval2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hbeq,hlowb⟩ := growing_source_balance 7 8 u b v r2
    (by decide) (by decide) hu hb hv hr2 hy2 hval2 hrev2
  rw [hlowb,hbeq] at tail2
  obtain ⟨C,w,_s3,hs3,hC,hw,hy3,hval3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hval3' : 8+(2+4*c) = lowDigit C v + lowDigit (8+9*v) w := by omega
  obtain ⟨hCeq,hlowC⟩ := growing_source_balance 8 (2+4*c) v C w r3
    (by omega) (by omega) hv hC hw hr3 hy3 hval3' hrev3
  rw [hlowC,hCeq] at tail3
  obtain ⟨Y,y,_s4,hs4,hY,hy,hy4,hval4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have hupper := (growing_output_bounds (2+4*c) w X Y y hw hy hy4 hval4).2
  cases tail4
  refine ⟨u,v,w,Y,y,n,hu,hv,hw,hy,hn,hY,?_,hy4,hterminal,hval4,by omega⟩
  rw [hs1,hs2,hs3,hs4,haeq,hbeq,hCeq]

theorem final_f_zero_q_high_fifth_restriction
    (c d E X n : Nat) (hc : c < 2) (hd : d < 2) (hn : n < 2)
    (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (hXlo : 10*c+1 ≤ X) (hXhi : X ≤ 12+4*c)
    (hvalue : E-1+9*d = 2*(X-10*c)+1+n) :
    c = 1 → d = 0 ∨ E = 4 ∨ E = 5 := by
  intro hc1
  have _hc_preserved := hc
  have _hd_preserved := hd
  have _hXlo_preserved := hXlo
  rcases hE with rfl | rfl | rfl | rfl <;> omega

end Actual196FiveFamilyFinalFZeroQContinuation

#print axioms Actual196FiveFamilyFinalFZeroQContinuation.final_f_zero_q_nongrowing_source
#print axioms Actual196FiveFamilyFinalFZeroQContinuation.final_f_zero_q_middle_growing_source
#print axioms Actual196FiveFamilyFinalFZeroQContinuation.final_f_zero_q_high_fifth_restriction
