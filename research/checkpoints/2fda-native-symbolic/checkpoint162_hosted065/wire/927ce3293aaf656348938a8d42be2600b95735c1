import P196.Actual196FiveFamilyFinalFZeroNongrowingBalances

/-!
Growing source relations for the SAME FinalF zero branch.
The head-ten source uses lower carry0, including its original reverse carry1.
All endpoint bits are distinct from the earlier original-family parameters.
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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem growing_final_f_zero_one
    (E : Nat) (hE : E = 2 ∨ E = 4)
    (src : List Nat) (h : OverflowTail [0,13,7,E] src 10 1 1) :
    E = 4 ∧ ∃ p q, p < 2 ∧ q < 2 ∧ q ≤ p ∧
      src = [9,3,4+9*p,9*q] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    1 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
  have hbw : b = 3 ∧ w = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
    omega
  rcases hbw with ⟨rfl,rfl⟩
  have hbl : SevenColumn.carry 3 1 = 0 := by decide
  rw [hbl] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨hceq,hlowc⟩ := growing_source_balance 3 4 0 c x r3
    (by decide) (by decide) (by decide) hc hx hr3 hy3 hv3 hrev3
  rw [hlowc,hceq] at tail3
  obtain ⟨e,y,_s4,hs4,he,hybit,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have hE4 : E = 4 := by
    have hbound := (growing_output_bounds 4 x E e y hx hybit hy4 hv4).1
    omega
  have heq : e = 9*y ∧ y ≤ x := by
    have hxcases : x = 0 ∨ x = 1 := by omega
    have hycases : y = 0 ∨ y = 1 := by omega
    rcases hxcases with rfl | rfl <;> rcases hycases with rfl | rfl <;>
      simp only [hE4,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hterminal ⊢ <;> omega
  refine ⟨hE4,x,y,hx,hybit,heq.2,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,ha9,hceq,heq.1]

theorem growing_final_f_zero_ten
    (p q : Nat) (hp : p < 2) (hq : q < 2) (hqp : q ≤ p)
    (src : List Nat) (h : OverflowTail [9,3,4+9*p,9*q] src 9 0 1) :
    (p = 0 ∧ q = 0 ∧ src = [9,13,0,0]) ∨
      (p = 0 ∧ q = 0 ∧ src = [9,13,9,9]) ∨
      (p = 1 ∧ q = 1 ∧ src = [9,13,18,0]) ∨
      (p = 1 ∧ q = 1 ∧ src = [9,13,18,9]) := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  have haz : a = 9 ∧ z = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
    omega
  rcases haz with ⟨rfl,rfl⟩
  have hal : SevenColumn.carry 9 0 = 0 := by decide
  rw [hal] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hrev⟩ := tail2.outer_carry
  have hbw : b = 13 ∧ w = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2 hrev
    omega
  rcases hbw with ⟨rfl,rfl⟩
  have hbl : SevenColumn.carry 13 0 = 1 := by decide
  rw [hbl] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hcx : (p = 0 ∧ c = 0 ∧ x = 0) ∨
      (p = 0 ∧ c = 9 ∧ x = 1) ∨ (p = 1 ∧ c = 18 ∧ x = 1) := by
    change (13+x)/10 = 1 at hy3
    change 4+9*p = (c+1)%10 + (13+x)%10 at hv3
    change (c+r3)/10 = x at hrev3
    have hmod13 : (13+x)%10 = 3+x := by omega
    rw [hmod13] at hv3
    have hcases : x = 0 ∨ x = 1 := by omega
    rcases hcases with hx0 | hx1
    · have hsum : c+r3 < 10 := by omega
      have hcne : c ≠ 9 := by
        intro hc9
        have hv := hv3
        rw [hc9,hx0] at hv
        omega
      have hmodc : (c+1)%10 = c+1 := Nat.mod_eq_of_lt (by omega)
      rw [hmodc] at hv3
      omega
    · have hsum : 10 ≤ c+r3 ∧ c+r3 < 20 := by omega
      by_cases hc9 : c = 9
      · have hv := hv3
        rw [hc9,hx1] at hv
        omega
      · have hc10 : 10 ≤ c := by omega
        have hmodc : (c+1)%10 = c-9 := by omega
        rw [hmodc] at hv3
        omega
  obtain ⟨e,y,_s4,hs4,he,hybit,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have hce : (p = 0 ∧ q = 0 ∧ c = 0 ∧ e = 0) ∨
      (p = 0 ∧ q = 0 ∧ c = 9 ∧ e = 9) ∨
      (p = 1 ∧ q = 1 ∧ c = 18 ∧ e = 0) ∨
      (p = 1 ∧ q = 1 ∧ c = 18 ∧ e = 9) := by
    rcases hcx with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hterminal
      omega
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hterminal
      omega
    · change (18+y)/10 = 1 at hy4
      change 9*q = (e+1)%10 + (18+y)%10 at hv4
      change (e+n)/10 = y at hterminal
      have hmod18 : (18+y)%10 = 8+y := by omega
      rw [hmod18] at hv4
      have hq1 : q = 1 := by omega
      have hycases : y = 0 ∨ y = 1 := by omega
      rcases hycases with hy0 | hy1
      · have he0 : e = 0 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨rfl,hq1,rfl,he0⟩))
      · have he9 : e = 9 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨rfl,hq1,rfl,he9⟩))
  cases tail4
  rw [hs1,hs2,hs3,hs4]
  rcases hce with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;> simp

theorem growing_final_f_zero_two_two_impossible
    (src : List Nat) (h : OverflowTail [7,8,2,2] src 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail1.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hrev
  rw [hlow,heq] at tail1
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z b w r2
    (by decide) (by decide) hz hb hw hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,x,_s3,_hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hw1,hx0,hc9,hlow3⟩ := growing_minus_one_balance
    3 w c x (by decide) hw hc hx hy3 hv3
  rw [hlow3,hc9,hx0] at tail3
  obtain ⟨e,y,_s4,_hs4,_he,hybit,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hm := Nat.mod_lt (e+1) (by decide : 0 < 10)
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
  omega

theorem growing_final_f_zero_two_four_source
    (E : Nat) (hE : E = 12 ∨ E = 9 ∨ E = 14 ∨ E = 5 ∨ E = 4 ∨ E = 7)
    (src : List Nat) (h : OverflowTail [7,8,4,E] src 11 1 1) :
    (E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9) ∧
      ∃ a b c d, a < 2 ∧ b < 2 ∧ c < 2 ∧ d < 2 ∧
        src = [5+9*a,3+9*b,1+9*c,E-1+9*d] := by
  obtain ⟨a,z,_s1,hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hrev⟩ := tail1.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hrev
  rw [hlow,heq] at tail1
  obtain ⟨b,w,_s2,hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z b w r2
    (by decide) (by decide) hz hb hw hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨c,x,_s3,hs3,hc,hx,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 3 1 w c x r3
    (by decide) (by decide) hw hc hx hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨e,y,_s4,hs4,he,hybit,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨n,hn,hterminal⟩ := tail4.outer_carry
  have hupper := (growing_output_bounds 1 x E e y hx hybit hy4 hv4).2
  have hEsmall : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9 := by omega
  have hv4' : 1+(E-1) = lowDigit e x + lowDigit (1+9*x) y := by omega
  obtain ⟨heq4,_hlow4⟩ := growing_source_balance 1 (E-1) x e y n
    (by omega) (by omega) hx he hybit hn hy4 hv4' hterminal
  refine ⟨hEsmall,z,w,x,y,hz,hw,hx,hybit,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq,heq2,heq3,heq4]

end Actual196FiveFamilyFinalFZeroBalances

#print axioms Actual196FiveFamilyFinalFZeroBalances.growing_final_f_zero_one
#print axioms Actual196FiveFamilyFinalFZeroBalances.growing_final_f_zero_ten
#print axioms Actual196FiveFamilyFinalFZeroBalances.growing_final_f_zero_two_two_impossible
#print axioms Actual196FiveFamilyFinalFZeroBalances.growing_final_f_zero_two_four_source
