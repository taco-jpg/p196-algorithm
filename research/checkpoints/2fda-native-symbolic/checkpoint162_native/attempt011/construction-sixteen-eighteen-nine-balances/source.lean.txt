import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceNineReturnSlice05

/-!
Local balances for the third-nine alternative in the SAME [16,18,9*b,...]
source. Accepted generic equal/interior balances and the output18 boundary
are reused. The private output18/zero-port utility is an exact attributed copy
from accepted NineSixteenRestriction source 883fdae5.
No actual witness or earlier terminal port is chosen by these list lemmas.
Source-only preparation; native and independent review are pending.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_uncons overflow_uncons)
open Actual196FourteenSourceNineReturnSlice
  (growing_equal_balance nongrowing_eighteen_upper_one_impossible)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem eighteen_low_zero_high_zero
    (a z : Nat) (_hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (he : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit,Nat.add_zero] at he
  have ha10 : a < 10 := by omega
  have haz10 : a+z < 10 := by omega
  rw [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt haz10] at he
  have hA : a = 9 := by omega
  have hZ : z = 0 := by omega
  exact ⟨hA,hZ,by simp only [hA,SevenColumn.carry]⟩

theorem five_family_equal_second_small_fourth_impossible
    (v B w : Nat) (hB1 : 1 ≤ B) (hB8 : B ≤ 8) (hw : w+1 < B)
    (s : List Nat) (h : OverflowTail [v,B,w] s (v+9) 1 1) : False := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨C,b,_s2,_hs2,hC,hb,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,r,_s3,_hs3,_hD,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨hAeq,hAlow,_haone⟩ := growing_equal_balance v 1 A a b
    (by decide) hA ha hb (by simpa using hy1) (by simpa using hv1) hy2
  rw [hAlow,hAeq] at hv2
  rw [hAeq] at hy2
  have hvalue : 0+B = lowDigit C a + lowDigit (0+9*a) b := by
    simpa using hv2
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 0 B a C b r
    hB1 hB8 ha hC hb hr (by simpa using hy2) hvalue hy3
  rw [hAlow,hClow,hCeq] at hv3
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb0 | hb1
  · rw [hb0] at hv3
    change w = D%10+(B+r)%10 at hv3
    rw [Nat.mod_eq_of_lt (by omega : B+r < 10)] at hv3
    omega
  · rw [hb1] at hv3
    change w = (D+1)%10+(B+9+r)%10 at hv3
    have hmod : (B+9+r)%10 = B-1+r := by omega
    rw [hmod] at hv3
    omega

theorem five_family_four_four_twelve_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [4,12,v] s 13 1 1) :
    False := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs2,_hB,hb,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAlow,_haone⟩ := growing_equal_balance 4 1 A a b
    (by decide) hA ha hb (by simpa using hy1) (by simpa using hv1) hy2
  rw [hAlow,hAeq] at hv2
  rw [hAeq] at hy2
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with ha0 | ha1
  · rw [ha0] at hv2
    have hv2' : 12 = B%10+b%10 := by
      simpa only [SevenColumn.lowDigit,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hv2
    rw [Nat.mod_eq_of_lt (by omega : b < 10)] at hv2'
    have hm := Nat.mod_lt B (by decide : 0 < 10)
    omega
  · rw [ha1] at hv2 hy2
    change (9+b)/10 = 1 at hy2
    have hb1 : b = 1 := by omega
    rw [hb1] at hv2
    change 12 = (B+1)%10 at hv2
    have hm := Nat.mod_lt (B+1) (by decide : 0 < 10)
    omega

theorem five_family_eight_nine_four_growing_upper
    (v : Nat) (s : List Nat) (h : OverflowTail [9,4,v] s 17 1 1) :
    v ≤ 13 := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs2,hB,hb,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,r,_s3,_hs3,_hC,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 8 1 1 A a b
    (by decide) (by decide) (by decide) hA ha hb
    (by simpa using hy1) (by simpa using hv1) hy2
  rw [hAlow,hAeq] at hv2
  rw [hAeq] at hy2
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 1 3 a B b r
    (by decide) (by decide) ha hB hb hr hy2 hv2 hy3
  rw [hAlow,hBlow,hBeq] at hv3
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb0 | hb1
  · rw [hb0] at hv3
    change v = C%10+(3+r)%10 at hv3
    rw [Nat.mod_eq_of_lt (by omega : 3+r < 10)] at hv3
    have hm := Nat.mod_lt C (by decide : 0 < 10)
    omega
  · rw [hb1] at hv3
    change v = (C+1)%10+(12+r)%10 at hv3
    have hm := Nat.mod_lt (C+1) (by decide : 0 < 10)
    have hmod : (12+r)%10 = 2+r := by omega
    rw [hmod] at hv3
    omega

theorem five_family_two_two_six_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,2,6,3] s 0 0) :
    s = [1,1,3,1] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hp0 : z0 = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using heq1
  have hp1 : z1 = 0 := by simpa using hport1
  rw [hlow1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 6 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by simpa using heq2
  have hp2 : z2 = 0 := by simpa using hport2
  rw [hlow2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 3 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 1 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem five_family_four_four_twelve_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,4,12,7] s 0 0) :
    s = [2,2,6,3] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hp0 : z0 = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hp1 : z1 = 0 := by simpa using hport1
  rw [hlow1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  have hp2 : z2 = 0 := by simpa using hport2
  rw [hlow2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 7 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 3 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem five_family_eight_nine_four_high_nongrowing_source
    (k : Nat) (hk : k < 2) (s : List Nat)
    (h : NoOverflow [8,9,4,15+k] s 0 0) :
    s = [4,4,12,7] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,haport,hAlow⟩ := nongrowing_inverse_unique 8 A 0 0 a
    (by decide) (by decide) (by decide) hA (by decide) ha hy0 hv0
  have hA4 : A = 4 := by simpa using hAeq
  have ha0 : a = 0 := by simpa using haport
  rw [hAlow,ha0] at tail0
  obtain ⟨B,b,_s2,hs1,_hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hboundary : B = 4 ∧ b = 1 ∧ SevenColumn.carry B 0 = 0 := by
    simp only [SevenColumn.carry] at hy1 ⊢
    simp only [SevenColumn.lowDigit] at hv1
    omega
  obtain ⟨hB4,hb1,hBlow⟩ := hboundary
  rw [hBlow,hb1] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hcport,hClow⟩ := nongrowing_inverse_unique 4 C 0 1 c
    (by decide) (by decide) (by decide) hC (by decide) hc hy2 hv2
  have hC12 : C = 12 := by simpa using hCeq
  have hc0 : c = 0 := by simpa using hcport
  rw [hClow,hc0] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hzport,_hDlow⟩ := nongrowing_inverse_unique (15+k) D 1 0 z
    (by omega) (by omega) (by omega) hD (by decide) hz hy3 hv3
  have hD7 : D = 7 := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hA4,hB4,hC12,hD7]

theorem five_family_sixteen_eighteen_nine_nongrowing_cases
    (v : Nat) (hv : v = 10 ∨ v = 13 ∨ v = 18)
    (s : List Nat) (h : NoOverflow [16,18,9,v] s 0 0) :
    ∃ k, k < 2 ∧ s = [8,9,4,15+k] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,haport,hAlow⟩ := nongrowing_inverse_unique 16 A 0 0 a
    (by decide) (by decide) (by decide) hA (by decide) ha hy0 hv0
  have hA8 : A = 8 := by simpa using hAeq
  have ha0 : a = 0 := by simpa using haport
  rw [hAlow,ha0] at tail0
  obtain ⟨B,b,_s2,hs1,_hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hB9,hb0,hBlow⟩ := eighteen_low_zero_high_zero B b hb hy1 hv1
  rw [hBlow,hb0] at tail1
  obtain ⟨C,c,_s3,hs2,_hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hboundary : C = 4 ∧ c = 1 ∧ SevenColumn.carry C 0 = 0 := by
    simp only [SevenColumn.carry] at hy2 ⊢
    simp only [SevenColumn.lowDigit] at hv2
    omega
  obtain ⟨hC4,hc1,hClow⟩ := hboundary
  rw [hClow,hc1] at tail2
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases hv with rfl | rfl | rfl
  · obtain ⟨hDeq,_hzport,_hDlow⟩ := nongrowing_inverse_unique 10 D 0 1 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
    have hD15 : D = 15 := by simpa using hDeq
    cases tail3
    refine ⟨0,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,hA8,hB9,hC4,hD15]
  · obtain ⟨hDeq,_hzport,_hDlow⟩ := nongrowing_inverse_unique 13 D 0 1 z
      (by decide) (by decide) (by decide) hD (by decide) hz hy3 hv3
    have hD16 : D = 16 := by simpa using hDeq
    cases tail3
    refine ⟨1,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,hA8,hB9,hC4,hD16]
  · exact False.elim (nongrowing_eighteen_upper_one_impossible D z hD hz hy3 hv3)

#print axioms five_family_equal_second_small_fourth_impossible
#print axioms five_family_four_four_twelve_growing_impossible
#print axioms five_family_eight_nine_four_growing_upper
#print axioms five_family_two_two_six_three_nongrowing_source
#print axioms five_family_four_four_twelve_seven_nongrowing_source
#print axioms five_family_eight_nine_four_high_nongrowing_source
#print axioms five_family_sixteen_eighteen_nine_nongrowing_cases

end Actual196TwoFourteenOuterOneZero
