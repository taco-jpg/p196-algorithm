import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyTenNineZeroMode
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The two genuine growing steps after the fixed nongrowing ancestry.
The exceptional growing head ten uses source nine with initial lower carry
zero. All reverse bits in both frames are retained independently.
Source-only candidate; no native execution is performed by this source author.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem five_family_one_zero_ten_growing_fifth
    (C E : Nat) (hC1 : 1 ≤ C) (hC3 : C ≤ 3)
    (s : List Nat) (h : OverflowTail [0,10,C,E] s 10 1 1) :
    ∃ r n z G, r < 2 ∧ n < 2 ∧ z < 2 ∧ G < 19 ∧
      s = [9,0,C+9*r,G] ∧ E ≤ C+10 ∧
      SevenColumn.carry (C+9*r) n = r ∧
      E = lowDigit G r + lowDigit (C+9*r) n ∧
      SevenColumn.carry G z = n := by
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hdivA := Nat.mod_add_div (A+1) 10
  change 0 = (A+1)%10+(10+a)%10 at hv0
  have ha0 : a = 0 := by omega
  have hA9 : A = 9 := by omega
  rw [hA9,ha0] at tail0
  change OverflowTail [10,C,E] _ 9 1 0 at tail0
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (9+b)/10 = 0 at hy1
  have hb0 : b = 0 := by omega
  obtain ⟨c,hc,hreverseB⟩ := tail1.outer_carry
  change (B+c)/10 = b at hreverseB
  have hdivB := Nat.mod_add_div (B+1) 10
  change 10 = (B+1)%10+(9+b)%10 at hv1
  have hB0 : B = 0 := by omega
  rw [hB0,hb0] at tail1
  change OverflowTail [C,E] _ 0 0 0 at tail1
  obtain ⟨D,r,_s3,hs2,hD,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨G,n,_s4,hs3,hG,hn,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hDvalue,hDlow⟩ :=
    growing_source_balance 0 C 0 D r n hC1 (by omega)
      (by decide) hD hr hn hy2
      (by simpa only [Nat.zero_add, Nat.mul_zero] using hv2) hy3
  have hprevious : SevenColumn.carry (C+9*r) n = r := by
    simpa only [hDvalue] using hy3
  have hvalue : E = lowDigit G r + lowDigit (C+9*r) n := by
    rw [hDlow,hDvalue] at hv3
    exact hv3
  have hEbound : E ≤ C+10 := by
    have he := hvalue
    change E = (G+r)%10+(C+9*r+n)%10 at he
    have hgmod := Nat.mod_lt (G+r) (by decide : 0 < 10)
    have hrcases : r = 0 ∨ r = 1 := by omega
    rcases hrcases with hr0 | hr1
    · rw [hr0] at he
      simp only [Nat.mul_zero,Nat.add_zero] at he
      omega
    · rw [hr1] at he
      simp only [Nat.mul_one] at he
      omega
  obtain ⟨z,hz,hterminal⟩ := tail3.outer_carry
  cases tail3
  refine ⟨r,n,z,G,hr,hn,hz,hG,?_,hEbound,hprevious,hvalue,hterminal⟩
  rw [hs0,hs1,hs2,hs3,hA9,hB0,hDvalue]

theorem five_family_ten_nine_zero_three_plus_growing_fifth
    (r G : Nat) (hr : r < 2)
    (s : List Nat)
    (h : OverflowTail [9,0,3+9*r,G] s 9 0 1) :
    r = 0 ∧ 1 ≤ G ∧ G ≤ 12 ∧
    ∃ a b z F, a < 2 ∧ b < 2 ∧ z < 2 ∧ F < 19 ∧
      s = [9,10,2+9*a,F] ∧
      SevenColumn.carry (2+9*a) b = a ∧
      G = lowDigit F a + lowDigit (2+9*a) b ∧
      SevenColumn.carry F z = b ∧
      (G = 6 → F = 4+9*b ∧ SevenColumn.carry F a = b) := by
  obtain ⟨A,u,_s1,hs0,hA,hu,hy0,hv0,tail0⟩ := overflow_uncons h
  change (9+u)/10 = 1 at hy0
  have hu1 : u = 1 := by omega
  have hdivA := Nat.mod_add_div A 10
  change 9 = A%10+(9+u)%10 at hv0
  have hA9 : A = 9 := by omega
  rw [hA9,hu1] at tail0
  change OverflowTail [0,3+9*r,G] _ 9 0 1 at tail0
  obtain ⟨B,v,_s2,hs1,hB,hv,hy1,hv1,tail1⟩ := overflow_uncons tail0
  change (9+v)/10 = 1 at hy1
  have hv1bit : v = 1 := by omega
  obtain ⟨w,hw,hreverseB⟩ := tail1.outer_carry
  change (B+w)/10 = v at hreverseB
  have hdivB := Nat.mod_add_div B 10
  change 0 = B%10+(9+v)%10 at hv1
  have hB10 : B = 10 := by omega
  rw [hB10,hv1bit] at tail1
  change OverflowTail [3+9*r,G] _ 10 1 1 at tail1
  obtain ⟨C,a,_s3,hs2,hC,ha,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hthird := hv2
  change 3+9*r = (C+1)%10+(10+a)%10 at hthird
  have hmodC := Nat.mod_lt (C+1) (by decide : 0 < 10)
  have hr0 : r = 0 := by omega
  obtain ⟨F,b,_s4,hs3,hF,hb,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hthird3 : 1+2 = lowDigit C 1 + lowDigit (1+9*1) a := by
    simpa only [hr0,Nat.mul_zero,Nat.add_zero] using hv2
  obtain ⟨hCvalue,hClow⟩ :=
    growing_source_balance 1 2 1 C a b (by decide) (by decide)
      (by decide) hC ha hb hy2 hthird3 hy3
  have hprevious : SevenColumn.carry (2+9*a) b = a := by
    simpa only [hCvalue] using hy3
  have hvalue : G = lowDigit F a + lowDigit (2+9*a) b := by
    rw [hClow,hCvalue] at hv3
    exact hv3
  obtain ⟨hGlo,hGhi⟩ :=
    growing_output_bounds 2 a G F b ha hb hprevious hvalue
  obtain ⟨z,hz,hterminal⟩ := tail3.outer_carry
  have hG6 : G = 6 → F = 4+9*b ∧ SevenColumn.carry F a = b := by
    intro h6
    apply growing_source_balance 2 4 a F b z (by decide) (by decide)
      ha hF hb hz hprevious
    · simpa only [h6] using hvalue
    · exact hterminal
  cases tail3
  refine ⟨hr0,by omega,hGhi,a,b,z,F,ha,hb,hz,hF,?_,hprevious,hvalue,
    hterminal,hG6⟩
  rw [hs0,hs1,hs2,hs3,hA9,hB10,hCvalue]

#print axioms five_family_one_zero_ten_growing_fifth
#print axioms five_family_ten_nine_zero_three_plus_growing_fifth

end Actual196TwoFourteenOuterOneZero
