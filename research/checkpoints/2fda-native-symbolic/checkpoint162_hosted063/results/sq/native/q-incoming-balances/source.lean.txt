import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness
import P196.Actual196FourteenSourceNineReturnSlice05

/-! Exact incoming frames after the SAME fixed-S six-predecessor restriction.
The fourth column closes the growing Q predecessor; both nongrowing
source-nine alternatives remain. Source-only; Root owns native execution. -/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem five_family_four_ten_one_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [10,1,18] s 13 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,_hB,hb,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAvalue,hAlow⟩ :=
    growing_source_balance 4 6 1 A a b (by decide) (by decide)
      (by decide) hA ha hb hy0 hv0 hy1
  have hprevious : SevenColumn.carry (6+9*a) b = a := by
    simpa only [hAvalue] using hy1
  have hemit : 1 = lowDigit B a + lowDigit (6+9*a) b := by
    rw [hAlow,hAvalue] at hv1
    exact hv1
  have hbound := growing_output_bounds 6 a 1 B b ha hb hprevious hemit
  omega

theorem five_family_four_ten_one_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [4,10,1,18] s 0 0) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_hAvalue,haz,hAlow⟩ :=
    nongrowing_inverse_unique 4 A 0 0 a (by decide) (by decide)
      (by decide) hA (by decide) ha hy0 hv0
  have ha0 : a = 0 := by simpa using haz
  rw [hAlow,ha0] at tail0
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_hBvalue,hbz,hBlow⟩ :=
    nongrowing_inverse_unique 10 B 0 0 b (by decide) (by decide)
      (by decide) hB (by decide) hb hy1 hv1
  have hb0 : b = 0 := by simpa using hbz
  rw [hBlow,hb0] at tail1
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_hCvalue,hcz,hClow⟩ :=
    nongrowing_inverse_unique 1 C 0 0 c (by decide) (by decide)
      (by decide) hC (by decide) hc hy2 hv2
  have hc1 : c = 1 := by simpa using hcz
  rw [hClow,hc1] at tail2
  obtain ⟨D,d,_s4,_hs3,hD,hd,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  exact Actual196FourteenSourceNineReturnSlice.nongrowing_eighteen_upper_one_impossible
    D d hD hd hy3 hv3

private theorem q_zero_source
    (A a y : Nat) (ha : a < 2)
    (hcarry : SevenColumn.carry A a = y)
    (hzero : 0 = lowDigit A 0 + lowDigit A a) :
    A = 10*y ∧ a = 0 ∧ SevenColumn.carry A 0 = y := by
  have hdiv := Nat.mod_add_div A 10
  have hdiva := Nat.mod_add_div (A+a) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at *
  refine ⟨?_,?_,?_⟩ <;> omega

theorem five_family_nine_zero_four_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [9,0,4,16] s 0 0) :
    s = [4,10,1,18] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAvalue,ha1,hAlow⟩ := nine_zero_ports A a hA ha hy0 hv0
  rw [hAlow,ha1] at tail0
  obtain ⟨B,b,_s2,hs1,_hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBvalue,hb0,hBlow⟩ := q_zero_source B b 1 hb hy1 hv1
  rw [hBlow,hb0] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hceq,hClow⟩ :=
    nongrowing_inverse_unique 4 C 1 0 c (by decide) (by decide)
      (by decide) hC (by decide) hc hy2 hv2
  have hCvalue : C = 1 := by simpa using hCeq
  have hc1 : c = 1 := by simpa using hceq
  rw [hClow,hc1] at tail2
  obtain ⟨D,d,_s4,hs3,hD,hd,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hdeq,_hDlow⟩ :=
    nongrowing_inverse_unique 16 D 0 1 d (by decide) (by decide)
      (by decide) hD (by decide) hd hy3 hv3
  have hDvalue : D = 18 := by simpa using hDeq
  cases tail3
  rw [hs0,hs1,hs2,hs3,hAvalue,hBvalue,hCvalue,hDvalue]

theorem five_family_eighteen_zero_nine_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [18,0,9,12] s 0 0) :
    s = [9,0,4,16] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hdiv := Nat.mod_add_div A 10
  have hdiva := Nat.mod_add_div (A+a) 10
  change (A+a)/10 = 0 at hy0
  change 18 = A%10+(A+a)%10 at hv0
  have hAvalue : A = 9 := by omega
  have ha0 : a = 0 := by omega
  rw [hAvalue,ha0] at tail0
  change NoOverflow [0,9,12] _ 0 0 at tail0
  obtain ⟨B,b,_s2,hs1,_hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBvalue,hb0,hBlow⟩ := q_zero_source B b 0 hb hy1 hv1
  rw [hBlow,hb0] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCvalue,hc1,hClow⟩ := nine_zero_ports C c hC hc hy2 hv2
  rw [hClow,hc1] at tail2
  obtain ⟨D,d,_s4,hs3,hD,hd,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hdeq,_hDlow⟩ :=
    nongrowing_inverse_unique 12 D 0 1 d (by decide) (by decide)
      (by decide) hD (by decide) hd hy3 hv3
  have hDvalue : D = 16 := by simpa using hDeq
  cases tail3
  rw [hs0,hs1,hs2,hs3,hAvalue,hBvalue,hCvalue,hDvalue]

theorem five_family_nine_nine_ten_two_plus_growing_source
    (v : Nat) (hv : v < 2) (s : List Nat)
    (h : OverflowTail [9,10,2+9*v] s 18 1 1) :
    v = 0 ∧ s = [0,9,12] := by
  have _hv_supplied : v < 2 := hv
  obtain ⟨A,a,_s1,hs0,hA,ha,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  have he0 := hv0
  change 9 = (A+1)%10+(18+a)%10 at he0
  have ha0 : a = 0 := by
    by_cases hz : a = 0
    · exact hz
    · have ha1 : a = 1 := by omega
      have hA9 : A = 9 := by omega
      have hb1 : b = 1 := by
        change (A+b)/10 = a at hy1
        omega
      have he1 := hv1
      simp only [hA9,hb1,SevenColumn.carry,SevenColumn.lowDigit,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he1
      have hmod := Nat.mod_lt (B+1) (by decide : 0 < 10)
      omega
  have hA0 : A = 0 := by
    have hreverse := hy1
    change (A+b)/10 = a at hreverse
    omega
  have hb1 : b = 1 := by
    have he1 := hv1
    simp only [hA0,SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.reduceDiv] at he1
    have hmod := Nat.mod_lt B (by decide : 0 < 10)
    omega
  have hB9 : B = 9 := by
    have he1 := hv1
    simp only [hA0,hb1,SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.reduceDiv,Nat.reduceMod] at he1
    have hdivB := Nat.mod_add_div B 10
    omega
  rw [hA0,hB9,hb1] at tail1
  change OverflowTail [2+9*v] _ 9 0 1 at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have hc1 : c = 1 := by
    change (9+c)/10 = 1 at hy2
    omega
  have he2 := hv2
  change 2+9*v = C%10+(9+c)%10 at he2
  have hmodC := Nat.mod_lt C (by decide : 0 < 10)
  have hv0bit : v = 0 := by omega
  obtain ⟨z,hz,hreverseC⟩ := tail2.outer_carry
  change (C+z)/10 = c at hreverseC
  have hdivC := Nat.mod_add_div C 10
  have hC12 : C = 12 := by omega
  cases tail2
  refine ⟨hv0bit,?_⟩
  rw [hs0,hs1,hs2,hA0,hB9,hC12]

private theorem fixed_nine_emission_sources (a x y z : Nat)
    (ha : a < 19) (hx : x < 2) (_hy : y < 2) (hz : z < 2)
    (hc : SevenColumn.carry a z = y)
    (he : 9 = lowDigit a x + lowDigit a z) :
    (a = 9 ∧ z = y ∧ x+y = 1 ∧ SevenColumn.carry a x = x) ∨
    (a = 4+10*y ∧ x+z = 1 ∧ SevenColumn.carry a x = y) := by
  by_cases h9 : a = 9
  · left
    refine ⟨h9,?_,?_,?_⟩ <;>
      simp only [h9,SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    by_cases hsmall : a < 9
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_⟩ <;> omega
    · have hlarge : 10 ≤ a := by omega
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_⟩ <;> omega

theorem five_family_nine_nine_ten_two_plus_nongrowing_sources
    (a b : Nat) (ha : a < 2) (hb : b < 2)
    (s : List Nat)
    (h : NoOverflow [9,9,10,2+9*a,4+9*b] s 0 0) :
    s = [4,9,15,5*a,12+4*b-10*a] ∨
      s = [4,14,14,10+5*a,11+5*b-10*a] := by
  obtain ⟨A,u,_s1,hs0,hA,hu,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAvalue,hu1,hAlow⟩ := nine_zero_ports A u hA hu hy0 hv0
  rw [hAlow,hu1] at tail0
  obtain ⟨B,v,_s2,hs1,hB,hv,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases fixed_nine_emission_sources B 0 1 v hB (by decide) (by decide) hv hy1 hv1 with
    ⟨hBvalue,hv1bit,_hsum,hBlow⟩ | ⟨hBeq,hvsum,hBlow⟩
  · rw [hBlow,hv1bit] at tail1
    obtain ⟨C,w,_s3,hs2,hC,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hweq,hClow⟩ :=
      nongrowing_inverse_unique 10 C 0 1 w (by decide) (by decide)
        (by decide) hC (by decide) hw hy2 hv2
    have hCvalue : C = 15 := by simpa using hCeq
    have hw0 : w = 0 := by simpa using hweq
    rw [hClow,hw0] at tail2
    obtain ⟨D,x,_s4,hs3,hD,hx,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,hxeq,hDlow⟩ :=
      nongrowing_inverse_unique (2+9*a) D 1 0 x (by omega) (by omega)
        (by omega) hD (by decide) hx hy3 hv3
    have hDvalue : D = 5*a := by omega
    have hxvalue : x = 1-a := by omega
    rw [hDlow,hxvalue] at tail3
    obtain ⟨E,y,_s5,hs4,hE,hy,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨hEeq,_hyeq,_hElow⟩ :=
      nongrowing_inverse_unique (4+9*b) E 0 (1-a) y (by omega) (by omega)
        (by omega) hE (by decide) hy hy4 hv4
    have hEvalue : E = 12+4*b-10*a := by omega
    cases tail4
    left
    rw [hs0,hs1,hs2,hs3,hs4,hAvalue,hBvalue,hCvalue,hDvalue,hEvalue]
  · have hBvalue : B = 14 := by simpa using hBeq
    have hv1bit : v = 1 := by omega
    rw [hBlow,hv1bit] at tail1
    obtain ⟨C,w,_s3,hs2,hC,hw,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hweq,hClow⟩ :=
      nongrowing_inverse_unique 10 C 1 1 w (by decide) (by decide)
        (by decide) hC (by decide) hw hy2 hv2
    have hCvalue : C = 14 := by simpa using hCeq
    have hw1 : w = 1 := by simpa using hweq
    rw [hClow,hw1] at tail2
    obtain ⟨D,x,_s4,hs3,hD,hx,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,hxeq,hDlow⟩ :=
      nongrowing_inverse_unique (2+9*a) D 1 1 x (by omega) (by omega)
        (by omega) hD (by decide) hx hy3 hv3
    have hDvalue : D = 10+5*a := by omega
    have hxvalue : x = 1-a := by omega
    rw [hDlow,hxvalue] at tail3
    obtain ⟨E,y,_s5,hs4,hE,hy,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨hEeq,_hyeq,_hElow⟩ :=
      nongrowing_inverse_unique (4+9*b) E 1 (1-a) y (by omega) (by omega)
        (by omega) hE (by decide) hy hy4 hv4
    have hEvalue : E = 11+5*b-10*a := by omega
    cases tail4
    right
    rw [hs0,hs1,hs2,hs3,hs4,hAvalue,hBvalue,hCvalue,hDvalue,hEvalue]

#print axioms five_family_four_ten_one_eighteen_growing_impossible
#print axioms five_family_four_ten_one_eighteen_nongrowing_impossible
#print axioms five_family_nine_zero_four_sixteen_nongrowing_source
#print axioms five_family_eighteen_zero_nine_twelve_nongrowing_source
#print axioms five_family_nine_nine_ten_two_plus_growing_source
#print axioms five_family_nine_nine_ten_two_plus_nongrowing_sources

end Actual196TwoFourteenOuterOneZero
