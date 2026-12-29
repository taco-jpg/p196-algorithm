import P196.Actual196ThreeTwoObstruction
import P196.Actual196FourteenSourceNineReturnSlice02

/-!
A narrow actual obstruction for the joint zero-bit row [15,9,1,3,3].
All incoming modes are considered through genuine previous_columns witnesses.
The source-nine alternatives are explicit. No whole D9 exclusion is claimed.
Source-only; native verification belongs to Root.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem ng_step
    (v x y : Nat) (p s : List Nat)
    (hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9) (hx : x < 2)
    (h : NoOverflow (v::p) s x y) :
    ∃ tail, s = (10*y+(v-x)/2)::tail ∧
      NoOverflow p tail y ((v-x)%2) := by
  obtain ⟨A,z,tail,hs,hA,hz,hy,he,ht⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  obtain ⟨hsource,hport,hlow⟩ :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      v A x y z hv hV hne hA hx hz hy he
  rw [hlow,hport] at ht
  exact ⟨tail,by rw [hs,hsource],ht⟩

private theorem ng_nine_zero_one
    (p s : List Nat) (h : NoOverflow (9::p) s 0 1) :
    (∃ tail, s = 9::tail ∧ NoOverflow p tail 0 1) ∨
    (∃ tail, s = 14::tail ∧ NoOverflow p tail 1 1) := by
  obtain ⟨A,z,tail,hs,hA,hz,hy,he,ht⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hz1 : z = 1 := by
    have hz' : z = 0 ∨ z = 1 := by omega
    rcases hz' with hz0 | hz1
    · simp only [hz0,SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy he
      omega
    · exact hz1
  have hcases : A = 9 ∨ A = 14 := by
    simp only [hz1,SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy he
    omega
  rcases hcases with h9 | h14
  · have hlow : SevenColumn.carry A 0 = 0 := by simp [h9,SevenColumn.carry]
    rw [hlow,hz1] at ht
    exact Or.inl ⟨tail,by rw [hs,h9],ht⟩
  · have hlow : SevenColumn.carry A 0 = 1 := by simp [h14,SevenColumn.carry]
    rw [hlow,hz1] at ht
    exact Or.inr ⟨tail,by rw [hs,h14],ht⟩

private theorem ng_zero_one_zero_impossible
    (p s : List Nat) (h : NoOverflow (0::p) s 1 0) : False := by
  obtain ⟨A,z,_tail,_hs,_hA,_hz,hy,he,_ht⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons h
  have hsum : A+z < 10 := by
    simp only [SevenColumn.carry] at hy
    omega
  by_cases h9 : A = 9
  · have hz0 : z = 0 := by omega
    simp only [h9,hz0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.add_zero,
      Nat.reduceMod] at he
    omega
  · have hsmall : A+1 < 10 := by omega
    have hleft : lowDigit A 1 = A+1 := Nat.mod_eq_of_lt hsmall
    have hright : lowDigit A z = A+z := Nat.mod_eq_of_lt hsum
    rw [hleft,hright] at he
    omega

private theorem width_five_time_two
    (t L : Nat) (digits : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) digits L) : 2 ≤ t := by
  have ht := actual_width_four_positive t L digits (by omega) hd
  obtain ⟨e,K,he,hw,_hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hearly := actual_width_four_positive (t-1) K e hK he
  omega

private theorem actual_nongrowing_five_relation
    (t L u v w x y : Nat) (digits : Nat → Nat)
    (hL : 6 ≤ L) (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [u,v,w,x,y])
    (hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [u,v,w,x,y] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum digits L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w,x,y] (wordPrefix (columnSum e K) 5) 0 0 := by
  have ht := actual_width_four_positive t L digits (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have himage : wordPrefix (nextColumns q K) 5 =
      wordPrefix (columnSum digits L) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4] =
      [columnSum digits L 0,columnSum digits L 1,columnSum digits L 2,
        columnSum digits L 3,columnSum digits L 4]
    have hm : ∀ i, i < L → nextColumns q K i = columnSum digits L i := hcols
    rw [hm 0 (by omega),hm 1 (by omega),hm 2 (by omega),
      hm 3 (by omega),hm 4 (by omega)]
  have ho := hmode q K ha hK (himage.trans hp)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  exact ⟨e,K,he,hKL,hw,hcols,ho,
    nongrowing_prefix q K 5 [u,v,w,x,y] ha hK ho (himage.trans hp)⟩

private theorem fifteen_nine_one_three_three_ng
    (s : List Nat) (h : NoOverflow [15,9,1,3,3] s 0 0) :
    s = [7,9,10,11,1] ∨ s = [7,14,10,1,1] := by
  obtain ⟨s1,hs0,ht0⟩ := ng_step 15 0 0 [9,1,3,3] s
    (by decide) (by decide) (by decide) (by decide) h
  change s = 7::s1 at hs0
  change NoOverflow [9,1,3,3] s1 0 1 at ht0
  rcases ng_nine_zero_one [1,3,3] s1 ht0 with h9 | h14
  · obtain ⟨a,hs1,ha⟩ := h9
    obtain ⟨s2,hsource2,tail2⟩ := ng_step 1 0 1 [3,3] a
      (by decide) (by decide) (by decide) (by decide) ha
    change a = 10::s2 at hsource2
    change NoOverflow [3,3] s2 1 1 at tail2
    obtain ⟨s3,hsource3,tail3⟩ := ng_step 3 1 1 [3] s2
      (by decide) (by decide) (by decide) (by decide) tail2
    change s2 = 11::s3 at hsource3
    change NoOverflow [3] s3 1 0 at tail3
    obtain ⟨s4,hsource4,tail4⟩ := ng_step 3 1 0 [] s3
      (by decide) (by decide) (by decide) (by decide) tail3
    change s3 = 1::s4 at hsource4
    change NoOverflow [] s4 0 0 at tail4
    cases tail4
    exact Or.inl (by rw [hs0,hs1,hsource2,hsource3,hsource4])
  · obtain ⟨a,hs1,ha⟩ := h14
    obtain ⟨s2,hsource2,tail2⟩ := ng_step 1 1 1 [3,3] a
      (by decide) (by decide) (by decide) (by decide) ha
    change a = 10::s2 at hsource2
    change NoOverflow [3,3] s2 1 0 at tail2
    obtain ⟨s3,hsource3,tail3⟩ := ng_step 3 1 0 [3] s2
      (by decide) (by decide) (by decide) (by decide) tail2
    change s2 = 1::s3 at hsource3
    change NoOverflow [3] s3 0 0 at tail3
    obtain ⟨s4,hsource4,tail4⟩ := ng_step 3 0 0 [] s3
      (by decide) (by decide) (by decide) (by decide) tail3
    change s3 = 1::s4 at hsource4
    change NoOverflow [] s4 0 1 at tail4
    cases tail4
    exact Or.inr (by rw [hs0,hs1,hsource2,hsource3,hsource4])

private theorem seven_nine_ten_eleven_one_ng
    (s : List Nat) (h : NoOverflow [7,9,10,11,1] s 0 0) :
    s = [3,9,15,5,0] ∨ s = [3,14,14,15,0] := by
  obtain ⟨s1,hs0,ht0⟩ := ng_step 7 0 0 [9,10,11,1] s
    (by decide) (by decide) (by decide) (by decide) h
  change s = 3::s1 at hs0
  change NoOverflow [9,10,11,1] s1 0 1 at ht0
  rcases ng_nine_zero_one [10,11,1] s1 ht0 with h9 | h14
  · obtain ⟨a,hs1,ha⟩ := h9
    obtain ⟨s2,hsource2,tail2⟩ := ng_step 10 0 1 [11,1] a
      (by decide) (by decide) (by decide) (by decide) ha
    change a = 15::s2 at hsource2
    change NoOverflow [11,1] s2 1 0 at tail2
    obtain ⟨s3,hsource3,tail3⟩ := ng_step 11 1 0 [1] s2
      (by decide) (by decide) (by decide) (by decide) tail2
    change s2 = 5::s3 at hsource3
    change NoOverflow [1] s3 0 0 at tail3
    obtain ⟨s4,hsource4,tail4⟩ := ng_step 1 0 0 [] s3
      (by decide) (by decide) (by decide) (by decide) tail3
    change s3 = 0::s4 at hsource4
    change NoOverflow [] s4 0 1 at tail4
    cases tail4
    exact Or.inl (by rw [hs0,hs1,hsource2,hsource3,hsource4])
  · obtain ⟨a,hs1,ha⟩ := h14
    obtain ⟨s2,hsource2,tail2⟩ := ng_step 10 1 1 [11,1] a
      (by decide) (by decide) (by decide) (by decide) ha
    change a = 14::s2 at hsource2
    change NoOverflow [11,1] s2 1 1 at tail2
    obtain ⟨s3,hsource3,tail3⟩ := ng_step 11 1 1 [1] s2
      (by decide) (by decide) (by decide) (by decide) tail2
    change s2 = 15::s3 at hsource3
    change NoOverflow [1] s3 1 0 at tail3
    obtain ⟨s4,hsource4,tail4⟩ := ng_step 1 1 0 [] s3
      (by decide) (by decide) (by decide) (by decide) tail3
    change s3 = 0::s4 at hsource4
    change NoOverflow [] s4 0 0 at tail4
    cases tail4
    exact Or.inr (by rw [hs0,hs1,hsource2,hsource3,hsource4])

private theorem seven_fourteen_ten_one_ng
    (s : List Nat) (h : NoOverflow [7,14,10,1,1] s 0 0) :
    ∃ tail, s = 3::17::tail := by
  obtain ⟨s1,hs0,ht0⟩ := ng_step 7 0 0 [14,10,1,1] s
    (by decide) (by decide) (by decide) (by decide) h
  change s = 3::s1 at hs0
  change NoOverflow [14,10,1,1] s1 0 1 at ht0
  obtain ⟨s2,hs1,_ht1⟩ := ng_step 14 0 1 [10,1,1] s1
    (by decide) (by decide) (by decide) (by decide) ht0
  change s1 = 17::s2 at hs1
  exact ⟨s2,by rw [hs0,hs1]⟩

private theorem three_nine_fifteen_five_zero_ng
    (s : List Nat) (h : NoOverflow [3,9,15,5,0] s 0 0) :
    ∃ tail, s = 1::14::tail := by
  obtain ⟨s1,hs0,ht0⟩ := ng_step 3 0 0 [9,15,5,0] s
    (by decide) (by decide) (by decide) (by decide) h
  change s = 1::s1 at hs0
  change NoOverflow [9,15,5,0] s1 0 1 at ht0
  rcases ng_nine_zero_one [15,5,0] s1 ht0 with h9 | h14
  · obtain ⟨a,_hs1,ha⟩ := h9
    obtain ⟨s2,_hs2,ht2⟩ := ng_step 15 0 1 [5,0] a
      (by decide) (by decide) (by decide) (by decide) ha
    change NoOverflow [5,0] s2 1 1 at ht2
    obtain ⟨s3,_hs3,ht3⟩ := ng_step 5 1 1 [0] s2
      (by decide) (by decide) (by decide) (by decide) ht2
    change NoOverflow [0] s3 1 0 at ht3
    exact False.elim (ng_zero_one_zero_impossible [] s3 ht3)
  · obtain ⟨a,hs1,_ha⟩ := h14
    exact ⟨a,by rw [hs0,hs1]⟩

private theorem seven_fourteen_ten_one_growing_dead
    (p s : List Nat) (h : OverflowTail (14::10::1::p) s 16 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,ht0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,hv1,ht1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht0
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,hv2,_ht2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht1
  have hsource1 := growing_source_balance 7 7 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 hv0 hy1
  rw [hsource1.2,hsource1.1] at hv1
  have hsource2 := growing_source_balance 7 3 a B b c
    (by decide) (by decide) ha hB hb hc
    (by simpa only [hsource1.1] using hy1) hv1 hy2
  rw [hsource1.2,hsource2.2,hsource2.1] at hv2
  have hbound := growing_output_bounds 3 b 1 C c hb hc
    (by simpa only [hsource2.1] using hy2) hv2
  omega

private theorem six_to_fifteen_nine_balance
    (p z r B : Nat) (hp : p < 2) (hz : z < 2) (hr : r < 2) (hB : B < 19)
    (hy : SevenColumn.carry (6+9*p) z = p)
    (hv : 15 = lowDigit B p + lowDigit (6+9*p) z)
    (hreverse : SevenColumn.carry B r = z) :
    B = 9+9*z ∧ SevenColumn.carry B p = z := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

private theorem three_nine_fifteen_five_growing_dead
    (p s : List Nat) (h : OverflowTail (9::15::5::p) s 12 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,ht0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,hv1,ht1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht0
  obtain ⟨C,c,_s3,_hs2,_hC,hc,hy2,hv2,_ht2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht1
  have hsource1 := growing_source_balance 3 6 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 hv0 hy1
  rw [hsource1.2,hsource1.1] at hv1
  have hsource2 := six_to_fifteen_nine_balance a b c B ha hb hc hB
    (by simpa only [hsource1.1] using hy1) hv1 hy2
  rw [hsource1.2,hsource2.2,hsource2.1] at hv2
  have hbound := growing_output_bounds 9 b 5 C c hb hc
    (by simpa only [hsource2.1] using hy2) hv2
  omega

private theorem seven_nine_ten_eleven_one_growing_dead
    (s : List Nat) (h : OverflowTail [9,10,11,1] s 16 1 1) : False := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,hy0,hv0,ht0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨B,b,_s2,_hs1,hB,hb,hy1,hv1,ht1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht0
  obtain ⟨C,c,_s3,_hs2,hC,hc,hy2,hv2,ht2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht1
  obtain ⟨D,d,_s4,_hs3,_hD,hd,hy3,hv3,_ht3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons ht2
  have hsource1 := growing_source_balance 7 2 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hy0 hv0 hy1
  rw [hsource1.2,hsource1.1] at hv1
  have hsource2 := growing_source_balance 2 8 a B b c
    (by decide) (by decide) ha hB hb hc
    (by simpa only [hsource1.1] using hy1) hv1 hy2
  rw [hsource1.2,hsource2.2,hsource2.1] at hv2
  have hsource3 := growing_source_balance 8 3 b C c d
    (by decide) (by decide) hb hC hc hd
    (by simpa only [hsource2.1] using hy2) hv2 hy3
  rw [hsource1.2,hsource2.2,hsource3.2,hsource3.1] at hv3
  have hbound := growing_output_bounds 3 c 1 D d hc hd
    (by simpa only [hsource3.1] using hy3) hv3
  omega

private theorem actual_three_large_width_five
    (t L : Nat) (digits : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (h0 : columnSum digits L 0 = 3)
    (h1 : 13 ≤ columnSum digits L 1) : False := by
  exact Actual196FourteenSourceNineReturnSlice.actual_three_large_impossible
    t L digits (width_five_time_two t L digits hL hd) (by omega) hd h0 h1

private theorem actual_three_nine_fifteen_five_zero_impossible
    (t L : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [3,9,15,5,0]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [9,15,5,0] (by decide) (by decide)
      (fun s h => three_nine_fifteen_five_growing_dead [0] s h)
      q K ha (by change 5 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 3 9 15 5 0 digits hL hd hp hmode
  obtain ⟨tail,hsource⟩ := three_nine_fifteen_five_zero_ng _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 14 at h1
  have ht := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e ht (by omega) he h0 (by omega)

private theorem actual_seven_fourteen_ten_one_one_impossible
    (t L : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [7,14,10,1,1]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 7 [14,10,1,1] (by decide) (by decide)
      (fun s h => seven_fourteen_ten_one_growing_dead [1] s h)
      q K ha (by change 5 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 7 14 10 1 1 digits hL hd hp hmode
  obtain ⟨tail,hsource⟩ := seven_fourteen_ten_one_ng _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 17 at h1
  exact actual_three_large_width_five (t-1) K e (by omega) he h0 (by omega)

private theorem actual_seven_nine_ten_eleven_one_impossible
    (t L : Nat) (digits : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [7,9,10,11,1]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 7 [9,10,11,1] (by decide) (by decide)
      (fun s h => seven_nine_ten_eleven_one_growing_dead s h)
      q K ha (by change 5 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 7 9 10 11 1 digits hL hd hp hmode
  rcases seven_nine_ten_eleven_one_ng _ hno with hsource | hsource
  · exact actual_three_nine_fifteen_five_zero_impossible
      (t-1) K e (by omega) he hsource
  · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
    change columnSum e K 0 = 3 at h0
    change columnSum e K 1 = 14 at h1
    exact actual_three_large_width_five (t-1) K e (by omega) he h0 (by omega)

theorem actual_fifteen_nine_one_three_three_impossible
    (t L : Nat) (digits : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [15,9,1,3,3]) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h4 := congrArg (fun s : List Nat => s.getD 4 0) hp
  change columnSum digits L 0 = 15 at h0
  change columnSum digits L 4 = 3 at h4
  have ha := canonical_admissible _ _ _ hd
  have hL6 : 6 ≤ L := by
    by_cases h6 : 6 ≤ L
    · exact h6
    · have hfive : L = 5 := by omega
      have hsym := ha.2.2.2.1 0 (by omega)
      have hindex : L-1-0 = 4 := by omega
      rw [hindex] at hsym
      omega
  have hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [15,9,1,3,3] →
      DecimalDigits.carry q K = 0 := by
    intro q K had _hK hip
    have hh := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0 = 15 at hh
    exact forward_head_gt_ten_nongrowing q K had (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 15 9 1 3 3 digits hL6 hd hp hmode
  rcases fifteen_nine_one_three_three_ng _ hno with hsource | hsource
  · exact actual_seven_nine_ten_eleven_one_impossible
      (t-1) K e (by omega) he hsource
  · exact actual_seven_fourteen_ten_one_one_impossible
      (t-1) K e (by omega) he hsource

#print axioms actual_fifteen_nine_one_three_three_impossible

end Actual196TwoFourteenOuterOneZero
