import P196.Actual196TwoFourteenOuterOneZeroThirteenZeroNineHistory
import P196.Actual196FourteenSourceEighteenZeroRestriction
import P196.Actual196FourteenSourceNineReturnSlice05

/-!
Further SAME-history restrictions on the actual [13,0,9,C] residual.
The accepted [1,10,v<8] obstruction is reused.  The short actual predecessor
utility and small-second scalar utility are attributed exact private copies
from the accepted EighteenZeroRestriction source.  No global claim is made.
Both incoming modes and every original witness remain explicit.
This source is unexecuted; Root owns native checking.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_three_of_four
    (q : Nat → Nat) (u v w x : Nat)
    (hp : wordPrefix q 4 = [u,v,w,x]) :
    wordPrefix q 3 = [u,v,w] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 0 = u at h0
  change q 1 = v at h1
  change q 2 = w at h2
  rw [prefix_three,h0,h1,h2]

private theorem zero_lower_one_upper_zero_impossible
    (a z : Nat)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 1 + lowDigit a z) : False := by
  have haz : a+z < 10 := by
    simp only [SevenColumn.carry] at hy
    omega
  simp only [SevenColumn.lowDigit] at hv
  rw [Nat.mod_eq_of_lt haz] at hv
  have ha0 : a = 0 := by omega
  have hz0 : z = 0 := by omega
  rw [ha0,hz0] at hv
  contradiction

private theorem zero_lower_zero_upper_one_source
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hv
  have ha10 : a = 10 := by omega
  have hz0 : z = 0 := by omega
  refine ⟨ha10,hz0,?_⟩
  rw [ha10]
  rfl

private theorem fifteen_four_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [15,4,0] s 0 0) : False := by
  obtain ⟨A,x,_s1,_hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_hA,hxEq,hAlow⟩ := nongrowing_inverse_unique 15 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hx1 : x = 1 := by simpa using hxEq
  rw [hAlow,hx1] at tail0
  obtain ⟨B,y,_s2,_hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_hB,hyEq,hBlow⟩ := nongrowing_inverse_unique 4 B 0 1 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have hy0 : y = 0 := by simpa using hyEq
  rw [hBlow,hy0] at tail1
  obtain ⟨C,z,_s3,_hs2,_hC,_hz,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  exact zero_lower_one_upper_zero_impossible C z hy2 hv2

theorem actual_fifteen_four_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [15,4,0]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hh := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 15 at hh
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [15,4,0] ha (by omega) ho hip
  exact fifteen_four_zero_nongrowing_impossible _ hno

private theorem small_second_growing_impossible
    (A v w : Nat) (s : List Nat) (hA : 10 ≤ A) (hA18 : A ≤ 18)
    (hv : v+10 < A) (h : OverflowTail [v,w] s A 1 1) : False := by
  obtain ⟨B,z,_tail,_hs,_hB,hz,_hy,heq,_hrest⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at heq
  omega

private theorem actual_nongrowing_three
    (t L u v w A B C : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0)
    (hsource : ∀ s, NoOverflow [u,v,w] s 0 0 → s = [A,B,C]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [A,B,C] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource _ hno⟩

private theorem three_zero_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,0,10] s 0 0) : s = [1,10,4] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have h0 : A = 1 := by simpa using heq0
  have hx1 : x = 1 := by simpa using hport0
  rw [hlow0,hx1] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hy0,hlow1⟩ := zero_lower_zero_upper_one_source B y hB hy hy1 hv1
  rw [hlow1,hy0] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 10 C 1 0 z
    (by decide) (by decide) (by decide) hC (by decide) hz hy2 hv2
  have h2 : C = 4 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem six_one_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,1,0] s 0 0) : s = [3,0,10] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have h0 : A = 3 := by simpa using heq0
  have hx0 : x = 0 := by simpa using hport0
  rw [hlow0,hx0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have h1 : B = 0 := by simpa using heq1
  have hy1 : y = 1 := by simpa using hport1
  rw [hlow1,hy1] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨h2,_hz0,_hlow2⟩ := zero_lower_zero_upper_one_source C z hC hz hy2 hv2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem twelve_two_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,2,0] s 0 0) : s = [6,1,0] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have h0 : A = 6 := by simpa using heq0
  have hx0 : x = 0 := by simpa using hport0
  rw [hlow0,hx0] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 2 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have h1 : B = 1 := by simpa using heq1
  have hy0 : y = 0 := by simpa using hport1
  rw [hlow1,hy0] at tail1
  obtain ⟨C,z,_s3,hs2,_hC,_hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hsmall : C+z < 10 := by
    simp only [SevenColumn.carry] at hy2
    omega
  have h2 : C = 0 := by
    simp only [SevenColumn.lowDigit] at hv2
    rw [Nat.mod_eq_of_lt hsmall] at hv2
    omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem actual_three_zero_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,0,10]) : False := by
  have hdead : ∀ s, OverflowTail [0,10] s 12 1 1 → False := by
    intro s h
    exact small_second_growing_impossible 12 0 10 s
      (by decide) (by decide) (by decide) h
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [0,10] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 3 0 10 1 10 4 d hL hd hp hmode
      three_zero_ten_nongrowing_source
  exact Actual196FourteenSourceEighteenZeroRestriction.actual_one_ten_small_impossible
    (t-1) K 4 e (by omega) (by decide) he hs

private theorem actual_six_one_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,1,0]) : False := by
  have hdead : ∀ s, OverflowTail [1,0] s 15 1 1 → False := by
    intro s h
    exact small_second_growing_impossible 15 1 0 s
      (by decide) (by decide) (by decide) h
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [1,0] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 1 0 3 0 10 d hL hd hp hmode
      six_one_zero_nongrowing_source
  exact actual_three_zero_ten_impossible (t-1) K e (by omega) he hs

theorem actual_twelve_two_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,2,0]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [12,2,0] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hh := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0 = 12 at hh
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 2 0 6 1 0 d hL hd hp hmode
      twelve_two_zero_nongrowing_source
  exact actual_six_one_zero_impossible (t-1) K e (by omega) he hs

private theorem zero_previous_small_next_source
    (b A r z n : Nat) (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hA : A < 19) (hr : r < 2) (hz : z < 2) (hn : n < 2)
    (hrz : r ≤ z) (hy : SevenColumn.carry A n = z)
    (hv : b = lowDigit A r + lowDigit (9*r) z) :
    A = b+9*z := by
  have hrb : r = 0 ∨ r = 1 := by omega
  have hzb : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div A 10
  have hm1 := Nat.mod_add_div (A+1) 10
  rcases hrb with hr0 | hr1
  · rw [hr0] at hv
    rcases hzb with hz0 | hz1
    · rw [hz0] at hy hv
      simp only [SevenColumn.carry,SevenColumn.lowDigit,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.zero_mod] at hy hv
      have hlt : A < 10 := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · rw [hz1] at hy hv
      simp only [SevenColumn.carry,SevenColumn.lowDigit,
        Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hy hv
      have hlarge : 10 ≤ A := by
        by_cases hlt : A < 10
        · rw [Nat.mod_eq_of_lt hlt] at hv
          omega
        · omega
      have hd : A/10 = 1 := by omega
      rw [hd] at hm0
      omega
  · have hz1 : z = 1 := by omega
    rw [hz1] at hy
    rw [hr1,hz1] at hv
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.mul_one,Nat.reduceAdd,Nat.reduceMod] at hy hv
    have hlarge : 10 ≤ A := by
      by_cases hlt : A < 10
      · have hA9 : A = 9 := by omega
        rw [hA9] at hv
        omega
      · omega
    have hd : (A+1)/10 = 1 := by omega
    rw [hd] at hm1
    omega

/- The two actual growing calculations share the accepted interior/equal
   balance interfaces.  The four reverse bits below are the actual carries,
   not freshly chosen inverse witnesses. -/
private theorem small_equal_growing_source
    (v A b : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hA1 : 1 ≤ A) (hA8 : A ≤ 8) (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,v+A,A,b]) :
    ∃ p r z n, p < 2 ∧ r < 2 ∧ z < 2 ∧ n < 2 ∧
      r ≤ p ∧ r ≤ z ∧
      wordPrefix q 4 = [v+9,A+9*p,9*r,b+9*z] ∧
      NineSixteenContinuationPorts q K
        1 p r (SevenColumn.carry (b+9*z) r) p r z n := by
  obtain ⟨h0,_tail⟩ := growing_four_frame v (v+A) A b hv1 hv9 q K ha hK ho hp
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
    omega
  let p := DecimalDigits.carry q (K-1)
  let r := DecimalDigits.carry q (K-2)
  let z := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hp2 : p < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hr2 : r < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have hz2 : z < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hn2 : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = v+A at he1
  change nextColumns q K 2 = A at he2
  change nextColumns q K 3 = b at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  obtain ⟨h1,hc2⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      q K 1 v A 1 ha (by decide) (by omega) ho hA1 hA8 (by decide)
      (by simpa only [Nat.mul_one] using h0) hc1 hu1 he1
  change q 1 = A+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  obtain ⟨h2,hc3,hrp⟩ :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_equal_balance
      q K 2 A p ha (by decide) (by omega) ho hp2 h1 hc2 hu2 he2
  change q 2 = 9*r at h2
  change DecimalDigits.carry q 3 = r at hc3
  change r ≤ p at hrp
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi23,h2] at hdelay
  have hem := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at hem
  change b = lowDigit (q 3) r + lowDigit (9*r) z at hem
  have hprevious := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23,h2] at hprevious
  change r = SevenColumn.carry (9*r) z at hprevious
  have hrz : r ≤ z := by
    by_cases hr0 : r = 0
    · omega
    · have hr1 : r = 1 := by omega
      rw [hr1] at hprevious
      simp only [SevenColumn.carry,Nat.mul_one] at hprevious
      omega
  have hreverse := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hreverse
  change z = SevenColumn.carry (q 3) n at hreverse
  have hq3 := ha.2.2.1 3 (by omega)
  have h3 := zero_previous_small_next_source b (q 3) r z n
    hb1 hb9 (by omega) hr2 hz2 hn2 hrz hreverse.symm hem
  have hc4 : DecimalDigits.carry q 4 = SevenColumn.carry (b+9*z) r := by
    change (q 3+DecimalDigits.carry q 3)/10 = (b+9*z+r)/10
    rw [h3,hc3]
  have hs : wordPrefix q 4 = [v+9,A+9*p,9*r,b+9*z] := by
    rw [prefix_four,h0,h1,h2,h3]
  refine ⟨p,r,z,n,hp2,hr2,hz2,hn2,hrp,hrz,hs,?_⟩
  refine ⟨hc1,hc2,hc3,hc4,rfl,rfl,rfl,rfl,?_⟩
  exact hreverse.symm

private theorem three_five_nongrowing_first_two
    (u v : Nat) (s : List Nat) (h : NoOverflow [3,5,u,v] s 0 0) :
    s.getD 0 0 = 1 ∧ s.getD 1 0 = 12 := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have h0 : A = 1 := by simpa using heq0
  have hx1 : x = 1 := by simpa using hport0
  rw [hlow0,hx1] at tail0
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 5 B 0 1 y
    (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
  have h1 : B = 12 := by simpa using heq1
  constructor <;> rw [hs0,hs1,h0,h1] <;> rfl

def ThreeFiveTwoGrowingHistory
    (t L B : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5 ≤ L ∧ 2 ≤ B ∧ B ≤ 4 ∧
    wordPrefix (columnSum d L) 4 = [3,5,2,B] ∧
    ∃ e K r z n, Canonical (orbit 196 (t-1)) e K ∧
      4 ≤ K ∧ K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      OverflowTail [5,2,B] (segment (columnSum e K) 1 3) 12 1 1 ∧
      r < 2 ∧ z < 2 ∧ n < 2 ∧ r ≤ z ∧
      wordPrefix (columnSum e K) 4 = [12,11,9*r,B+9*z] ∧
      NineSixteenContinuationPorts (columnSum e K) K
        1 1 r (SevenColumn.carry (B+9*z) r) 1 r z n

theorem actual_three_five_two_growing_history
    (t L B : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hB2 : 2 ≤ B) (hB4 : B ≤ 4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,5,2,B]) :
    ThreeFiveTwoGrowingHistory t L B d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases ho0 : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho0] using hw
      have hno := nongrowing_prefix q K 4 [3,5,2,B] ha hK ho0 hip
      obtain ⟨hfirst,hsecond⟩ := three_five_nongrowing_first_two 2 B _ hno
      change q 0 = 1 at hfirst
      change q 1 = 12 at hsecond
      have htprev := actual_width_four_positive (t-1) K e (by omega) he
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (t-1) K e htprev (by omega) he hfirst
          (by change 11 ≤ q 1; omega))
    · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  obtain ⟨p,r,z,n,hp2,hr2,hz2,hn2,hrp,hrz,hs,hports⟩ :=
    small_equal_growing_source 3 2 B (by decide) (by decide)
      (by decide) (by decide) (by omega) (by omega) q K ha hK ho hip
  have hp1 : p = 1 := by
    by_cases hp0 : p = 0
    · have hr0 : r = 0 := by omega
      have hs3 := first_three_of_four q 12 (2+9*p) (9*r) (B+9*z) hs
      have hbad : wordPrefix q 3 = [12,2,0] := by
        simpa only [hp0,hr0,Nat.mul_zero,Nat.add_zero] using hs3
      exact False.elim
        (actual_twelve_two_zero_impossible (t-1) K e hK he hbad)
    · omega
  obtain ⟨_hhead,htail⟩ := growing_four_frame 3 5 2 B
    (by decide) (by decide) q K ha hK ho hip
  have hs1 : wordPrefix q 4 = [12,11,9*r,B+9*z] := by
    simpa only [hp1,Nat.mul_one,Nat.reduceAdd] using hs
  have hports1 : NineSixteenContinuationPorts q K
      1 1 r (SevenColumn.carry (B+9*z) r) 1 r z n := by
    simpa only [hp1] using hports
  exact ⟨hd,hL,hB2,hB4,hp,e,K,r,z,n,he,hK,hKL,hw,hcols,ho,htail,
    hr2,hz2,hn2,hrz,hs1,hports1⟩

private theorem six_ten_four_nongrowing_source
    (b : Nat) (hb4 : 4 ≤ b) (hb9 : b ≤ 9)
    (s : List Nat) (h : NoOverflow [6,10,4,b] s 0 0) :
    ∃ B z, 2 ≤ B ∧ B ≤ 4 ∧ z < 2 ∧ b = 2*B+z ∧
      s = [3,5,2,B] := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have h0 : A = 3 := by simpa using heq0
  have hx0 : x = 0 := by simpa using hport0
  rw [hlow0,hx0] at tail0
  obtain ⟨A1,y,_s2,hs1,hA1,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 A1 0 0 y
    (by decide) (by decide) (by decide) hA1 (by decide) hy hy1 hv1
  have h1 : A1 = 5 := by simpa using heq1
  have hy0 : y = 0 := by simpa using hport1
  rw [hlow1,hy0] at tail1
  obtain ⟨A2,u,_s3,hs2,hA2,hu,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 A2 0 0 u
    (by decide) (by decide) (by decide) hA2 (by decide) hu hy2 hv2
  have h2 : A2 = 2 := by simpa using heq2
  have hu0 : u = 0 := by simpa using hport2
  rw [hlow2,hu0] at tail2
  obtain ⟨B,z,_s4,hs3,_hB,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hBz : B+z < 10 := by
    simp only [SevenColumn.carry] at hy3
    omega
  have hB10 : B < 10 := by omega
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hv3
  rw [Nat.mod_eq_of_lt hB10,Nat.mod_eq_of_lt hBz] at hv3
  have heq : b = 2*B+z := by omega
  have hB2 : 2 ≤ B := by omega
  have hB4 : B ≤ 4 := by omega
  cases tail3
  refine ⟨B,z,hB2,hB4,hz,heq,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

private theorem six_ten_four_nongrowing_ports
    (b B z : Nat) (hB2 : 2 ≤ B) (hB4 : B ≤ 4) (hz : z < 2)
    (hb : b = 2*B+z)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [6,10,4,b])
    (hs : wordPrefix q 4 = [3,5,2,B]) :
    NineSixteenContinuationPorts q K 0 0 0 0 0 0 0 z := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 3 at h0
  change q 1 = 5 at h1
  change q 2 = 2 at h2
  change q 3 = B at h3
  have e0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have e1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have e2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have e3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 6 at e0
  change nextColumns q K 1 = 10 at e1
  change nextColumns q K 2 = 4 at e2
  change nextColumns q K 3 = b at e3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [h3,hc3]
    omega
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  simp only [Nat.sub_zero] at em0
  rw [e0,h0] at em0
  change 6 = 3+(3+DecimalDigits.carry q (K-1))%10 at em0
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi2,e1,h1,hc1] at em1
  change 10 = 5+(5+DecimalDigits.carry q (K-2))%10 at em1
  have hr2 : DecimalDigits.carry q (K-2) = 0 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi3,e2,h2,hc2] at em2
  change 4 = 2+(2+DecimalDigits.carry q (K-3))%10 at em2
  have hr3 : DecimalDigits.carry q (K-3) = 0 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  rw [hi4,e3,h3,hc3] at em3
  have hsmall : B+DecimalDigits.carry q (K-4) < 10 := by omega
  rw [Nat.mod_eq_of_lt (by omega : B+0 < 10),Nat.mod_eq_of_lt hsmall] at em3
  have hr4 : DecimalDigits.carry q (K-4) = z := by omega
  refine ⟨hc1,hc2,hc3,hc4,hr1,hr2,hr3,hr4,?_⟩
  rw [h3]
  simp only [SevenColumn.carry]
  omega

def SixTenFourIncomingHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7 ≤ L ∧ 4 ≤ b ∧ b ≤ 9 ∧
    wordPrefix (columnSum d L) 4 = [6,10,4,b] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
        OverflowTail [10,4,b] (segment (columnSum e K) 1 3) 15 1 1 ∧
        ∃ r z n, r < 2 ∧ z < 2 ∧ n < 2 ∧ r ≤ z ∧
          wordPrefix (columnSum e K) 4 = [15,13,9*r,b+9*z] ∧
          NineSixteenContinuationPorts (columnSum e K) K
            1 1 r (SevenColumn.carry (b+9*z) r) 1 r z n) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        NoOverflow [6,10,4,b] (wordPrefix (columnSum e K) 4) 0 0 ∧
        ∃ B z, 2 ≤ B ∧ B ≤ 4 ∧ z < 2 ∧ b = 2*B+z ∧
          wordPrefix (columnSum e K) 4 = [3,5,2,B] ∧
          NineSixteenContinuationPorts (columnSum e K) K 0 0 0 0 0 0 0 z ∧
          ThreeFiveTwoGrowingHistory (t-1) K B e))

theorem actual_six_ten_four_incoming_history
    (t L b : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hb4 : 4 ≤ b) (hb9 : b ≤ 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,10,4,b]) :
    SixTenFourIncomingHistory t L b d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  refine ⟨hd,hL,hb4,hb9,hp,e,K,he,hK,hw,hcols,?_⟩
  by_cases ho0 : DecimalDigits.carry q K = 0
  · right
    have hKL : K = L := by simpa [nextWidth,ho0] using hw
    have hno := nongrowing_prefix q K 4 [6,10,4,b] ha (by omega) ho0 hip
    obtain ⟨B,z,hB2,hB4,hz,hbeq,hs⟩ := six_ten_four_nongrowing_source b hb4 hb9 _ hno
    have hports := six_ten_four_nongrowing_ports b B z hB2 hB4 hz hbeq
      q K ha (by omega) ho0 hip hs
    have hnext := actual_three_five_two_growing_history (t-1) K B e
      (by omega) hB2 hB4 he hs
    exact ⟨ho0,hKL,hno,B,z,hB2,hB4,hz,hbeq,hs,hports,hnext⟩
  · left
    have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho : DecimalDigits.carry q K = 1 := by omega
    have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
    obtain ⟨p,r,z,n,hp2,hr2,hz2,hn2,hrp,hrz,hs,hports⟩ :=
      small_equal_growing_source 6 4 b (by decide) (by decide)
        (by decide) (by decide) (by omega) hb9 q K ha (by omega) ho hip
    have hp1 : p = 1 := by
      by_cases hp0 : p = 0
      · have hr0 : r = 0 := by omega
        have hs3 := first_three_of_four q 15 (4+9*p) (9*r) (b+9*z) hs
        have hbad : wordPrefix q 3 = [15,4,0] := by
          simpa only [hp0,hr0,Nat.mul_zero,Nat.add_zero] using hs3
        exact False.elim
          (actual_fifteen_four_zero_impossible (t-1) K e (by omega) he hbad)
      · omega
    obtain ⟨_hhead,htail⟩ := growing_four_frame 6 10 4 b
      (by decide) (by decide) q K ha (by omega) ho hip
    have hs1 : wordPrefix q 4 = [15,13,9*r,b+9*z] := by
      simpa only [hp1,Nat.mul_one,Nat.reduceAdd] using hs
    have hports1 : NineSixteenContinuationPorts q K
        1 1 r (SevenColumn.carry (b+9*z) r) 1 r z n := by
      simpa only [hp1] using hports
    exact ⟨ho,hKL,htail,r,z,n,hr2,hz2,hn2,hrz,hs1,hports1⟩

/- Literal extension of the original selected [13,0,9,C] predecessor record.
   Its a=1 branch, including the source-nine wrap, is retained without any
   new exclusion.  The extra field is only the SAME a=0 actual witness. -/
def ThirteenZeroNineFourRestrictedHistory
    (t L C : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7 ≤ L ∧ 9 ≤ C ∧ C < 19 ∧
    wordPrefix (columnSum d L) 4 = [13,0,9,C] ∧
    ∃ e K a b z, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [13,0,9,C] (wordPrefix (columnSum e K) 4) 0 0 ∧
      a < 2 ∧ 4 ≤ b ∧ b ≤ 9 ∧ z < 2 ∧
      wordPrefix (columnSum e K) 4 = [6,10,4+5*a,b] ∧
      NineSixteenContinuationPorts (columnSum e K) K
        0 1 a (SevenColumn.carry b a) 1 0 0 z ∧
      SevenColumn.carry b z = 0 ∧
      C = lowDigit b a + lowDigit b z ∧
      ((a = 0 ∧ C = 2*b+z) ∨
       (a = 1 ∧ b = 9 ∧ z = 0 ∧ C = 9) ∨
       (a = 1 ∧ b ≤ 8 ∧ C = 2*b+1+z)) ∧
      (a = 0 → SixTenFourIncomingHistory (t-1) K b e)

theorem refine_thirteen_zero_nine_four_history
    (t L C : Nat) (d : Nat → Nat)
    (history : ThirteenZeroNineNongrowingHistory t L C d) :
    ThirteenZeroNineFourRestrictedHistory t L C d := by
  obtain ⟨hd,hL,hC9,hC,hp,e,K,a,b,z,he,hKL,hw,hcols,ho,hno,
    ha,hb4,hb9,hz,hs,hports,hy,hvalue,hcases⟩ := history
  have hnext : a = 0 → SixTenFourIncomingHistory (t-1) K b e := by
    intro ha0
    have hs0 : wordPrefix (columnSum e K) 4 = [6,10,4,b] := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hs
    exact actual_six_ten_four_incoming_history (t-1) K b e
      (by omega) hb4 hb9 he hs0
  exact ⟨hd,hL,hC9,hC,hp,e,K,a,b,z,he,hKL,hw,hcols,ho,hno,
    ha,hb4,hb9,hz,hs,hports,hy,hvalue,hcases,hnext⟩

theorem thirteen_zero_nine_four_preserves
    (t L C : Nat) (d : Nat → Nat)
    (history : ThirteenZeroNineFourRestrictedHistory t L C d) :
    ThirteenZeroNineNongrowingHistory t L C d := by
  obtain ⟨hd,hL,hC9,hC,hp,e,K,a,b,z,he,hKL,hw,hcols,ho,hno,
    ha,hb4,hb9,hz,hs,hports,hy,hvalue,hcases,_hnext⟩ := history
  exact ⟨hd,hL,hC9,hC,hp,e,K,a,b,z,he,hKL,hw,hcols,ho,hno,
    ha,hb4,hb9,hz,hs,hports,hy,hvalue,hcases⟩

#print axioms actual_fifteen_four_zero_impossible
#print axioms actual_twelve_two_zero_impossible
#print axioms actual_three_five_two_growing_history
#print axioms actual_six_ten_four_incoming_history
#print axioms refine_thirteen_zero_nine_four_history
#print axioms thirteen_zero_nine_four_preserves

end Actual196TwoFourteenOuterOneZero
