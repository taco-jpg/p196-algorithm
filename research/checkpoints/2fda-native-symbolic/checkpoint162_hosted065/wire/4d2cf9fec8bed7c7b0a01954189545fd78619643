import P196.Actual196TwoFourteenPZeroAOneElevenNine

/-!
The SAME actual [5,9,11,8] row retains both incoming modes. Its growing
source is restricted to [14,13,7,1], with the same nongrowing predecessor
[7,6,13,10] and a genuine growing predecessor [16,9,3,7+9*k].
The nongrowing alternatives are retained. No exclusion of the whole row,
the original b=0 branch, or the decimal196 conjecture is asserted.

Scalar constructor calculations reuse the public ZeroReturnStructure views,
NongrowingUniqueness, and GrowingRestriction balance interfaces. The actual
head-one and head-three obstructions are the already checked Slice01/02
interfaces; the latter has threshold 13, not 11. The new third-small
obstruction below supplies the separate [3,11,v] argument.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (actual_one_large_impossible actual_three_large_impossible actual_width_five_three)
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_eleven_growing_third_lower
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [11,v,w] s 12 1 1) : 7 ≤ v := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,_hB,hq,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 3 8 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  have hb := growing_output_bounds 8 p v B q hp hq hy1 hv1
  omega

private theorem three_eleven_nongrowing_head
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [3,11,v,w] s 0 0) :
    s.getD 0 0 = 1 ∧ s.getD 1 0 = 15 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 3 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 1 := by simpa using hAeq
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,_hport1,_hlow1⟩ := nongrowing_inverse_unique 11 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 15 := by simpa using hBeq
  constructor
  · rw [hs0,h0]
    rfl
  · rw [hs0,hs1,h1]
    rfl

theorem actual_three_eleven_small_impossible
    (t L v w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v ≤ 6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,11,v,w]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [3,11,v,w] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    apply short_forward_nongrowing 3 [11,v,w] (by decide) (by decide)
      (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK)
      (hp := hip)
    intro s h
    have hbound := three_eleven_growing_third_lower v w s h
    omega
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 11 v w d hL hd hp hmode
  obtain ⟨h0,h1⟩ := three_eleven_nongrowing_head v w _ hno
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 15 at h1
  have ht := actual_width_four_positive (t-1) K e (by omega) he
  exact actual_one_large_impossible (t-1) K e ht (by omega) he h0 (by omega)

private theorem seven_two_growing_impossible
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [2,v,w] s 16 1 1) : False := by
  obtain ⟨A,p,_s1,_hs0,_hA,hp,_hy0,hv0,_tail0⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv0
  omega

private theorem seven_two_nongrowing_small_source
    (v w : Nat) (hv : v ≤ 8) (s : List Nat)
    (h : NoOverflow [7,2,v,w] s 0 0) :
    s.getD 0 0 = 3 ∧ s.getD 1 0 = 11 ∧ s.getD 2 0 ≤ 3 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 7 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 3 := by simpa using hAeq
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hport1,hlow1⟩ := nongrowing_inverse_unique 2 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 11 := by simpa using hBeq
  have hq0 : q = 0 := by simpa using hport1
  rw [hlow1,hq0] at tail1
  obtain ⟨C,r,_s3,hs2,_hC,hr,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hdiv0 := Nat.mod_add_div (C+1) 10
  have hdiv1 := Nat.mod_add_div (C+r) 10
  change (C+r)/10 = 0 at hy2
  change v = (C+1)%10+(C+r)%10 at hv2
  have hCsmall : C ≤ 3 := by omega
  refine ⟨?_,?_,?_⟩
  · rw [hs0,h0]
    rfl
  · rw [hs0,hs1,h1]
    rfl
  · rw [hs0,hs1,hs2]
    exact hCsmall

theorem actual_seven_two_small_impossible
    (t L v w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,2,v,w]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [7,2,v,w] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 7 [2,v,w] (by decide) (by decide)
      (seven_two_growing_impossible v w) q K ha (by change 4 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 7 2 v w d hL hd hp hmode
  obtain ⟨h0,h1,h2⟩ := seven_two_nongrowing_small_source v w hv _ hno
  change columnSum e K 0 = 3 at h0
  change columnSum e K 1 = 11 at h1
  change columnSum e K 2 ≤ 3 at h2
  have hs : wordPrefix (columnSum e K) 4 =
      [3,11,columnSum e K 2,columnSum e K 3] := by rw [prefix_four,h0,h1]
  exact actual_three_eleven_small_impossible (t-1) K _ _ e (by omega)
    (by omega) he hs

private theorem seven_six_nongrowing_head
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [7,6,v,w] s 0 0) :
    s.getD 0 0 = 3 ∧ s.getD 1 0 = 13 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 7 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 3 := by simpa using hAeq
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,_hport1,_hlow1⟩ := nongrowing_inverse_unique 6 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 13 := by simpa using hBeq
  constructor
  · rw [hs0,h0]
    rfl
  · rw [hs0,hs1,h1]
    rfl

theorem actual_seven_six_growing_predecessor
    (t L v w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,6,v,w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      columnSum e K 0 = 16 ∧
      OverflowTail [6,v,w] (segment (columnSum e K) 1 3) 16 1 1 := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hone : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      have hno := nongrowing_prefix q K 4 [7,6,v,w] ha hK ho hip
      obtain ⟨h0,h1⟩ := seven_six_nongrowing_head v w _ hno
      change q 0 = 3 at h0
      change q 1 = 13 at h1
      exact False.elim (actual_three_large_impossible (t-1) K e
        (by omega) (by omega) he h0 (by change 13 ≤ q 1; omega))
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,hone] using hwidth
  obtain ⟨hzero,htail⟩ := growing_four_frame 7 6 v w (by decide) (by decide)
    q K ha hK hone hip
  exact ⟨e,K,he,hwidth,hcols,hone,hKL,hzero,htail⟩

private theorem seven_six_growing_middle
    (b w : Nat) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) (s : List Nat)
    (h : OverflowTail [6,b+10,w] s 16 1 1) :
    ∃ C r n, s = [9,b,C] ∧ C < 19 ∧ r < 2 ∧ n < 2 ∧
      w = lowDigit C 0 + lowDigit b r ∧
      SevenColumn.carry b r = 0 ∧ SevenColumn.carry C n = r := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hdivA := Nat.mod_add_div (A+1) 10
  change 6 = (A+1)%10+(16+p)%10 at hv0
  have hp0 : p = 0 := by omega
  have hA9 : A = 9 := by omega
  change (A+q)/10 = p at hy1
  have hq0 : q = 0 := by omega
  rw [hA9,hq0] at hv1 tail1
  change b+10 = (B+1)%10+9 at hv1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  change (B+r)/10 = 0 at hy2
  have hdivB := Nat.mod_add_div (B+1) 10
  have hdivR := Nat.mod_add_div (B+r) 10
  have hBb : B = b := by omega
  have hBlow : SevenColumn.carry B 1 = 0 := by
    rw [hBb]
    simp only [SevenColumn.carry]
    omega
  change w = lowDigit C (SevenColumn.carry B 1) + lowDigit B r at hv2
  rw [hBlow,hBb] at hv2
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  cases tail2
  refine ⟨C,r,n,?_,hC,hr,hn,hv2,?_,hy3⟩
  · rw [hs0,hs1,hs2,hA9,hBb]
  · change (b+r)/10 = 0
    simpa only [hBb] using hy2

theorem seven_six_growing_fourth_bounds
    (b w : Nat) (hb1 : 1 ≤ b) (hb8 : b ≤ 8) (s : List Nat)
    (h : OverflowTail [6,b+10,w] s 16 1 1) :
    b ≤ w ∧ w ≤ b+10 := by
  obtain ⟨C,r,_n,_hs,_hC,hr,_hn,hv,_hy,_hterminal⟩ :=
    seven_six_growing_middle b w hb1 hb8 s h
  change w = C%10+(b+r)%10 at hv
  have hmod : (b+r)%10 = b+r := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hv
  constructor <;> omega

theorem actual_seven_six_growing_fourth_bounds
    (t L b w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb1 : 1 ≤ b) (hb8 : b ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,6,b+10,w]) :
    b ≤ w ∧ w ≤ b+10 := by
  obtain ⟨_e,_K,_he,_hw,_hcols,_ho,_hKL,_hzero,htail⟩ :=
    actual_seven_six_growing_predecessor t L (b+10) w d hL hd hp
  exact seven_six_growing_fourth_bounds b w hb1 hb8 _ htail

theorem fourteen_four_seven_nongrowing_source
    (p q r : Nat) (hp : p < 2) (hq : q < 2) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [14,4+9*p,7+9*q,1+9*r] s 0 0) :
    s = [7,2+4*p,3+5*q+10*p,10*(1-q)+(1+9*r-p)/2] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 14 A 0 0 a
    (by decide) (by decide) (by decide) hA (by decide) ha hy0 hv0
  have h0 : A = 7 := by simpa using hAeq
  have ha0 : a = 0 := by simpa using hport0
  rw [hlow0,ha0] at tail0
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hport1,hlow1⟩ := nongrowing_inverse_unique (4+9*p) B 0 0 b
    (by omega) (by omega) (by omega) hB (by decide) hb hy1 hv1
  have h1 : B = 2+4*p := by omega
  have hbp : b = p := by omega
  rw [hlow1,hbp] at tail1
  obtain ⟨C,c,_s3,hs2,hC,hc,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hport2,hlow2⟩ := nongrowing_inverse_unique (7+9*q) C 0 p c
    (by omega) (by omega) (by omega) hC (by decide) hc hy2 hv2
  have h2 : C = 3+5*q+10*p := by omega
  have hcq : c = 1-q := by omega
  rw [hlow2,hcq] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hport3,_hlow3⟩ := nongrowing_inverse_unique (1+9*r) D p (1-q) n
    (by omega) (by omega) (by omega) hD hp hn hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,hDeq]

theorem actual_fourteen_four_seven_parameters
    (t L p q r : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hp : p < 2) (hq : q < 2) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 4 = [14,4+9*p,7+9*q,1+9*r]) :
    p = 1 ∧ q = 0 ∧ r = 0 := by
  have hmode : ∀ s K, Admissible K s → 4 ≤ K →
      wordPrefix (nextColumns s K) 4 = [14,4+9*p,7+9*q,1+9*r] →
      DecimalDigits.carry s K = 0 := by
    intro s K ha _hK hip
    have hhead := congrArg (fun v : List Nat => v.getD 0 0) hip
    change nextColumns s K 0 = 14 at hhead
    exact forward_head_gt_ten_nongrowing s K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 14 (4+9*p) (7+9*q) (1+9*r)
      d hL hd hprefix hmode
  have hs := fourteen_four_seven_nongrowing_source p q r hp hq hr _ hno
  have hp1 : p = 1 := by
    by_cases hp0 : p = 0
    · have hs0 : wordPrefix (columnSum e K) 4 =
          [7,2,3+5*q,10*(1-q)+(1+9*r)/2] := by simpa [hp0] using hs
      exact False.elim (actual_seven_two_small_impossible (t-1) K _ _ e
        (by omega) (by omega) he hs0)
    · omega
  have hsub : 1+9*r-1 = 9*r := by omega
  have hq0 : q = 0 := by
    by_cases hq1 : q = 1
    · have hs1 : wordPrefix (columnSum e K) 4 = [7,6,18,(9*r)/2] := by
        simpa [hp1,hq1,hsub] using hs
      have hb := actual_seven_six_growing_fourth_bounds (t-1) K 8 ((9*r)/2)
        e (by omega) (by decide) (by decide) he hs1
      omega
    · omega
  have hr0 : r = 0 := by
    have hs0 : wordPrefix (columnSum e K) 4 = [7,6,13,10+(9*r)/2] := by
      simpa [hp1,hq0,hsub] using hs
    have hb := actual_seven_six_growing_fourth_bounds (t-1) K 3 (10+(9*r)/2)
      e (by omega) (by decide) (by decide) he hs0
    omega
  exact ⟨hp1,hq0,hr0⟩

theorem five_nine_eleven_eight_growing_source
    (s : List Nat) (h : OverflowTail [9,11,8] s 14 1 1) :
    ∃ p q r n, p < 2 ∧ q < 2 ∧ r < 2 ∧ n < 2 ∧
      s = [4+9*p,7+9*q,1+9*r] ∧
      SevenColumn.carry (1+9*r) n = r := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 4 1 A p q
    (by decide) (by decide) (by decide) hA hp hq hy0 hv0 hy1
  rw [hAlow,hAeq] at hv1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 4 7 p B q r
    (by decide) (by decide) hp hB hq hr hy1 hv1 hy2
  rw [hAlow,hBlow,hBeq] at hv2
  rw [hBeq] at hy2
  obtain ⟨hCeq,_hClow⟩ := growing_source_balance 7 1 q C r n
    (by decide) (by decide) hq hC hr hn hy2 hv2 hy3
  cases tail2
  refine ⟨p,q,r,n,hp,hq,hr,hn,?_,?_⟩
  · rw [hs0,hs1,hs2,hAeq,hBeq,hCeq]
  · simpa only [hCeq] using hy3

theorem actual_five_nine_eleven_eight_growing_source
    (t K : Nat) (e : Nat → Nat) (hK : 5 ≤ K)
    (he : Canonical (orbit 196 t) e K)
    (ho : DecimalDigits.carry (columnSum e K) K = 1)
    (hp : wordPrefix (nextColumns (columnSum e K) K) 4 = [5,9,11,8]) :
    wordPrefix (columnSum e K) 4 = [14,13,7,1] ∧
      OverflowTail [9,11,8] (segment (columnSum e K) 1 3) 14 1 1 := by
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  obtain ⟨h0,htail⟩ := growing_four_frame 5 9 11 8 (by decide) (by decide)
    q K ha (by omega) ho hp
  obtain ⟨p,b,c,_n,hpbit,hb,hc,_hn,hs,_hterminal⟩ :=
    five_nine_eleven_eight_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
  change q 1 = 4+9*p at h1
  change q 2 = 7+9*b at h2
  change q 3 = 1+9*c at h3
  have hsource : wordPrefix q 4 = [14,4+9*p,7+9*b,1+9*c] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨hp1,hb0,hc0⟩ := actual_fourteen_four_seven_parameters
    t K p b c e hK hpbit hb hc he hsource
  exact ⟨by simpa [hp1,hb0,hc0] using hsource,htail⟩

theorem five_nine_eleven_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,9,11,8] s 0 0) :
    s = [2,9,15,13] ∨ s = [2,14,15,3] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hport0,hlow0⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 2 := by simpa using hAeq
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_lower_zero_upper_one_cases B q hB hq hy1 hv1 with
    ⟨h1,hq1,hlow1⟩ | ⟨h1,hq1,hlow1⟩
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hport2,hlow2⟩ := nongrowing_inverse_unique 11 C 0 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C = 15 := by simpa using hCeq
    have hr1 : r = 1 := by simpa using hport2
    rw [hlow2,hr1] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,_hport3,_hlow3⟩ := nongrowing_inverse_unique 8 D 1 1 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 hv3
    have h3 : D = 13 := by simpa using hDeq
    cases tail3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨hCeq,hport2,hlow2⟩ := nongrowing_inverse_unique 11 C 1 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C = 15 := by simpa using hCeq
    have hr0 : r = 0 := by simpa using hport2
    rw [hlow2,hr0] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hDeq,_hport3,_hlow3⟩ := nongrowing_inverse_unique 8 D 1 0 n
      (by decide) (by decide) (by decide) hD (by decide) hn hy3 hv3
    have h3 : D = 3 := by simpa using hDeq
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem seven_six_thirteen_ten_growing_source
    (s : List Nat) (h : OverflowTail [6,13,10] s 16 1 1) :
    ∃ k n, k < 2 ∧ n < 2 ∧ s = [9,3,7+9*k] ∧
      SevenColumn.carry (7+9*k) n = k := by
  obtain ⟨C,k,n,hs,hC,hk,hn,hv,hy,hterminal⟩ :=
    seven_six_growing_middle 3 10 (by decide) (by decide) s h
  obtain ⟨hCeq,_hClow⟩ := growing_source_balance 3 7 0 C k n
    (by decide) (by decide) (by decide) hC hk hn hy hv hterminal
  exact ⟨k,n,hk,hn,by simpa only [hCeq] using hs,
    by simpa only [hCeq] using hterminal⟩

def FourteenThirteenSevenEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ f H, SameNongrowingFourStep t L d f H [14,13,7,1] [7,6,13,10] ∧
    ∃ g J k, Canonical (orbit 196 ((t-1)-1)) g J ∧ J+1 = H ∧ k < 2 ∧
      nextWidth (columnSum g J) J = H ∧
      (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J = 1 ∧
      wordPrefix (columnSum g J) 4 = [16,9,3,7+9*k] ∧
      OverflowTail [6,13,10] (segment (columnSum g J) 1 3) 16 1 1

theorem actual_fourteen_thirteen_seven_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,13,7,1]) :
    FourteenThirteenSevenEarlierHistory t L d := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [14,13,7,1] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hip
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0 = 14 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨f,H,hf,hHL,hw0,hcols0,ho0,hno⟩ :=
    actual_nongrowing_four_relation t L 14 13 7 1 d hL hd hp hmode
  have hs : wordPrefix (columnSum f H) 4 = [7,6,13,10] := by
    simpa using fourteen_four_seven_nongrowing_source 1 0 0
      (by decide) (by decide) (by decide) _ hno
  obtain ⟨g,J,hg,hw1,hcols1,ho1,hJH,hzero,htail⟩ :=
    actual_seven_six_growing_predecessor (t-1) H 13 10 f (by omega) hf hs
  obtain ⟨k,_n,hk,_hn,hts,_hterminal⟩ := seven_six_thirteen_ten_growing_source _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hts
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hts
  have h3 := congrArg (fun s : List Nat => s.getD 2 0) hts
  change columnSum g J 1 = 9 at h1
  change columnSum g J 2 = 3 at h2
  change columnSum g J 3 = 7+9*k at h3
  have hprefix : wordPrefix (columnSum g J) 4 = [16,9,3,7+9*k] := by
    rw [prefix_four,hzero,h1,h2,h3]
  exact ⟨f,H,⟨hf,hHL,hw0,hcols0,ho0,hp,hs,hno⟩,
    g,J,k,hg,hJH,hk,hw1,hcols1,ho1,hprefix,htail⟩

def FiveNineElevenEightIncomingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((K = L ∧ DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [5,9,11,8] (wordPrefix (columnSum e K) 4) 0 0 ∧
      (wordPrefix (columnSum e K) 4 = [2,9,15,13] ∨
       wordPrefix (columnSum e K) 4 = [2,14,15,3])) ∨
     (K+1 = L ∧ DecimalDigits.carry (columnSum e K) K = 1 ∧
      wordPrefix (columnSum e K) 4 = [14,13,7,1] ∧
      OverflowTail [9,11,8] (segment (columnSum e K) 1 3) 14 1 1 ∧
      FourteenThirteenSevenEarlierHistory (t-1) K e))

theorem actual_five_nine_eleven_eight_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,9,11,8]) :
    FiveNineElevenEightIncomingHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 5 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hw,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [5,9,11,8] ha (by omega) ho hip
    exact Or.inl ⟨hKL,ho,hno,five_nine_eleven_eight_nongrowing_source _ hno⟩
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hKL : K+1 = L := by simpa [nextWidth,ho1] using hw
    obtain ⟨hs,htail⟩ := actual_five_nine_eleven_eight_growing_source
      (t-1) K e hK he ho1 hip
    exact Or.inr ⟨hKL,ho1,hs,htail,
      actual_fourteen_thirteen_seven_earlier_history (t-1) K e hK he hs⟩

def ElevenNineTwoVOneIncomingRefinement
    (t L : Nat) (d : Nat → Nat) (e v n : Nat) : Prop :=
  ElevenNineTwoPorts (columnSum d L) L e v n ∧
    ∃ f K s, SameNongrowingFourStep t L d f K [11,9,2,8+e+9*v] s ∧
      ElevenNineTwoRefinedCases e v s ∧
      (v = 1 → FiveNineElevenEightIncomingHistory (t-1) K f)

theorem eleven_nine_two_refine_vone_incoming
    (t L e v n : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (history : ElevenNineTwoEarlierHistory t L d e v n) :
    ElevenNineTwoVOneIncomingRefinement t L d e v n := by
  obtain ⟨hports,f,K,s,hstep,hcases⟩ := history
  refine ⟨hports,f,K,s,hstep,hcases,?_⟩
  intro hvone
  have hs8 : s = [5,9,11,8] := by
    rcases hcases with ⟨w,hs,hfourth⟩ | ⟨hvzero,_hs⟩
    · have hw8 : w = 8 := by
        rcases hfourth with ⟨hvzero,_hcases⟩ | ⟨_hvone,hw8⟩
        · omega
        · exact hw8
      simpa [hw8] using hs
    · omega
  have hK : K = L := hstep.2.1
  have hs := hstep.2.2.2.2.2.2.1
  rw [hs8] at hs
  exact actual_five_nine_eleven_eight_incoming_history (t-1) K f
    (by omega) hstep.1 hs

theorem eleven_nine_two_incoming_preserve_history
    (t L e v n : Nat) (d : Nat → Nat)
    (history : ElevenNineTwoVOneIncomingRefinement t L d e v n) :
    ElevenNineTwoEarlierHistory t L d e v n := by
  obtain ⟨hports,f,K,s,hstep,hcases,_hincoming⟩ := history
  exact ⟨hports,f,K,s,hstep,hcases⟩

#print axioms actual_three_eleven_small_impossible
#print axioms actual_seven_two_small_impossible
#print axioms actual_seven_six_growing_predecessor
#print axioms seven_six_growing_fourth_bounds
#print axioms actual_seven_six_growing_fourth_bounds
#print axioms fourteen_four_seven_nongrowing_source
#print axioms actual_fourteen_four_seven_parameters
#print axioms five_nine_eleven_eight_growing_source
#print axioms actual_five_nine_eleven_eight_growing_source
#print axioms five_nine_eleven_eight_nongrowing_source
#print axioms seven_six_thirteen_ten_growing_source
#print axioms actual_fourteen_thirteen_seven_earlier_history
#print axioms actual_five_nine_eleven_eight_incoming_history
#print axioms eleven_nine_two_refine_vone_incoming
#print axioms eleven_nine_two_incoming_preserve_history

end Actual196TwoFourteenPZeroAOne
