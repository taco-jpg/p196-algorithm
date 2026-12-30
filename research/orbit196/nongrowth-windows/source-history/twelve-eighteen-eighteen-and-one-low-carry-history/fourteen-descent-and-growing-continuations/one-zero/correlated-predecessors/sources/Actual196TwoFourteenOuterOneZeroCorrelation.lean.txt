import P196.Actual196TwoFourteenOuterBoundaryDescent

/-!
A compact native extraction of the existing R27 local correlation proofs.
The historical source is 7793f9cb06f1294e2d4e551aafab90d147fc355f.
The five private adapters below are exact attributed copies from the current
native Boundary source de5b0621ffb4734ff45dbc6c8bba3d6a4d5744f0.
The new outer-frame adapters retain the SAME seven canonical witnesses, all
pointwise maps, and every original lower and reverse carry. No parent object
is rebuilt, and no original alternative is removed by a prefix-only match.
This module is a new compilation candidate, not a new proof claim for the
already recorded R27 arithmetic.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing prefix_two image_two forward_head_gt_ten_nongrowing)
open Actual196TwoFourteenOuterAncestry
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three image_three
   first_three_of_four prefix_four image_four growing_four_frame
   nongrowing_prefix growing_actual_interior_balance actual_width_five_three
   FiveTwelveGrowingPorts growing_equal_balance)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_eighteen_source
    (a x y z : Nat) (_ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hy : SevenColumn.carry a z = y)
    (hv : 18 = lowDigit a x + lowDigit a z) :
    a = 10*y+(18-x)/2 ∧ z = (18-x)%2 ∧ SevenColumn.carry a x = y := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem one_twelve_growing_impossible
    (s : List Nat) (h : OverflowTail [12] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 1 1 12 a z (by decide) hz hy hv
  omega

private theorem three_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,4] s 0 0) :
    s = [1,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz : z0 = 1 := by simpa using hport0
  rw [hlow0,hz] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

private theorem actual_one_twelve_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,12]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [12] (by decide) (by decide)
    one_twelve_growing_impossible q K ha (by change 2 ≤ K; omega) hip
  omega

private theorem actual_three_four_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [3,4]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  change DecimalDigits.carry q K = 1
  by_cases ho : DecimalDigits.carry q K = 0
  · have hK : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 2 [3,4] ha (by omega) ho hip
    have hs := three_four_nongrowing_source _ hno
    exact False.elim (actual_one_twelve_impossible (t-1) K e
      (by omega) (by omega) he hs)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    omega

theorem three_four_eleven_high_growing_impossible
    (v : Nat) (s : List Nat) (hv : 10 ≤ v)
    (h : OverflowTail [4,11,v] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,he,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,he2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,n,_s3,_hs3,_hc,hn,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨h1,hlow⟩ := growing_source_balance 3 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy he hy2
  rw [hlow,h1] at he2
  rw [hlow] at he3
  have hz0 : z = 0 := by
    by_cases hz0 : z = 0
    · exact hz0
    · have hz1 : z = 1 := by omega
      have hm := Nat.mod_lt (b+1) (by decide : 0 < 10)
      have hh := he2
      rw [hz1] at hh
      simp only [SevenColumn.lowDigit] at hh
      omega
  have hw1 : w = 1 := by
    have hm := Nat.mod_lt b (by decide : 0 < 10)
    have hh := he2
    rw [hz0] at hh
    simp only [SevenColumn.lowDigit] at hh
    omega
  have hb9 : b = 9 := by
    have hh := he2
    rw [hz0,hw1] at hh
    simp only [SevenColumn.lowDigit] at hh
    omega
  have hn1 : n = 1 := by
    rw [hb9,hw1] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  have hm := Nat.mod_lt c (by decide : 0 < 10)
  rw [hb9,hz0,hn1] at he3
  simp only [SevenColumn.lowDigit,SevenColumn.carry] at he3
  omega

theorem actual_three_four_eleven_high_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : 10 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,4,11,v]) : False := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = 4 at h1
  have hpair : wordPrefix (columnSum d L) 2 = [3,4] := by rw [prefix_two,h0,h1]
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_four_growing_predecessor t L d (by omega) (by omega) hd hpair
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hK : ([4,11,v] : List Nat).length+1 ≤ K := by change 4 ≤ K; omega
  have hz := short_forward_nongrowing 3 [4,11,v] (by decide) (by decide)
    (fun s h => three_four_eleven_high_growing_impossible v s hv h) q K ha hK hip
  omega

/-- A positive fourth output excludes the zero emission of source nine at both incoming ports one. -/
theorem six_nine_three_positive_nongrowing_source
    (u : Nat) (hu : 0 < u) (s : List Nat)
    (h : NoOverflow [6,9,3,u] s 0 0) :
    ∃ v, 10 ≤ v ∧ s = [3,4,11,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hbig : 10 ≤ a3 := by
    by_cases hbig : 10 ≤ a3
    · exact hbig
    · have ha9 : a3 = 9 ∧ z3 = 1 := by
        simp only [SevenColumn.carry] at hy3
        omega
      rcases ha9 with ⟨ha9,hz1⟩
      rw [ha9,hz1] at hv3
      simp only [SevenColumn.lowDigit] at hv3
      omega
  cases tail3
  refine ⟨a3,hbig,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem actual_six_nine_three_positive_growing_predecessor
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hu : 0 < u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,3,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hwidth
      have hno := nongrowing_prefix q K 4 [6,9,3,u] ha (by omega) hz hip
      obtain ⟨v,hv,hsource⟩ := six_nine_three_positive_nongrowing_source u hu _ hno
      exact False.elim (actual_three_four_eleven_high_impossible (t-1) K v e
        (by omega) hv he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho⟩

theorem six_nine_three_high_growing_impossible
    (v : Nat) (s : List Nat) (hv : 11 ≤ v)
    (h : OverflowTail [9,3,v] s 15 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,he,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,he2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,n,_s3,_hs3,_hc,hn,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨h1,hlow1⟩ := growing_source_balance 6 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy he hy2
  have hy' : SevenColumn.carry (3+9*z) w = z := by simpa only [h1] using hy2
  rw [hlow1,h1] at he2
  obtain ⟨h2,hlow2,_hbound⟩ := growing_equal_balance 3 z b w n hz hb hw hn hy' he2 hy3
  have hy'' : SevenColumn.carry (0+9*w) n = w := by
    simpa only [h2,Nat.zero_add] using hy3
  rw [hlow1,hlow2,h2] at he3
  have he' : v = lowDigit c w + lowDigit (0+9*w) n := by
    simpa only [Nat.zero_add] using he3
  have hbound := growing_output_bounds 0 w v c n hw hn hy'' he'
  omega

theorem actual_six_nine_three_high_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,3,v]) : False := by
  obtain ⟨e,K,he,hKL,_hwidth,hcols,ho⟩ :=
    actual_six_nine_three_positive_growing_predecessor t L v d hL (by omega) hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hK : ([9,3,v] : List Nat).length+1 ≤ K := by change 4 ≤ K; omega
  have hz := short_forward_nongrowing 6 [9,3,v] (by decide) (by decide)
    (fun s h => six_nine_three_high_growing_impossible v s hv h) q K ha hK hip
  omega

theorem six_nine_eight_small_growing_impossible
    (v : Nat) (s : List Nat) (hv : v ≤ 3)
    (h : OverflowTail [9,8,v] s 15 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,he,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,he2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,n,_s3,_hs3,_hc,hn,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨h1,hlow1⟩ := growing_source_balance 6 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy he hy2
  have hy' : SevenColumn.carry (3+9*z) w = z := by simpa only [h1] using hy2
  rw [hlow1,h1] at he2
  obtain ⟨h2,hlow2⟩ := growing_source_balance 3 5 z b w n
    (by decide) (by decide) hz hb hw hn hy' he2 hy3
  have hy'' : SevenColumn.carry (5+9*w) n = w := by simpa only [h2] using hy3
  rw [hlow1,hlow2,h2] at he3
  have hbound := growing_output_bounds 5 w v c n hw hn hy'' he3
  omega

theorem actual_six_nine_eight_small_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : v ≤ 3)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,8,v]) : False := by
  have hshort := first_three_of_four (columnSum d L) 6 9 8 v hp
  obtain ⟨e,K,he,hKL,_hwidth,hcols,ho⟩ :=
    actual_six_nine_eight_growing_predecessor t L d hL hd hshort
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hK : ([9,8,v] : List Nat).length+1 ≤ K := by change 4 ≤ K; omega
  have hz := short_forward_nongrowing 6 [9,8,v] (by decide) (by decide)
    (fun s h => six_nine_eight_small_growing_impossible v s hv h) q K ha hK hip
  omega

/-- Exact nongrowing inversion retains the independently supplied third and fourth bits. -/
theorem twelve_eighteen_seven_plus_nongrowing_source
    (b c : Nat) (hb : b < 2) (hc : c < 2)
    (s : List Nat) (h : NoOverflow [12,18,7+9*b,1+9*c] s 0 0) :
    s = [6,9,3+5*b,10-10*b+5*c] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 6 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_eighteen_source a1 0 0 z1
    ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 9 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique (7+9*b) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3+5*b := by omega
  have hport2 : z2 = 1-b := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hzport3,_hlow3⟩ := nongrowing_inverse_unique (1+9*c) a3 0 (1-b) z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 10-10*b+5*c := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def TwelveEighteenNongrowingPorts
    (q : Nat → Nat) (K b c : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 0 ∧
  DecimalDigits.carry q (K-2) = 0 ∧
  DecimalDigits.carry q (K-3) = 1-b ∧
  DecimalDigits.carry q (K-4) = 1-c ∧
  DecimalDigits.carry q 1 = 0 ∧
  DecimalDigits.carry q 2 = 0 ∧
  DecimalDigits.carry q 3 = 0 ∧
  DecimalDigits.carry q 4 = 1-b ∧
  SevenColumn.carry (q 3) (1-c) = 1-b

/-- All terminal ports are the actual reverse carries of the supplied source. -/
theorem twelve_eighteen_nongrowing_ports
    (q : Nat → Nat) (K b c : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K) (hb : b < 2) (hc : c < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [12,18,7+9*b,1+9*c])
    (hs : wordPrefix q 4 = [6,9,3+5*b,10-10*b+5*c]) :
    TwelveEighteenNongrowingPorts q K b c := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 6 at h0
  change q 1 = 9 at h1
  change q 2 = 3+5*b at h2
  change q 3 = 10-10*b+5*c at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 12 at he0
  change nextColumns q K 1 = 18 at he1
  change nextColumns q K 2 = 7+9*b at he2
  change nextColumns q K 3 = 1+9*c at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
    omega
  have hc4 : DecimalDigits.carry q 4 = 1-b := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1-b
    rw [h3,hc3]
    omega
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 0 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1-b := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = 1-c := by omega
  have hreverse := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi4,hr3,hr4] at hreverse
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hreverse.symm⟩

/-- Head twelve excludes growth before the same four-column nongrowing inverse is used. -/
theorem actual_twelve_eighteen_nongrowing_predecessor
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*c] ∧
      TwelveEighteenNongrowingPorts (columnSum e K) K b c := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [12,18,7+9*b,1+9*c] ha (by omega) ho hip
  have hsource := twelve_eighteen_seven_plus_nongrowing_source b c hb hc _ hno
  have hports := twelve_eighteen_nongrowing_ports q K b c ha (by omega) hb hc ho hip hsource
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩

/-- The two mismatched bits are excluded on the same actual nongrowing predecessor. -/
theorem actual_six_nine_bit_correlation
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,3+5*b,10-10*b+5*c]) :
    c = b := by
  by_cases hbzero : b = 0
  · by_cases hczero : c = 0
    · omega
    · have hcone : c = 1 := by omega
      have hpbad : wordPrefix (columnSum d L) 4 = [6,9,3,15] := by
        simpa only [hbzero,hcone] using hp
      exact False.elim (actual_six_nine_three_high_impossible t L 15 d hL
        (by decide) hd hpbad)
  · have hbone : b = 1 := by omega
    by_cases hcone : c = 1
    · omega
    · have hczero : c = 0 := by omega
      have hpbad : wordPrefix (columnSum d L) 4 = [6,9,8,0] := by
        simpa only [hbone,hczero] using hp
      exact False.elim (actual_six_nine_eight_small_impossible t L 0 d hL
        (by decide) hd hpbad)

theorem actual_twelve_eighteen_bit_correlation
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c]) :
    c = b := by
  obtain ⟨e,K,he,hKL,_hwidth,_hcols,_ho,hsource,_hports⟩ :=
    actual_twelve_eighteen_nongrowing_predecessor t L b c d hL hb hc hd hp
  exact actual_six_nine_bit_correlation (t-1) K b c e (by omega) hb hc he hsource

/-- Reflection at widths five and six and the actual central column at seven supply the extra width. -/
theorem actual_twelve_eighteen_correlated_width_eight
    (t L b : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*b])
    (e : Nat → Nat) (K : Nat)
    (_he : Canonical (orbit 196 (t-1)) e K) (hKL : K = L)
    (hs : wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*b]) :
    8 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change columnSum d L 1 = 18 at h1
  change columnSum d L 2 = 7+9*b at h2
  change columnSum d L 3 = 1+9*b at h3
  have ha := canonical_admissible _ _ _ hd
  have hn5 : L ≠ 5 := by
    intro h5
    have hr := ha.2.2.2.1 1 (by omega)
    have hh : columnSum d L 1 = columnSum d L 3 := by simpa only [h5] using hr
    omega
  have hn6 : L ≠ 6 := by
    intro h6
    have hr := ha.2.2.2.1 2 (by omega)
    have hh : columnSum d L 2 = columnSum d L 3 := by simpa only [h6] using hr
    omega
  have hn7 : L ≠ 7 := by
    intro h7
    by_cases hbzero : b = 0
    · have hc : columnSum d 7 3 = 2*d 3 := odd_center_input d 3
      rw [h7,hbzero] at h3
      omega
    · have hbone : b = 1 := by omega
      have hK7 : K = 7 := by omega
      have hs3 := congrArg (fun s : List Nat => s.getD 3 0) hs
      change columnSum e K 3 = 10-10*b+5*b at hs3
      have hc : columnSum e 7 3 = 2*e 3 := odd_center_input e 3
      rw [hK7,hbone] at hs3
      omega
  omega

/-- The actual equal-balance wrapper reuses the public scalar balance and the same reverse port. -/
theorem growing_actual_equal_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A) :
    q i = 9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (K-i) ≤ p := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p := by
    exact hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := by
    exact hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext,hbit⟩ := growing_equal_balance A p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_,hbit⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext


/-- In the b=0 correlated arm, the final output ten forces source zero then source nine. -/
theorem six_nine_three_ten_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,3,10]) :
    ∃ a, a < 2 ∧ wordPrefix q 4 = [15,3+9*a,0,9] ∧
      FiveTwelveGrowingPorts q K a 0 1 1 ∧
      DecimalDigits.carry q 4 = 0 := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 6 9 3 10
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 15 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hab : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hbb : b < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have hcb : c < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hnb : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 3 at he2
  change nextColumns q K 3 = 10 at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 6 3 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 3+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3,_hba⟩ := growing_actual_equal_balance q K 2 3 a ha
    (by decide) (by omega) ho hab h1 hc2 hu2 he2
  change q 2 = 9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi23,h2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at hemit
  change 10 = lowDigit (q 3) b + lowDigit (9*b) c at hemit
  have hprevious := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23,h2] at hprevious
  change b = SevenColumn.carry (9*b) c at hprevious
  have hreverse := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hreverse
  change c = SevenColumn.carry (q 3) n at hreverse
  have hq3 := ha.2.2.1 3 (by omega)
  have hbzero : b = 0 := by
    by_cases hbzero : b = 0
    · exact hbzero
    · have hbone : b = 1 := by omega
      have hcone : c = 1 := by
        rw [hbone] at hprevious
        simp only [SevenColumn.carry] at hprevious
        omega
      have hm := Nat.mod_lt (q 3+1) (by decide : 0 < 10)
      rw [hbone,hcone] at hemit
      simp only [SevenColumn.lowDigit] at hemit
      omega
  have hcone : c = 1 := by
    have hm := Nat.mod_lt (q 3) (by decide : 0 < 10)
    have he := hemit
    rw [hbzero] at he
    simp only [SevenColumn.lowDigit] at he
    omega
  have h3 : q 3 = 9 := by
    have he := hemit
    rw [hbzero,hcone] at he
    simp only [SevenColumn.lowDigit] at he
    omega
  have hnone : n = 1 := by
    rw [hcone,h3] at hreverse
    simp only [SevenColumn.carry] at hreverse
    omega
  have h2zero : q 2 = 0 := by omega
  have hc3zero : DecimalDigits.carry q 3 = 0 := by omega
  have hc4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [h3,hc3zero]
  have hbport : DecimalDigits.carry q (K-2) = 0 := hbzero
  have hcport : DecimalDigits.carry q (K-3) = 1 := hcone
  have hnport : DecimalDigits.carry q (K-4) = 1 := hnone
  have hports : FiveTwelveGrowingPorts q K a 0 1 1 := by
    refine ⟨hab,by decide,by decide,by decide,rfl,hbport.symm,
      hcport.symm,hnport.symm,hc1,hc2,hc3zero,?_,?_⟩
    · rw [h2zero]
      decide
    · rw [h3]
      decide
  have hs : wordPrefix q 4 = [15,3+9*a,0,9] := by
    rw [prefix_four,h0,h1,h2zero,h3]
  exact ⟨a,hab,hs,hports,hc4⟩

/-- The b=1 correlated arm retains both new lower ports and their actual terminal reverse bit. -/
theorem six_nine_eight_five_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,8,5]) :
    ∃ a d e n, FiveTwelveGrowingPorts q K a d e n ∧
      wordPrefix q 4 = [15,3+9*a,5+9*d,9*e] ∧
      e ≤ d ∧ (e = 1 → n = 1) ∧ DecimalDigits.carry q 4 = e := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 6 9 8 5
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 15 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let d := DecimalDigits.carry q (K-2)
  let e := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hab : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hdb : d < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have heb : e < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    change DecimalDigits.carry q (K-3) < 2
    omega
  have hnb : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 8 at he2
  change nextColumns q K 3 = 5 at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = d := by rw [hi3]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 6 3 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 3+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 3 5 a ha
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 5+9*d at h2
  change DecimalDigits.carry q 3 = d at hc3
  obtain ⟨h3,hc4,hed⟩ := growing_actual_equal_balance q K 3 5 d ha
    (by decide) (by omega) ho hdb h2 hc3 hu3 he3
  change q 3 = 9*e at h3
  change DecimalDigits.carry q 4 = e at hc4
  change e ≤ d at hed
  have hr2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23] at hr2
  have hr3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hr3
  have hports : FiveTwelveGrowingPorts q K a d e n := by
    exact ⟨hab,hdb,heb,hnb,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hr2.symm,hr3.symm⟩
  have hterminal : e = 1 → n = 1 := by
    intro heone
    have hh := hr3
    change e = SevenColumn.carry (q 3) n at hh
    rw [h3,heone] at hh
    simp only [SevenColumn.carry] at hh
    omega
  have hs : wordPrefix q 4 = [15,3+9*a,5+9*d,9*e] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨a,d,e,n,hports,hs,hed,hterminal,hc4⟩

def SixNineCorrelatedGrowingSources
    (q : Nat → Nat) (b a d e n : Nat) : Prop :=
  (b = 0 ∧ d = 0 ∧ e = 1 ∧ n = 1 ∧
    wordPrefix q 4 = [15,3+9*a,0,9] ∧ DecimalDigits.carry q 4 = 0) ∨
  (b = 1 ∧ wordPrefix q 4 = [15,3+9*a,5+9*d,9*e] ∧
    e ≤ d ∧ (e = 1 → n = 1) ∧ DecimalDigits.carry q 4 = e)

theorem actual_six_nine_correlated_growing_predecessor
    (t L b : Nat) (d : Nat → Nat)
    (hL : 8 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,3+5*b,10-10*b+5*b]) :
    ∃ f M, Canonical (orbit 196 (t-1)) f M ∧ M+1 = L ∧ 7 ≤ M ∧
      nextWidth (columnSum f M) M = L ∧
      (∀ i, i < L → nextColumns (columnSum f M) M i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f M) M = 1 ∧
      ∃ a v w n, FiveTwelveGrowingPorts (columnSum f M) M a v w n ∧
        SixNineCorrelatedGrowingSources (columnSum f M) b a v w n := by
  by_cases hbzero : b = 0
  · have hp0 : wordPrefix (columnSum d L) 4 = [6,9,3,10] := by
      simpa only [hbzero] using hp
    obtain ⟨f,M,hf,hML,hwidth,hcols,ho⟩ :=
      actual_six_nine_three_positive_growing_predecessor t L 10 d
        (by omega) (by decide) hd hp0
    let q := columnSum f M
    have ha : Admissible M q := canonical_admissible _ _ _ hf
    have hip := (image_four q M L d (by omega) hcols).trans hp0
    obtain ⟨a,_hab,hs,hports,hc4⟩ :=
      six_nine_three_ten_growing_source q M ha (by omega) ho hip
    refine ⟨f,M,hf,hML,by omega,hwidth,hcols,ho,a,0,1,1,hports,Or.inl ?_⟩
    exact ⟨hbzero,rfl,rfl,rfl,hs,hc4⟩
  · have hbone : b = 1 := by omega
    have hp1 : wordPrefix (columnSum d L) 4 = [6,9,8,5] := by
      simpa only [hbone] using hp
    have hshort := first_three_of_four (columnSum d L) 6 9 8 5 hp1
    obtain ⟨f,M,hf,hML,hwidth,hcols,ho⟩ :=
      actual_six_nine_eight_growing_predecessor t L d (by omega) hd hshort
    let q := columnSum f M
    have ha : Admissible M q := canonical_admissible _ _ _ hf
    have hip := (image_four q M L d (by omega) hcols).trans hp1
    obtain ⟨a,v,w,n,hports,hs,hbound,hterminal,hc4⟩ :=
      six_nine_eight_five_growing_source q M ha (by omega) ho hip
    refine ⟨f,M,hf,hML,by omega,hwidth,hcols,ho,a,v,w,n,hports,Or.inr ?_⟩
    exact ⟨hbone,hs,hbound,hterminal,hc4⟩

theorem six_nine_correlated_growing_center
    (t M b a v w n : Nat) (f : Nat → Nat)
    (_hf : Canonical (orbit 196 t) f M)
    (hports : FiveTwelveGrowingPorts (columnSum f M) M a v w n)
    (hcases : SixNineCorrelatedGrowingSources (columnSum f M) b a v w n)
    (hM : M = 7) : b = 1 ∧ w = 0 := by
  have hw : w < 2 := hports.2.2.1
  have hc : columnSum f 7 3 = 2*f 3 := odd_center_input f 3
  rcases hcases with ⟨_hbzero,_hvzero,_hwone,_hnone,hs,_hc4⟩ |
    ⟨hbone,hs,_hbound,_hterminal,_hc4⟩
  · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change columnSum f M 3 = 9 at h3
    rw [hM] at h3
    omega
  · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
    change columnSum f M 3 = 9*w at h3
    rw [hM] at h3
    exact ⟨hbone,by omega⟩

def TwelveEighteenCorrelationHistory
    (t L b c : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c] ∧
    b < 2 ∧ c < 2 ∧ c = b ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*c] ∧
      TwelveEighteenNongrowingPorts (columnSum e K) K b c ∧
      ∃ f M, Canonical (orbit 196 (t-2)) f M ∧ M+1 = K ∧ 7 ≤ M ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f M) M = 1 ∧
        ∃ a v w n, FiveTwelveGrowingPorts (columnSum f M) M a v w n ∧
          SixNineCorrelatedGrowingSources (columnSum f M) b a v w n ∧
          (M = 7 → b = 1 ∧ w = 0)

/-- No old source witness is replaced: this history starts from the supplied actual S row. -/
theorem actual_twelve_eighteen_correlation_history
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c]) :
    TwelveEighteenCorrelationHistory t L b c d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩ :=
    actual_twelve_eighteen_nongrowing_predecessor t L b c d hL hb hc hd hp
  have hcb := actual_six_nine_bit_correlation (t-1) K b c e (by omega) hb hc he hsource
  have hpc : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*b] := by
    simpa only [hcb] using hp
  have hsc : wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*b] := by
    simpa only [hcb] using hsource
  have hL8 := actual_twelve_eighteen_correlated_width_eight t L b d hL hb hd hpc e K he hKL hsc
  obtain ⟨f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases⟩ :=
    actual_six_nine_correlated_growing_predecessor (t-1) K b e (by omega) hb he hsc
  have hf' : Canonical (orbit 196 (t-2)) f M := by
    simpa only [Nat.sub_sub] using hf
  have hcenter := six_nine_correlated_growing_center (t-2) M b a v w n f hf' hfports hfcases
  exact ⟨hp,hb,hc,hcb,hL8,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf',hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter⟩

/-- The exact supplied seventh row receives the correlated earlier history. -/
theorem seven_step_one_zero_correlation
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzzero : z = 0) (hrone : r = 1) :
    a = 1 ∧ c = b ∧ 8 ≤ J7 ∧ J7+3 = L ∧
      Canonical (orbit 196 (t-7)) e7 J7 ∧
      FiveTwelveGrowingPorts (columnSum e7 J7) J7 a b c n7 ∧
      DecimalDigits.carry (columnSum e7 J7) 4 = c ∧
      TwelveEighteenCorrelationHistory (t-7) J7 b c e7 := by
  obtain ⟨_hp,_hL,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step1,hJ1,_pref1,_ports1⟩ := hs1
  obtain ⟨_step2,hJ2,_bound2,_ports2,_pref2,_center2⟩ := hs2
  obtain ⟨_step3,hJ3,_bound3,_pref3,_ports3⟩ := hs3
  obtain ⟨_step4,hJ4,_bound4,_ports4,_carry4,_pref4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨_step5,hJ5,_bound5,_pref5,_ports5⟩ := hs5
  obtain ⟨_step6,hJ6,_bound6,_pref6,_ports6⟩ := hs6
  obtain ⟨step7,hJ7,bound7,ports7,cases7⟩ := hs7
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using step7.1
  have selected : a = 1 ∧
      wordPrefix (columnSum e7 J7) 4 = [12,18,7+9*b,1+9*c] ∧
      DecimalDigits.carry (columnSum e7 J7) 4 = c := by
    rcases cases7 with h | h | h | h
    · have hpzero := h.1
      omega
    · have hrzero := h.2.2.1
      omega
    · exact h.2.2.2
    · have hzone := h.2.1
      omega
  have corr := actual_twelve_eighteen_correlation_history
    (t-7) J7 b c e7 bound7 ports7.2.1 ports7.2.2.1 he7 selected.2.1
  exact ⟨selected.1,corr.2.2.2.1,corr.2.2.2.2.1,by omega,
    he7,ports7,selected.2.2,corr⟩

/-- The original complete frame is returned verbatim, including n0, n4, and n7. -/
theorem seven_step_one_zero_preserves_frame
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzzero : z = 0) (hrone : r = 1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      TwelveEighteenCorrelationHistory (t-7) J7 b c e7 := by
  have result := seven_step_one_zero_correlation t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzzero hrone
  exact ⟨history,result.2.2.2.2.2.2.2⟩

#print axioms three_four_eleven_high_growing_impossible
#print axioms actual_three_four_eleven_high_impossible
#print axioms six_nine_three_positive_nongrowing_source
#print axioms actual_six_nine_three_positive_growing_predecessor
#print axioms six_nine_three_high_growing_impossible
#print axioms actual_six_nine_three_high_impossible
#print axioms six_nine_eight_small_growing_impossible
#print axioms actual_six_nine_eight_small_impossible
#print axioms twelve_eighteen_seven_plus_nongrowing_source
#print axioms twelve_eighteen_nongrowing_ports
#print axioms actual_twelve_eighteen_nongrowing_predecessor
#print axioms actual_six_nine_bit_correlation
#print axioms actual_twelve_eighteen_bit_correlation
#print axioms actual_twelve_eighteen_correlated_width_eight
#print axioms growing_actual_equal_balance
#print axioms six_nine_three_ten_growing_source
#print axioms six_nine_eight_five_growing_source
#print axioms actual_six_nine_correlated_growing_predecessor
#print axioms six_nine_correlated_growing_center
#print axioms actual_twelve_eighteen_correlation_history
#print axioms seven_step_one_zero_correlation
#print axioms seven_step_one_zero_preserves_frame

end Actual196TwoFourteenOuterOneZero

