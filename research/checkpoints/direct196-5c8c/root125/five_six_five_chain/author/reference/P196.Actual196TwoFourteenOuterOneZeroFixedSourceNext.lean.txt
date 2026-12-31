import P196.Actual196TwoFourteenOuterOneZeroCorrelation

/-!
Native bounded extraction of the already retained R28/R29 local carry proofs.
The historical sources and all failed local variants remain immutable.
Only the current SevenStepFrame arm p=1,z=0,r=1 is refined; no other arm
is selected, replaced, or excluded by this source.
The two private plus-nine utilities are exact copies from native OuterLastRows.
The zero and small-prefix helpers are attributed to the historical HeadBit source.
All original actual rows, pointwise maps, lower and reverse carries are retained.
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

private theorem growing_plus_nine_balance (A p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+9 = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 9+9*z ∧ SevenColumn.carry a p = z ∧
      (z = 0 → p = 0 ∧ r = 0) := by
  have hprev := Nat.mod_add_div (A+9*p+z) 10
  have hsource := Nat.mod_add_div (a+p) 10
  have hrev := Nat.mod_add_div (a+r) 10
  have hrem : (a+p)%10 < 10 := Nat.mod_lt _ (by decide)
  simp only [SevenColumn.carry] at hy hreverse
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hprev
  rw [hreverse] at hrev
  have hpz : p ≤ z := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hz' with hz0 | hz1
  · have hp0 : p = 0 := by omega
    have ha9 : a = 9 := by omega
    have hr0 : r = 0 := by omega
    refine ⟨by omega,?_,?_⟩
    · simp only [SevenColumn.carry]
      omega
    · intro _hz
      exact ⟨hp0,hr0⟩
  · have ha18 : a = 18 := by omega
    refine ⟨by omega,?_,?_⟩
    · simp only [SevenColumn.carry]
      omega
    · intro hz0
      omega

private theorem growing_actual_plus_nine_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A+9) :
    q i = 9+9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) ∧
      (DecimalDigits.carry q (K-i) = 0 →
        p = 0 ∧ DecimalDigits.carry q (K-1-i) = 0) := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A+9 = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext,hterminal⟩ := growing_plus_nine_balance A p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_,hterminal⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

private theorem zero_zero_ports
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha0 : a = 0 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha0,hz0,by simp [ha0,SevenColumn.carry]⟩

private theorem first_growing_below
    (v w : Nat) (p s : List Nat) (hsmall : w+1 < v)
    (h : OverflowTail (w :: p) s (v+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds v 1 w a z (by decide) hz hy hv
  omega

theorem one_zero_small_growing_impossible
    (u : Nat) (hu : u ≤ 8)
    (s : List Nat) (h : OverflowTail [0,u] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    1 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨a2,z2,_r2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hz2zero : z2 = 0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hz2zero] at hv2
  have h9 : SevenColumn.lowDigit 9 0 = 9 := by decide
  rw [h9] at hv2
  omega

theorem actual_one_zero_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hu : u ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,0,u]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [0,u] (by decide) (by decide)
    (one_zero_small_growing_impossible u hu) q K ha (by change 3 ≤ K; omega) hip
  omega

theorem two_zero_ten_bit_nongrowing_source
    (y : Nat) (hy : y < 2)
    (s : List Nat) (h : NoOverflow [2,0,10+y] s 0 0) :
    s = [1,0,5] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1',hlow1⟩ := zero_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (10+y) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_two_zero_ten_bit_impossible
    (t L y : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L) (hy : y < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,0,10+y]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [0,10+y] (by decide) (by decide)
    (fun s h => first_growing_below 2 0 [10+y] s (by decide) h)
    q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,0,10+y]
    ha (by omega) ho hip
  have hsource := two_zero_ten_bit_nongrowing_source y hy _ hno
  exact actual_one_zero_small_impossible (t-1) K 5 e (by omega) (by omega) (by decide) he hsource

theorem zero_low_one_high_zero_impossible
    (a z : Nat)
    (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 1 + lowDigit a z) : False := by
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem seven_sixteen_small_growing_impossible
    (v : Nat) (hvsmall : v ≤ 7) (s : List Nat)
    (h : OverflowTail [16,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have he : 7+9 = lowDigit a 1 + lowDigit 16 z := hv
  obtain ⟨hsource,hlow,_hboundary⟩ := growing_plus_nine_balance 7 1 a z w
    (by decide) ha hz hw hy he hy2
  have hy' : SevenColumn.carry (9+9*z) w = z := by
    simpa only [hsource] using hy2
  have he' : v = lowDigit b z + lowDigit (9+9*z) w := by
    rw [hlow,hsource] at hv2
    exact hv2
  have hbound := growing_output_bounds 9 z v b w hz hw hy' he'
  omega

theorem actual_seven_sixteen_small_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : v ≤ 7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,16,v]) : False := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 16 at h1
  obtain ⟨e,K,he,_hwidth,hcols,ho,hKL⟩ :=
    Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t L 16 d hL hd h0 h1 (Or.inr rfl)
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hK : ([16,v] : List Nat).length+1 ≤ K := by
    change 3 ≤ K
    omega
  have hz := short_forward_nongrowing 7 [16,v] (by decide) (by decide)
    (seven_sixteen_small_growing_impossible v hv) q K hadm hK hip
  omega

theorem fifteen_twelve_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [15,12,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz01 : z0 = 1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,_hs2,_ha2,_hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  exact zero_low_one_high_zero_impossible a2 z2 hy2 hv2

theorem actual_fifteen_twelve_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [15,12,0]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [15,12,0] hadm (by omega) ho hip
  exact fifteen_twelve_zero_nongrowing_impossible _ hno

theorem fifteen_three_five_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [15,3,5,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz01 : z0 = 1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have hz20 : z2 = 0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,_s4,_hs3,_ha3,_hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  exact zero_low_one_high_zero_impossible a3 z3 hy3 hv3

theorem actual_fifteen_three_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3,5,0]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [15,3,5,0] hadm (by omega) ho hip
  exact fifteen_three_five_zero_nongrowing_impossible _ hno

theorem fifteen_twelve_five_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [15,12,5,0] s 0 0) :
    s = [7,16,2,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz01 : z0 = 1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2 := by simpa using heq2
  have hz20 : z2 = 0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,_hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 0 := by
    simp only [SevenColumn.carry] at hy3
    simp only [SevenColumn.lowDigit] at hv3
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_fifteen_twelve_five_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,12,5,0]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [15,12,5,0] hadm (by omega) ho hip
  have hs := fifteen_twelve_five_zero_nongrowing_source _ hno
  have hs3 := first_three_of_four q 7 16 2 0 hs
  exact actual_seven_sixteen_small_impossible (t-1) K 2 e (by omega) (by decide) he hs3

theorem actual_fifteen_correlated_one_impossible
    (t L a v w : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (ha : a < 2) (hv : v < 2) (hwv : w ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3+9*a,5+9*v,9*w]) : False := by
  by_cases hvone : v = 1
  · have hs3 := first_three_of_four (columnSum d L) 15 (3+9*a) (5+9*v) (9*w) hp
    have hdead : wordPrefix (columnSum d L) 3 = [15,3+9*a,14] := by
      simpa only [hvone,Nat.mul_one] using hs3
    exact actual_fifteen_three_plus_fourteen_impossible t L a d hL ha hd hdead
  · have hvzero : v = 0 := by omega
    have hwzero : w = 0 := by omega
    by_cases hazero : a = 0
    · have hdead : wordPrefix (columnSum d L) 4 = [15,3,5,0] := by
        simpa only [hazero,hvzero,hwzero,Nat.mul_zero,Nat.add_zero] using hp
      exact actual_fifteen_three_five_zero_impossible t L d hL hd hdead
    · have haone : a = 1 := by omega
      have hdead : wordPrefix (columnSum d L) 4 = [15,12,5,0] := by
        simpa only [haone,hvzero,hwzero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] using hp
      exact actual_fifteen_twelve_five_zero_impossible t L d hL hd hdead

theorem actual_six_nine_correlated_source_fixed
    (t L b a v w n : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hports : FiveTwelveGrowingPorts (columnSum d L) L a v w n)
    (hsource : SixNineCorrelatedGrowingSources (columnSum d L) b a v w n) :
    b = 0 ∧ a = 0 ∧ v = 0 ∧ w = 1 ∧ n = 1 ∧
      wordPrefix (columnSum d L) 4 = [15,3,0,9] ∧
      DecimalDigits.carry (columnSum d L) 4 = 0 := by
  have ha : a < 2 := hports.1
  have hv : v < 2 := hports.2.1
  rcases hsource with hzero | hone
  · obtain ⟨hb,hvzero,hw,hn,hp,hc4⟩ := hzero
    have hazero : a = 0 := by
      by_cases hzero : a = 0
      · exact hzero
      · have haone : a = 1 := by omega
        have hs3 := first_three_of_four (columnSum d L) 15 (3+9*a) 0 9 hp
        have hdead : wordPrefix (columnSum d L) 3 = [15,12,0] := by
          simpa only [haone,Nat.mul_one] using hs3
        exact False.elim (actual_fifteen_twelve_zero_impossible t L d hL hd hdead)
    refine ⟨hb,hazero,hvzero,hw,hn,?_,hc4⟩
    simpa only [hazero,Nat.mul_zero,Nat.add_zero] using hp
  · obtain ⟨_hb,hp,hwv,_hn,_hc4⟩ := hone
    exact False.elim (actual_fifteen_correlated_one_impossible t L a v w d hL ha hv hwv hd hp)

theorem fifteen_three_zero_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [15,3,0,9] s 0 0) :
    s = [7,11,9,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz01 : z0 = 1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hfixed : a2 = 9 ∧ z2 = 1 ∧ SevenColumn.carry a2 1 = 1 := by
    simp only [SevenColumn.carry] at hy2
    simp only [SevenColumn.lowDigit] at hv2
    refine ⟨by omega,by omega,?_⟩
    simp only [SevenColumn.carry]
    omega
  obtain ⟨h2,hz21,hlow2⟩ := hfixed
  rw [hlow2,hz21] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 14 := by
    simp only [SevenColumn.carry] at hy3
    simp only [SevenColumn.lowDigit] at hv3
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FifteenThreeZeroNineNongrowingPorts (q : Nat → Nat) (K : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 1 ∧
  DecimalDigits.carry q (K-2) = 1 ∧
  DecimalDigits.carry q (K-3) = 1 ∧
  DecimalDigits.carry q (K-4) = 0 ∧
  DecimalDigits.carry q 1 = 0 ∧
  DecimalDigits.carry q 2 = 1 ∧
  DecimalDigits.carry q 3 = 1 ∧
  DecimalDigits.carry q 4 = 1 ∧
  SevenColumn.carry (q 2) 1 = 1 ∧
  SevenColumn.carry (q 3) 0 = 1

theorem fifteen_three_zero_nine_nongrowing_ports
    (q : Nat → Nat) (K : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [15,3,0,9])
    (hs : wordPrefix q 4 = [7,11,9,14]) :
    FifteenThreeZeroNineNongrowingPorts q K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 7 at h0
  change q 1 = 11 at h1
  change q 2 = 9 at h2
  change q 3 = 14 at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 15 at he0
  change nextColumns q K 1 = 3 at he1
  change nextColumns q K 2 = 0 at he2
  change nextColumns q K 3 = 9 at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 1
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1
    rw [h3,hc3]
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
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = 0 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi3,hr2,hr3] at hreverse2
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi4,hr3,hr4] at hreverse3
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hreverse2.symm,hreverse3.symm⟩

theorem actual_fifteen_three_zero_nine_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3,0,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,11,9,14] ∧
      FifteenThreeZeroNineNongrowingPorts (columnSum e K) K := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 15 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [15,3,0,9] hadm (by omega) ho hip
  have hs := fifteen_three_zero_nine_nongrowing_source _ hno
  have hports := fifteen_three_zero_nine_nongrowing_ports q K hadm (by omega) ho hip hs
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hs,hports⟩

def TwelveEighteenFixedSourceHistory
    (t L b c : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c] ∧
    b < 2 ∧ c < 2 ∧ c = b ∧ b = 0 ∧ c = 0 ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*c] ∧
      TwelveEighteenNongrowingPorts (columnSum e K) K b c ∧
      ∃ f M, Canonical (orbit 196 (t-2)) f M ∧ M+1 = K ∧ 8 ≤ M ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f M) M = 1 ∧
        ∃ a v w n, FiveTwelveGrowingPorts (columnSum f M) M a v w n ∧
          SixNineCorrelatedGrowingSources (columnSum f M) b a v w n ∧
          (M = 7 → b = 1 ∧ w = 0) ∧
          a = 0 ∧ v = 0 ∧ w = 1 ∧ n = 1 ∧
          wordPrefix (columnSum f M) 4 = [15,3,0,9] ∧
          DecimalDigits.carry (columnSum f M) 4 = 0 ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = M ∧ 8 ≤ J ∧
            nextWidth (columnSum g J) J = M ∧
            (∀ i, i < M → nextColumns (columnSum g J) J i = columnSum f M i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 4 = [7,11,9,14] ∧
            FifteenThreeZeroNineNongrowingPorts (columnSum g J) J

theorem refine_twelve_eighteen_fixed_source_history
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenCorrelationHistory t L b c d) :
    TwelveEighteenFixedSourceHistory t L b c d := by
  obtain ⟨hp,hb,hc,hcb,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter⟩ := history
  obtain ⟨hbzero,hazero,hvzero,hwone,hnone,hfixed,hc4⟩ :=
    actual_six_nine_correlated_source_fixed (t-2) M b a v w n f
      (by omega) hf hfports hfcases
  have hczero : c = 0 := by omega
  have hM8 : 8 ≤ M := by
    by_cases hwide : 8 ≤ M
    · exact hwide
    · have hM7 : M = 7 := by omega
      have hh := hcenter hM7
      omega
  obtain ⟨g,J,hg,hJM,hgw,hgc,hgo,hG,hgports⟩ :=
    actual_fifteen_three_zero_nine_nongrowing_predecessor (t-2) M f
      (by omega) hf hfixed
  have hg' : Canonical (orbit 196 (t-3)) g J := by
    simpa only [Nat.sub_sub] using hg
  exact ⟨hp,hb,hc,hcb,hbzero,hczero,by omega,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM8,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,
    hazero,hvzero,hwone,hnone,hfixed,hc4,
    g,J,hg',hJM,by omega,hgw,hgc,hgo,hG,hgports⟩

theorem twelve_eighteen_fixed_source_preserves_correlation_history
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenFixedSourceHistory t L b c d) :
    TwelveEighteenCorrelationHistory t L b c d := by
  obtain ⟨hp,hb,hc,hcb,_hbzero,_hczero,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,_hfixed⟩ := history
  exact ⟨hp,hb,hc,hcb,by omega,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,by omega,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter⟩

theorem actual_twelve_eighteen_fixed_source_history
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c]) :
    TwelveEighteenFixedSourceHistory t L b c d := by
  exact refine_twelve_eighteen_fixed_source_history t L b c d
    (actual_twelve_eighteen_correlation_history t L b c d hL hb hc hd hp)

theorem four_one_one_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [4,1,1+2*b] s 0 0) :
    s = [2,0,10+b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using heq1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 10+b := by
    by_cases hbzero : b = 0
    · subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 1 a2 0 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
    · have hbone : b = 1 := by omega
      subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_four_one_one_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [4,1,1+2*b]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [1,1+2*b] (by decide) (by decide)
    (fun s h => first_growing_below 4 1 [1+2*b] s (by decide) h)
    q K hadm (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [4,1,1+2*b] hadm (by omega) ho hip
  have hs := four_one_one_plus_nongrowing_source b hb _ hno
  exact actual_two_zero_ten_bit_impossible (t-1) K b e
    (by omega) (by omega) hb he hs

theorem eight_two_two_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [8,2,2+5*b] s 0 0) :
    s = [4,1,1+2*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 4 := by simpa using heq0
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using heq1
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 1+2*b := by
    by_cases hbzero : b = 0
    · subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 2 a2 0 0 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
    · have hbone : b = 1 := by omega
      subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 7 a2 0 0 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_eight_two_two_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [8,2,2+5*b]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 8 [2,2+5*b] (by decide) (by decide)
    (fun s h => first_growing_below 8 2 [2+5*b] s (by decide) h)
    q K hadm (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [8,2,2+5*b] hadm (by omega) ho hip
  have hs := eight_two_two_plus_nongrowing_source b hb _ hno
  exact actual_four_one_one_plus_impossible (t-1) K b e (by omega) hb he hs

theorem sixteen_four_five_plus_nongrowing_source
    (b : Nat) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [16,4,5+9*b] s 0 0) :
    s = [8,2,2+5*b] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 16 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 8 := by simpa using heq0
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz10 : z1 = 0 := by simpa using hport1
  rw [hlow1,hz10] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 2+5*b := by
    by_cases hbzero : b = 0
    · subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 5 a2 0 0 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
    · have hbone : b = 1 := by omega
      subst b
      obtain ⟨heq,_hz,_hlow⟩ := nongrowing_inverse_unique 14 a2 0 0 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      simpa using heq
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_sixteen_four_five_plus_impossible
    (t L b : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,4,5+9*b]) : False := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 16 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [16,4,5+9*b] hadm (by omega) ho hip
  have hs := sixteen_four_five_plus_nongrowing_source b hb _ hno
  exact actual_eight_two_two_plus_impossible (t-1) K b e (by omega) hb he hs

theorem seven_eleven_nine_fourteen_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [7,11,9,14]) :
    ∃ a b c n, FiveTwelveGrowingPorts q K a b c n ∧
      wordPrefix q 4 = [16,4+9*a,5+9*b,9+9*c] ∧
      DecimalDigits.carry q 4 = c ∧ (c = 0 → b = 0 ∧ n = 0) := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 7 11 9 14
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 16 at h0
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
  change nextColumns q K 1 = 11 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 14 at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 7 4 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 4+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 4 5 a ha
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 5+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  obtain ⟨h3,hc4,hterminal⟩ := growing_actual_plus_nine_balance q K 3 5 b ha
    (by decide) (by omega) ho hbb h2 hc3 hu3 he3
  change q 3 = 9+9*c at h3
  change DecimalDigits.carry q 4 = c at hc4
  have ht : c = 0 → b = 0 ∧ n = 0 := by
    intro hczero
    have h := hterminal hczero
    rw [hi34] at h
    exact h
  have hr2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23] at hr2
  change b = SevenColumn.carry (q 2) c at hr2
  have hr3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hr3
  change c = SevenColumn.carry (q 3) n at hr3
  have hports : FiveTwelveGrowingPorts q K a b c n :=
    ⟨hab,hbb,hcb,hnb,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hr2.symm,hr3.symm⟩
  have hs : wordPrefix q 4 = [16,4+9*a,5+9*b,9+9*c] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨a,b,c,n,hports,hs,hc4,ht⟩

theorem actual_seven_eleven_nine_fourteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,11,9,14]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ a b c n, FiveTwelveGrowingPorts (columnSum e K) K a b c n ∧
        a = 1 ∧ wordPrefix (columnSum e K) 4 = [16,13,5+9*b,9+9*c] ∧
        DecimalDigits.carry (columnSum e K) 4 = c ∧
        (c = 0 → b = 0 ∧ n = 0) := by
  have ht := actual_width_five_three t L d (by omega) hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  obtain ⟨e,K,he,hwidth,hcols,ho,hKL⟩ :=
    Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t L 11 d (by omega) hd h0 h1 (Or.inl rfl)
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨a,b,c,n,hports,hs,hc4,hterminal⟩ :=
    seven_eleven_nine_fourteen_growing_source q K hadm (by omega) ho hip
  have ha : a < 2 := hports.1
  have hb : b < 2 := hports.2.1
  have haone : a = 1 := by
    by_cases hone : a = 1
    · exact hone
    · have hazero : a = 0 := by omega
      have hs3 := first_three_of_four q 16 (4+9*a) (5+9*b) (9+9*c) hs
      have hz : wordPrefix q 3 = [16,4,5+9*b] := by
        simpa only [hazero,Nat.mul_zero,Nat.add_zero] using hs3
      exact False.elim (actual_sixteen_four_five_plus_impossible (t-1) K b e (by omega) hb he hz)
  have hfixed : wordPrefix q 4 = [16,13,5+9*b,9+9*c] := by
    simpa only [haone,Nat.mul_one] using hs
  exact ⟨e,K,he,hKL,by omega,hwidth,hcols,ho,a,b,c,n,hports,haone,hfixed,hc4,hterminal⟩

def TwelveEighteenFixedSourceNextHistory
    (t L b c : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c] ∧
    b < 2 ∧ c < 2 ∧ c = b ∧ b = 0 ∧ c = 0 ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [6,9,3+5*b,10-10*b+5*c] ∧
      TwelveEighteenNongrowingPorts (columnSum e K) K b c ∧
      ∃ f M, Canonical (orbit 196 (t-2)) f M ∧ M+1 = K ∧ 8 ≤ M ∧
        nextWidth (columnSum f M) M = K ∧
        (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f M) M = 1 ∧
        ∃ a v w n, FiveTwelveGrowingPorts (columnSum f M) M a v w n ∧
          SixNineCorrelatedGrowingSources (columnSum f M) b a v w n ∧
          (M = 7 → b = 1 ∧ w = 0) ∧
          a = 0 ∧ v = 0 ∧ w = 1 ∧ n = 1 ∧
          wordPrefix (columnSum f M) 4 = [15,3,0,9] ∧
          DecimalDigits.carry (columnSum f M) 4 = 0 ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = M ∧ 8 ≤ J ∧
            nextWidth (columnSum g J) J = M ∧
            (∀ i, i < M → nextColumns (columnSum g J) J i = columnSum f M i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 4 = [7,11,9,14] ∧
            FifteenThreeZeroNineNongrowingPorts (columnSum g J) J ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧ 7 ≤ N ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              ∃ p q r k, FiveTwelveGrowingPorts (columnSum h N) N p q r k ∧
                p = 1 ∧ wordPrefix (columnSum h N) 4 = [16,13,5+9*q,9+9*r] ∧
                DecimalDigits.carry (columnSum h N) 4 = r ∧
                (r = 0 → q = 0 ∧ k = 0)

theorem refine_twelve_eighteen_fixed_source_next_history
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenFixedSourceHistory t L b c d) :
    TwelveEighteenFixedSourceNextHistory t L b c d := by
  obtain ⟨hp,hb,hc,hcb,hbzero,hczero,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,
    hazero,hvzero,hwone,hnone,hfixed,hc4,
    g,J,hg,hJM,hJ,hgw,hgc,hgo,hG,hgports⟩ := history
  obtain ⟨h,N,hh,hNJ,hN,hhw,hhc,hho,p,q,r,k,hhports,hpone,hH,hh4,hterminal⟩ :=
    actual_seven_eleven_nine_fourteen_growing_predecessor (t-3) J g
      (by omega) hg hG
  have hh' : Canonical (orbit 196 (t-4)) h N := by
    simpa only [Nat.sub_sub] using hh
  exact ⟨hp,hb,hc,hcb,hbzero,hczero,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,
    hazero,hvzero,hwone,hnone,hfixed,hc4,
    g,J,hg,hJM,hJ,hgw,hgc,hgo,hG,hgports,
    h,N,hh',hNJ,by omega,hhw,hhc,hho,p,q,r,k,hhports,hpone,hH,hh4,hterminal⟩

theorem twelve_eighteen_fixed_source_next_preserves_fixed_source_history
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenFixedSourceNextHistory t L b c d) :
    TwelveEighteenFixedSourceHistory t L b c d := by
  obtain ⟨hp,hb,hc,hcb,hbzero,hczero,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,
    hazero,hvzero,hwone,hnone,hfixed,hc4,
    g,J,hg,hJM,hJ,hgw,hgc,hgo,hG,hgports,_next⟩ := history
  exact ⟨hp,hb,hc,hcb,hbzero,hczero,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,M,hf,hMK,hM,hfw,hfc,hfo,a,v,w,n,hfports,hfcases,hcenter,
    hazero,hvzero,hwone,hnone,hfixed,hc4,
    g,J,hg,hJM,hJ,hgw,hgc,hgo,hG,hgports⟩

theorem actual_twelve_eighteen_fixed_source_next_history
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,7+9*b,1+9*c]) :
    TwelveEighteenFixedSourceNextHistory t L b c d := by
  exact refine_twelve_eighteen_fixed_source_next_history t L b c d
    (actual_twelve_eighteen_fixed_source_history t L b c d hL hb hc hd hp)

/-- Refine the exact final row of the supplied seven-step frame. -/
theorem seven_step_one_zero_fixed_source_next
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzzero : z = 0) (hrone : r = 1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      b = 0 ∧ c = 0 ∧
      TwelveEighteenFixedSourceNextHistory (t-7) J7 b c e7 := by
  obtain ⟨_ha,_hcb,_hJ,_hJL,_he,_hports,_hc4,hcorrelation⟩ :=
    seven_step_one_zero_correlation t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7
      history hpone hzzero hrone
  have hnext := refine_twelve_eighteen_fixed_source_next_history
    (t-7) J7 b c e7
    (refine_twelve_eighteen_fixed_source_history (t-7) J7 b c e7 hcorrelation)
  exact ⟨history,hnext.2.2.2.2.1,hnext.2.2.2.2.2.1,hnext⟩

#print axioms one_zero_small_growing_impossible
#print axioms actual_one_zero_small_impossible
#print axioms two_zero_ten_bit_nongrowing_source
#print axioms actual_two_zero_ten_bit_impossible
#print axioms zero_low_one_high_zero_impossible
#print axioms seven_sixteen_small_growing_impossible
#print axioms actual_seven_sixteen_small_impossible
#print axioms fifteen_twelve_zero_nongrowing_impossible
#print axioms actual_fifteen_twelve_zero_impossible
#print axioms fifteen_three_five_zero_nongrowing_impossible
#print axioms actual_fifteen_three_five_zero_impossible
#print axioms fifteen_twelve_five_zero_nongrowing_source
#print axioms actual_fifteen_twelve_five_zero_impossible
#print axioms actual_fifteen_correlated_one_impossible
#print axioms actual_six_nine_correlated_source_fixed
#print axioms fifteen_three_zero_nine_nongrowing_source
#print axioms fifteen_three_zero_nine_nongrowing_ports
#print axioms actual_fifteen_three_zero_nine_nongrowing_predecessor
#print axioms refine_twelve_eighteen_fixed_source_history
#print axioms twelve_eighteen_fixed_source_preserves_correlation_history
#print axioms actual_twelve_eighteen_fixed_source_history
#print axioms four_one_one_plus_nongrowing_source
#print axioms actual_four_one_one_plus_impossible
#print axioms eight_two_two_plus_nongrowing_source
#print axioms actual_eight_two_two_plus_impossible
#print axioms sixteen_four_five_plus_nongrowing_source
#print axioms actual_sixteen_four_five_plus_impossible
#print axioms seven_eleven_nine_fourteen_growing_source
#print axioms actual_seven_eleven_nine_fourteen_growing_predecessor
#print axioms refine_twelve_eighteen_fixed_source_next_history
#print axioms twelve_eighteen_fixed_source_next_preserves_fixed_source_history
#print axioms actual_twelve_eighteen_fixed_source_next_history
#print axioms seven_step_one_zero_fixed_source_next

end Actual196TwoFourteenOuterOneZero
