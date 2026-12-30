import P196.Actual196TwoFourteenOuterResiduals

/-!
Recover the existing R26 exclusion of the p=1,z=0,r=0 actual source.
All R26 public declarations below are attributed exact copies. Private support
is copied from current native EighteenRestriction/Branch, original SevenHigh,
and GrowingFirstRestrictions/Shape. The p=1,z=0,r=1 arm remains unresolved.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts
   actual_width_five_three nongrowth_front_equations actual_three_large_impossible)
open Actual196FourteenSourceEighteenZeroReturn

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

private theorem nongrowth_seven_high_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (hzero : nextColumns q L 0 = 7)
    (hsecond : 10 ≤ nextColumns q L 1) :
    q 0 = 3 ∧ 15 ≤ q 1 := by
  obtain ⟨he0,he1,hp1⟩ := nongrowth_front_equations q L ha hL hg
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  omega

private theorem actual_seven_high_successor_overflow (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : nextColumns (columnSum d L) L 0 = 7)
    (hsecond : 10 ≤ nextColumns (columnSum d L) L 1) :
    DecimalDigits.carry (columnSum d L) L = 1 := by
  have ha := canonical_admissible _ _ _ hd
  by_cases hg : DecimalDigits.carry (columnSum d L) L = 0
  · obtain ⟨hs0,hs1⟩ :=
      nongrowth_seven_high_source (columnSum d L) L ha (by omega) hg hzero hsecond
    exact False.elim (actual_three_large_impossible t L d ht hL hd hs0 (by omega))
  · have hb := DecimalDigits.carry_bounded (columnSum d L) L ha.2.2.1 L
      (Nat.le_refl L)
    omega

private theorem actual_seven_high_growing_predecessor (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 7)
    (hsecond : 10 ≤ columnSum d L 1) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  have ha := canonical_admissible _ _ _ he
  have he0 : nextColumns (columnSum e K) K 0 = 7 :=
    (hcols 0 (by omega)).trans hzero
  have he1 : 10 ≤ nextColumns (columnSum e K) K 1 := by
    rw [hcols 1 (by omega)]
    exact hsecond
  have hone : DecimalDigits.carry (columnSum e K) K = 1 := by
    by_cases hz : DecimalDigits.carry (columnSum e K) K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hwidth
      have hg := actual_seven_high_successor_overflow (t-1) K e
        (by omega) (by omega) he he0 he1
      omega
    · have hb := DecimalDigits.carry_bounded (columnSum e K) K ha.2.2.1 K
        (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,hone] using hwidth
  exact ⟨e,K,he,hwidth,hcols,hone,hKL⟩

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

private theorem growing_actual_minus_one_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1)
    (hA : 1 ≤ A) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A-1) :
    p = 1 ∧ DecimalDigits.carry q (K-i) = 0 ∧ q i = 9 ∧
      DecimalDigits.carry q (i+1) = 1 ∧
      DecimalDigits.carry q (K-1-i) = 0 := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A-1 = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p :=
    hprevious.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  obtain ⟨hpone,hzero,hsource,hnext⟩ := growing_minus_one_balance A p (q i)
    (DecimalDigits.carry q (K-i)) hA hp (by omega) (by omega) hy hemit
  have hlowone : DecimalDigits.carry q (i+1) = 1 := by
    change SevenColumn.carry (q i) (DecimalDigits.carry q i) = 1
    rw [hlow]
    exact hnext
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  rw [hsource,hzero] at hreverse
  have hterminal : DecimalDigits.carry q (K-1-i) = 0 := by omega
  exact ⟨hpone,hzero,hsource,hlowone,hterminal⟩

theorem three_four_high_growing_impossible
    (v : Nat) (s : List Nat) (hv : 12 ≤ v)
    (h : OverflowTail [4,v] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,he,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,he2,_tail2⟩ := overflow_uncons tail
  obtain ⟨h1,hlow⟩ := growing_source_balance 3 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy he hy2
  have hy' : SevenColumn.carry (1+9*z) w = z := by
    simpa only [h1] using hy2
  have he' : v = lowDigit b z + lowDigit (1+9*z) w := by
    rw [hlow,h1] at he2
    exact he2
  have hbound := growing_output_bounds 1 z v b w hz hw hy' he'
  omega

theorem actual_three_four_high_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hv : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,4,v]) : False := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = 4 at h1
  have hpair : wordPrefix (columnSum d L) 2 = [3,4] := by
    rw [prefix_two,h0,h1]
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_four_growing_predecessor t L d (by omega) (by omega) hd hpair
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hK : ([4,v] : List Nat).length+1 ≤ K := by change 3 ≤ K; omega
  have hz := short_forward_nongrowing 3 [4,v] (by decide) (by decide)
    (fun s h => three_four_high_growing_impossible v s hv h) q K ha hK hip
  omega

theorem seven_eleven_plus_five_growing_impossible
    (a : Nat) (ha : a < 2) (s : List Nat)
    (h : OverflowTail [11+5*a,16-10*a] s 16 1 1) : False := by
  obtain ⟨b,z,_s1,_hs,hb,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨c,w,_s2,_hs2,_hc,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  by_cases hazero : a = 0
  · have he : 7+4 = lowDigit b 1 + lowDigit 16 z := by
      simpa only [hazero,Nat.mul_zero,Nat.add_zero] using hv
    obtain ⟨h1,hlow⟩ := growing_source_balance 7 4 1 b z w
      (by decide) (by decide) (by decide) hb hz hw hy he hy2
    have hy' : SevenColumn.carry (4+9*z) w = z := by simpa only [h1] using hy2
    have he' : 16 = lowDigit c z + lowDigit (4+9*z) w := by
      rw [hlow,h1] at hv2
      simpa only [hazero,Nat.mul_zero,Nat.sub_zero] using hv2
    have hbound := growing_output_bounds 4 z 16 c w hz hw hy' he'
    omega
  · have haone : a = 1 := by omega
    have he : 7+9 = lowDigit b 1 + lowDigit 16 z := by
      simpa only [haone,Nat.mul_one] using hv
    obtain ⟨h1,hlow,_hboundary⟩ := growing_plus_nine_balance 7 1 b z w
      (by decide) hb hz hw hy he hy2
    have hy' : SevenColumn.carry (9+9*z) w = z := by simpa only [h1] using hy2
    have he' : 6 = lowDigit c z + lowDigit (9+9*z) w := by
      rw [hlow,h1] at hv2
      simpa only [haone,Nat.mul_one] using hv2
    have hbound := growing_output_bounds 9 z 6 c w hz hw hy' he'
    omega

theorem actual_seven_eleven_plus_five_impossible
    (t L a : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,11+5*a,16-10*a]) : False := by
  have ht := actual_width_five_three t L d hL hd
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11+5*a at h1
  obtain ⟨e,K,he,_hwidth,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L d ht (by omega) hd h0 (by omega)
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hK : ([11+5*a,16-10*a] : List Nat).length+1 ≤ K := by change 3 ≤ K; omega
  have hz := short_forward_nongrowing 7 [11+5*a,16-10*a] (by decide) (by decide)
    (seven_eleven_plus_five_growing_impossible a ha) q K hadm hK hip
  omega

theorem fifteen_three_plus_fourteen_nongrowing_source
    (a : Nat) (ha : a < 2) (s : List Nat)
    (h : NoOverflow [15,3+9*a,14] s 0 0) :
    s = [7,11+5*a,16-10*a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 15 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique (3+9*a) a1 0 1 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11+5*a := by omega
  have hport1 : z1 = 1-a := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 14 a2 1 (1-a) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16-10*a := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_fifteen_three_plus_fourteen_impossible
    (t L a : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [15,3+9*a,14]) : False := by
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
  have hno := nongrowing_prefix q K 3 [15,3+9*a,14] hadm (by omega) ho hip
  have hsource := fifteen_three_plus_fourteen_nongrowing_source a ha _ hno
  exact actual_seven_eleven_plus_five_impossible (t-1) K a e
    (by omega) ha he hsource

theorem six_nine_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,9,8] s 0 0) :
    s = [3,4,14] := by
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
  obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 14 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_six_nine_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,9,8]) :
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
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hwidth
      have hno := nongrowing_prefix q K 3 [6,9,8] ha (by omega) hz hip
      have hsource := six_nine_eight_nongrowing_source _ hno
      exact False.elim (actual_three_four_high_impossible (t-1) K 14 e
        (by omega) (by decide) he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho⟩

theorem six_nine_eight_four_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [6,9,8,4]) :
    ∃ a, a < 2 ∧ wordPrefix q 4 = [15,3+9*a,14,9] ∧
      FiveTwelveGrowingPorts q K a 1 0 0 ∧
      DecimalDigits.carry q 4 = 1 := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 6 9 8 4
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 15 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  have hab : a < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    change DecimalDigits.carry q (K-1) < 2
    omega
  have hbb : b < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    change DecimalDigits.carry q (K-2) < 2
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 8 at he2
  change nextColumns q K 3 = 4 at he3
  have hi1 : K-1+1 = K := by omega
  have hi2 : K-2+1 = K-1 := by omega
  have hi3 : K-3+1 = K-2 := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by rw [hi1]; exact ho
  have hu2 : DecimalDigits.carry q (K-2+1) = a := by rw [hi2]
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 6 3 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hu1 he1
  change q 1 = 3+9*a at h1
  change DecimalDigits.carry q 2 = a at hc2
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 3 5 a ha
    (by decide) (by omega) ho (by decide) (by decide) hab h1 hc2 hu2 he2
  change q 2 = 5+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  have hout : nextColumns q K 3 = 5-1 := by simpa using he3
  obtain ⟨hbone,hczero,h3,hc4,hnzero⟩ :=
    growing_actual_minus_one_balance q K 3 5 b ha
      (by decide) (by omega) ho (by decide) hbb h2 hc3 hu3 hout
  change c = 0 at hczero
  have hi34 : K-1-3 = K-4 := by omega
  rw [hi34] at hnzero
  have hc3one : DecimalDigits.carry q 3 = 1 := by omega
  have h2fixed : q 2 = 14 := by omega
  have hreverse1 : DecimalDigits.carry q (K-2) = 1 := hbone
  have hreverse0 : DecimalDigits.carry q (K-3) = 0 := hczero
  have hports : FiveTwelveGrowingPorts q K a 1 0 0 := by
    refine ⟨hab,by decide,by decide,by decide,rfl,
      hreverse1.symm,hreverse0.symm,hnzero.symm,hc1,hc2,hc3one,?_,?_⟩
    · rw [h2fixed]
      decide
    · rw [h3]
      decide
  have hsource : wordPrefix q 4 = [15,3+9*a,14,9] := by
    rw [prefix_four,h0,h1,h2fixed,h3]
  exact ⟨a,hab,hsource,hports,hc4⟩

theorem actual_six_nine_eight_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,8,4]) : False := by
  have hshort := first_three_of_four (columnSum d L) 6 9 8 4 hp
  obtain ⟨e,K,he,hKL,_hwidth,hcols,ho⟩ :=
    actual_six_nine_eight_growing_predecessor t L d (by omega) hd hshort
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨a,hab,hsource,_hports,_hc4⟩ :=
    six_nine_eight_four_growing_source q K ha (by omega) ho hip
  have hs := first_three_of_four q 15 (3+9*a) 14 9 hsource
  exact actual_fifteen_three_plus_fourteen_impossible (t-1) K a e
    (by omega) hab he hs

theorem twelve_eighteen_sixteen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [12,18,16,9] s 0 0) :
    s = [6,9,8,4] := by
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
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hport3,_hlow3⟩ := nine_zero_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_twelve_eighteen_sixteen_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,16,9]) : False := by
  have hadm : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hL6 : 6 ≤ L := by
    by_cases h5 : L = 5
    · have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
      change columnSum d L 1 = 18 at h1
      change columnSum d L 3 = 9 at h3
      have hreflect := hadm.2.2.2.1 1 (by omega)
      have heq : columnSum d L 1 = columnSum d L 3 := by
        simpa only [h5] using hreflect
      omega
    · omega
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
  have hno := nongrowing_prefix q K 4 [12,18,16,9] ha (by omega) ho hip
  have hsource := twelve_eighteen_sixteen_nine_nongrowing_source _ hno
  exact actual_six_nine_eight_four_impossible (t-1) K e (by omega) he hsource

theorem actual_three_ten_plus_boundary
    (t K p z r a b c n : Nat) (d : Nat → Nat)
    (hK : 5 ≤ K) (hd : Canonical (orbit 196 t) d K)
    (hcases : ThreeTenPlusGrowingCases (columnSum d K) p z r a b c n) :
    p = 1 → z = 1 ∨ r = 1 := by
  rcases hcases with ⟨hpzero,_hsource,_hc4⟩ |
    ⟨_hpone,_hzzero,_hrzero,_haone,_hbone,_hczero,_hnzero,hsource,_hc4⟩ |
    ⟨_hpone,_hzzero,hrone,_haone,_hsource,_hc4⟩ |
    ⟨_hpone,hzone,_haone,_hbone,_hsource,_hc4⟩
  · intro hpone
    omega
  · exact False.elim (actual_twelve_eighteen_sixteen_nine_impossible t K d hK hd hsource)
  · intro _hpone
    exact Or.inr hrone
  · intro _hpone
    exact Or.inl hzone

#print axioms three_four_high_growing_impossible
#print axioms actual_three_four_high_impossible
#print axioms seven_eleven_plus_five_growing_impossible
#print axioms actual_seven_eleven_plus_five_impossible
#print axioms fifteen_three_plus_fourteen_nongrowing_source
#print axioms actual_fifteen_three_plus_fourteen_impossible
#print axioms six_nine_eight_nongrowing_source
#print axioms actual_six_nine_eight_growing_predecessor
#print axioms six_nine_eight_four_growing_source
#print axioms actual_six_nine_eight_four_impossible
#print axioms twelve_eighteen_sixteen_nine_nongrowing_source
#print axioms actual_twelve_eighteen_sixteen_nine_impossible
#print axioms actual_three_ten_plus_boundary

end Actual196TwoFourteenOuterAncestry
