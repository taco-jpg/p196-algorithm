import P196.Actual196FourteenSourceNineReturnSlice05

/-!
Dependency-ordered defining slice of existing source-nine obstruction proofs.
Every copied declaration is attributed below and in the complete slice ledger.
Public visibility permits cross-file reuse only. These reused proofs are not
new discoveries. Native strict/replay/imported-endpoint checks remain pending.
-/
namespace Actual196FourteenSourceNineReturnSlice

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.ten_seven_zero_family_nongrowing_source
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem ten_seven_zero_family_nongrowing_source
    (p u v : Nat) (hp : p < 2) (hu : u < 2) (hv : v < 2)
    (hup : u ≤ p) (huv : u ≤ v) (s : List Nat)
    (h : NoOverflow [10,7+9*p,9*u,9+9*v] s 0 0) :
    (p = 0 ∧ u = 0 ∧ ∃ a, s = [5,3,10,a]) ∨
    (p = 1 ∧ u = 0 ∧ ∃ a, s = [5,8,0,a]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (7+9*p) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  by_cases hpzero : p = 0
  · have huzero : u = 0 := by omega
    have h1 : a1 = 3 := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using heq1
    have hz1' : z1 = 1 := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hport1
    rw [hlow1,hz1',huzero] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have hsum := Nat.mod_add_div a2 10
    have hreverse := Nat.mod_add_div (a2+z2) 10
    have h2 : a2 = 10 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
        Nat.mul_zero] at hy2 hv2
      omega
    obtain ⟨a3,_z3,_s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
    cases tail3
    left
    refine ⟨hpzero,huzero,a3,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2]
  · have hpone : p = 1 := by omega
    have h1 : a1 = 8 := by simpa only [hpone,Nat.mul_one] using heq1
    have hz1' : z1 = 0 := by simpa only [hpone,Nat.mul_one] using hport1
    rw [hlow1,hz1'] at tail1
    by_cases huzero : u = 0
    · rw [huzero] at tail1
      obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      have hsum := Nat.mod_add_div a2 10
      have hreverse := Nat.mod_add_div (a2+z2) 10
      have h2 : a2 = 0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
          Nat.mul_zero] at hy2 hv2
        omega
      obtain ⟨a3,_z3,_s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
      cases tail3
      right
      refine ⟨hpone,huzero,a3,?_⟩
      rw [hs0,hs1,hs2,hs3,h0,h1,h2]
    · have huone : u = 1 := by omega
      have hvone : v = 1 := by omega
      rw [huone,hvone] at tail1
      obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      have hsum := Nat.mod_add_div a2 10
      have hreverse := Nat.mod_add_div (a2+z2) 10
      have h2 : a2 = 4 ∧ z2 = 1 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
          Nat.mul_one] at hy2 hv2
        constructor <;> omega
      have hlow2 : SevenColumn.carry a2 0 = 0 := by rw [h2.1]; rfl
      rw [hlow2,h2.2] at tail2
      obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
      exact False.elim (nongrowing_eighteen_upper_one_impossible a3 z3 ha3 hz3 hy3 hv3)

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.five_three_ten_growing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem five_three_ten_growing_impossible
    (s : List Nat) (h : OverflowTail [3,10] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.five_three_ten_nongrowing_source
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem five_three_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,3,10] s 0 0) :
    s = [2,11,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 10 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 14 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.two_eleven_fourteen_nongrowing_source
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem two_eleven_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,11,14] s 0 0) :
    s = [1,5,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 11 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 14 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.one_five_seventeen_growing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem one_five_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [5,17] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 4 z1 17 a2 z2 hz1 hz2 hy2 hv2
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_one_five_seventeen_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_one_five_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,5,17]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [5,17] (by decide) (by decide)
    one_five_seventeen_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.two_eleven_fourteen_growing_second
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem two_eleven_fourteen_growing_second
    (s : List Nat) (h : OverflowTail [11,14] s 11 1 1) :
    s.headD 0 = 18 := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  have hsum := Nat.mod_add_div (a1+1) 10
  have hreverse := Nat.mod_add_div (a1+r1) 10
  have heq : a1 = 18 := by
    have hzCases : z1 = 0 ∨ z1 = 1 := by omega
    rcases hzCases with hz0 | hzone
    · rw [hz0] at hv1
      change 11 = (a1+1)%10+1 at hv1
      omega
    · rw [hzone] at hv1 hrev1
      change 11 = (a1+1)%10+2 at hv1
      change (a1+r1)/10 = 1 at hrev1
      omega
  rw [hs1]
  change a1 = 18
  exact heq

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.eleven_eighteen_nongrowing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem eleven_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [11,18] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  exact nongrowing_eighteen_upper_one_impossible a1 z1 ha1 hz1 hy1 hv1

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_eleven_eighteen_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_eleven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,18]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 11 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hno := nongrowing_prefix q K 2 [11,18] hadm (by omega) ho hip
  exact eleven_eighteen_nongrowing_impossible _ hno

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_two_eleven_fourteen_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_two_eleven_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,11,14]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 3 [2,11,14] hadm (by omega) ho hip
    have hs := two_eleven_fourteen_nongrowing_source _ hno
    exact actual_one_five_seventeen_impossible (t-1) K e (by omega) he hs
  · have hc := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨hfirst,htail⟩ := growing_prefix_frame 2 [11,14] q K hadm
      (by change 3 ≤ K; omega) ho1 hip
    have h0 : q 0 = 11 := by simpa [overflowFirst] using hfirst
    have htail' : OverflowTail [11,14] (segment q 1 2) 11 1 1 := by
      simpa [overflowFirst,SevenColumn.carry] using htail
    have h1 := two_eleven_fourteen_growing_second _ htail'
    change q 1 = 18 at h1
    have hs : wordPrefix q 2 = [11,18] := by rw [prefix_two,h0,h1]
    exact actual_eleven_eighteen_impossible (t-1) K e (by omega) he hs

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_five_three_ten_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_five_three_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,3,10]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [3,10] (by decide) (by decide)
    five_three_ten_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [5,3,10] hadm (by omega) ho hip
  have hs := five_three_ten_nongrowing_source _ hno
  exact actual_two_eleven_fourteen_impossible (t-1) K e (by omega) he hs

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.five_eight_zero_growing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem five_eight_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [8,0] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 3 z1 0 a2 z2 hz1 hz2 hy2 hv2
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.five_eight_zero_nongrowing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem five_eight_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [5,8,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hlow := Nat.mod_add_div (a2+1) 10
  have hhigh := Nat.mod_add_div (a2+z2) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_five_eight_zero_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_five_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,8,0]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [8,0] (by decide) (by decide)
    five_eight_zero_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  have hno := nongrowing_prefix q K 3 [5,8,0] hadm (by omega) ho hip
  exact five_eight_zero_nongrowing_impossible _ hno

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.ten_seven_zero_family_growing_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem ten_seven_zero_family_growing_impossible
    (p u v : Nat) (hup : u ≤ p) (s : List Nat)
    (h : OverflowTail [7+9*p,9*u,9+9*v] s 9 0 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  have hz1' : z1 = 1 := by
    simp only [SevenColumn.carry] at hy1
    omega
  have hpzero : p = 0 := by
    rw [hz1'] at hv1
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hv1
    omega
  have huzero : u = 0 := by omega
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  have hsum := Nat.mod_add_div a1 10
  have hreverse := Nat.mod_add_div (a1+r1) 10
  have h1 : a1 = 17 := by
    rw [hz1',hpzero] at hv1
    rw [hz1'] at hrev1
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
      Nat.mul_zero] at hv1 hrev1
    omega
  have hlow1 : SevenColumn.carry a1 0 = 1 := by rw [h1]; rfl
  rw [hlow1,h1,hz1',huzero] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
  simp only [SevenColumn.lowDigit,Nat.mul_zero] at hv2
  omega

end Actual196FourteenSourceNineReturnSlice
