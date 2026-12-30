import P196.Actual196FourteenSourceNineReturnSlice07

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

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.two_sixteen_fifteen_plus_nongrowing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem two_sixteen_fifteen_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2) (s : List Nat)
    (h : NoOverflow [2,16,15+2*z,9+5*z+3*r] s 0 0) :
    ∃ v, s = [1,8,7+z,v] ∧
      ((z = 0 ∧ r = 0 ∧ (v = 9 ∨ v = 14)) ∨
       (z = 0 ∧ r = 1 ∧ v = 16) ∨
       (z = 1 ∧ v = 17+r)) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 8 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (15+2*z) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7+z := by omega
  have hz2' : z2 = 1 := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases :
      (z = 0 ∧ r = 0 ∧ (a3 = 9 ∨ a3 = 14)) ∨
      (z = 0 ∧ r = 1 ∧ a3 = 16) ∨
      (z = 1 ∧ a3 = 17+r) := by
    have hzc : z = 0 ∨ z = 1 := by omega
    have hrc : r = 0 ∨ r = 1 := by omega
    rcases hzc with rfl | rfl <;> rcases hrc with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  cases tail3
  refine ⟨a3,?_,hcases⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.one_eight_seven_large_growing_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem one_eight_seven_large_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (tail0 : OverflowTail [8,7,v] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,_horder⟩ := growing_equal_balance 7 z1 a2 z2 r2
    hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 0 z2 v a3 z3 hz2 hz3
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3)
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_one_eight_seven_large_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_one_eight_seven_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hvlarge : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 7 v
    (by decide) (by decide) q K hadm (by omega) ho hip
  exact one_eight_seven_large_growing_impossible v hvlarge _ htail

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.one_eight_eight_large_growing_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem one_eight_eight_large_growing_impossible
    (v : Nat) (hvlarge : 12 ≤ v) (s : List Nat)
    (tail0 : OverflowTail [8,8,v] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 1 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 1 z2 v a3 z3 hz2 hz3 hy3 hv3
  omega

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_one_eight_eight_large_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_one_eight_eight_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hvlarge : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,8,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 8 v
    (by decide) (by decide) q K hadm (by omega) ho hip
  exact one_eight_eight_large_growing_impossible v hvlarge _ htail

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_two_sixteen_fifteen_plus_restricted_history
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_two_sixteen_fifteen_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,16,15+2*z,9+5*z+3*r]) :
    TwoSixteenFifteenRestrictedHistory t L z r d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 16 at h1
  have hdead : ∀ s, OverflowTail [16,15+2*z,9+5*z+3*r] s 11 1 1 → False := by
    intro s htail
    obtain ⟨a,k,_s,_heq,_ha,hk,_hy,hv,_tail⟩ := overflow_uncons htail
    simp only [SevenColumn.lowDigit] at hv
    omega
  have ho := short_forward_nongrowing 2 [16,15+2*z,9+5*z+3*r]
    (by decide) (by decide) hdead q K hadm (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,16,15+2*z,9+5*z+3*r] hadm hK ho hip
  obtain ⟨v,hsource,hcases⟩ := two_sixteen_fifteen_plus_nongrowing_source z r hzbit hrbit _ hno
  rcases hcases with hzero | hone | htwo
  · obtain ⟨hz,hr,hv⟩ := hzero
    rcases hv with hv9 | hv14
    · have hs : wordPrefix q 4 = [1,8,7,9] := by
        simpa only [hz,Nat.add_zero,hv9] using hsource
      exact ⟨hz,hr,e,K,he,hKL,hwidth,hcols,ho,hs⟩
    · have hs : wordPrefix q 4 = [1,8,7,14] := by
        simpa only [hz,Nat.add_zero,hv14] using hsource
      exact False.elim (actual_one_eight_seven_large_impossible
        (t-1) K 14 e (by omega) (by decide) he hs)
  · obtain ⟨hz,_hr,hv16⟩ := hone
    have hs : wordPrefix q 4 = [1,8,7,16] := by
      simpa only [hz,Nat.add_zero,hv16] using hsource
    exact False.elim (actual_one_eight_seven_large_impossible
      (t-1) K 16 e (by omega) (by decide) he hs)
  · obtain ⟨hz,hv⟩ := htwo
    have hs : wordPrefix q 4 = [1,8,8,17+r] := by
      simpa only [hz,hv] using hsource
    exact False.elim (actual_one_eight_eight_large_impossible
      (t-1) K (17+r) e (by omega) (by omega) he hs)

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_five_thirteen_twelve_plus_restricted_history
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_five_thirteen_twelve_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,12+4*z,10*z+5*r]) :
    FiveThirteenTwelvePlusRestrictedHistory t L z r d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource⟩ :=
    actual_five_thirteen_twelve_plus_nongrowing_predecessor t L z r d hL hzbit hrbit hd hp
  have hmore := actual_two_sixteen_fifteen_plus_restricted_history
    (t-1) K z r e (by omega) hzbit hrbit he hsource
  exact ⟨hmore.1,hmore.2.1,e,K,he,hKL,hwidth,hcols,ho,hsource,hmore⟩

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_eleven_seven_five_plus_restricted_history
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_eleven_seven_five_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,7,5+9*z,2+9*r]) :
    ElevenSevenFivePlusRestrictedHistory t L z r d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 11 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [11,7,5+9*z,2+9*r] hadm (by omega) ho hip
  have hsource := eleven_seven_five_plus_nongrowing_source z r hzbit hrbit _ hno
  have hmore := actual_five_thirteen_twelve_plus_restricted_history
    (t-1) K z r e (by omega) hzbit hrbit he hsource
  exact ⟨hmore.1,hmore.2.1,hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hmore⟩

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.refine_two_nine_one_same_history
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem refine_two_nine_one_same_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L 1 d) :
    TwoNineOneRestrictedHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter⟩ := history
  have hp1 : wordPrefix (columnSum d L) 4 = [2,9,12,7] := by
    simpa only [Nat.mul_one] using hp
  have hprefix4 : wordPrefix (columnSum e K) 4 = [11,7,5+9*z,2+9*r] := by
    rcases hcases with hzero | hone
    · have hbad : (1 : Nat) = 0 := hzero.1
      omega
    · simpa only [Nat.mul_zero,Nat.add_zero] using hone.2.1
  have hmore := actual_eleven_seven_five_plus_restricted_history
    (t-1) K z r e hK hports.2.1 hports.2.2.1 he hprefix4
  exact ⟨hp1,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter,hmore⟩

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_two_nine_twelve_seven_restricted_history
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_two_nine_twelve_seven_restricted_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,12,7]) :
    TwoNineOneRestrictedHistory t L d := by
  have hp1 : wordPrefix (columnSum d L) 4 = [2,9,10+2*1,2+5*1] := by
    simpa only [Nat.mul_one] using hp
  exact refine_two_nine_one_same_history t L d
    (actual_two_nine_shape_growing_history t L 1 d hL (by decide) hd hp1)

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_two_nine_twelve_seven_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_two_nine_twelve_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,12,7]) : False := by
  exact two_nine_one_restricted_history_impossible t L d
    (actual_two_nine_twelve_seven_restricted_history t L d hL hd hp)

#print axioms actual_two_nine_ten_two_impossible
#print axioms actual_two_nine_twelve_seven_impossible

end Actual196FourteenSourceNineReturnSlice
