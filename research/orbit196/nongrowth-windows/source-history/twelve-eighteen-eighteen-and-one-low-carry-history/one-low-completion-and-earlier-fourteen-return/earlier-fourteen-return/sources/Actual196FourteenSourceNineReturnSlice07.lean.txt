import P196.Actual196FourteenSourceNineReturnSlice06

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

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_ten_seven_zero_family_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_ten_seven_zero_family_impossible
    (t L p u v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hpbit : p < 2) (hubit : u < 2) (hvbit : v < 2)
    (hup : u ≤ p) (huv : u ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,7+9*p,9*u,9+9*v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 4 [10,7+9*p,9*u,9+9*v]
      hadm (by omega) ho hip
    rcases ten_seven_zero_family_nongrowing_source p u v hpbit hubit hvbit
      hup huv _ hno with hleft | hright
    · obtain ⟨_hpzero,_huzero,a,hs⟩ := hleft
      have hthree := first_three_of_four q 5 3 10 a hs
      exact actual_five_three_ten_impossible (t-1) K e (by omega) he hthree
    · obtain ⟨_hpone,_huzero,a,hs⟩ := hright
      have hthree := first_three_of_four q 5 8 0 a hs
      exact actual_five_eight_zero_impossible (t-1) K e (by omega) he hthree
  · have hc := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hfirst,htail⟩ := growing_prefix_frame 10 [7+9*p,9*u,9+9*v]
      q K hadm (by change 4 ≤ K; omega) ho1 hip
    have htail' : OverflowTail [7+9*p,9*u,9+9*v] (segment q 1 3) 9 0 1 := by
      simpa [overflowFirst,SevenColumn.carry] using htail
    exact ten_seven_zero_family_growing_impossible p u v hup _ htail'

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.actual_one_eight_seven_nine_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem actual_one_eight_seven_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,9]) : False := by
  have hLsix := one_eight_seven_nine_width_six (columnSum d L) L
    (canonical_admissible _ _ _ hd) hL hp
  obtain ⟨e,K,he,hKL,_hK,_hwidth,_hcols,p,u,v,_n,hports⟩ :=
    actual_one_eight_seven_nine_growing_history t L d (by omega) hd hp
  obtain ⟨hpbit,hubit,hvbit,_hnbit,⟨hup,huv⟩,_hindices,_hlower,
    _hreverse,hprefix⟩ := hports
  exact actual_ten_seven_zero_family_impossible (t-1) K p u v e
    (by omega) hpbit hubit hvbit hup huv he hprefix

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.two_sixteen_fifteen_restricted_history_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem two_sixteen_fifteen_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (history : TwoSixteenFifteenRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,e,K,he,hKL,_hwidth,_hcols,_ho,hprefix⟩ := history
  exact actual_one_eight_seven_nine_impossible (t-1) K e (by omega) he hprefix

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.five_thirteen_twelve_plus_restricted_history_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem five_thirteen_twelve_plus_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (history : FiveThirteenTwelvePlusRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,e,K,_he,hKL,_hwidth,_hcols,_ho,_hprefix,hmore⟩ := history
  exact two_sixteen_fifteen_restricted_history_impossible (t-1) K z r e
    (by omega) hmore

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.eleven_seven_five_plus_restricted_history_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem eleven_seven_five_plus_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat)
    (history : ElevenSevenFivePlusRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,_hp,hL,e,K,_he,hKL,_hwidth,_hcols,_ho,_hprefix,hmore⟩ := history
  exact five_thirteen_twelve_plus_restricted_history_impossible (t-1) K z r e
    (by omega) hmore

-- Existing declaration: P196.Actual196AOneElevenSevenContinuation.two_nine_one_restricted_history_impossible
-- Source 27e202409461eb5f95871d3932fabc7fd299e690.
theorem two_nine_one_restricted_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineOneRestrictedHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hK,_hwidth,_hcols,_ho,z,r,_n,
    _hports,_hprefix,_hcases,_hzeroWidth,_hcenter,hmore⟩ := history
  exact eleven_seven_five_plus_restricted_history_impossible (t-1) K z r e hmore

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.eleven_seven_five_plus_nongrowing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem eleven_seven_five_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2)
    (s : List Nat) (h : NoOverflow [11,7,5+9*z,2+9*r] s 0 0) :
    s = [5,13,12+4*z,10*z+5*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (5+9*z) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 12+4*z := by omega
  have hz2' : z2 = z := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (2+9*r) a3 1 z z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 10*z+5*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.five_thirteen_twelve_plus_growing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem five_thirteen_twelve_plus_growing_source
    (q : Nat → Nat) (K z r : Nat) (hadm : Admissible K q)
    (hK : 4 ≤ K) (hzbit : z < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,13,12+4*z,10*z+5*r]) :
    ∃ p u, p < 2 ∧ u < 2 ∧
      wordPrefix q 3 = [14,8+9*p,4+4*z+9*u] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 13 (12+4*z) (10*z+5*r)
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let u := DecimalDigits.carry q (K-2)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hubit : u < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [u]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change nextColumns q K 1 = 13 at he1
  change nextColumns q K 2 = 12+4*z at he2
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 8 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 8+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  have he2' : nextColumns q K 2 = 8+(4+4*z) := by omega
  obtain ⟨h2,_hc3⟩ := growing_actual_interior_balance q K 2 8 (4+4*z) p hadm
    (by decide) (by omega) ho (by omega) (by omega) hpbit h1 hc2 hupper2 he2'
  change q 2 = 4+4*z+9*u at h2
  refine ⟨p,u,hpbit,hubit,?_⟩
  rw [prefix_three,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.fourteen_eight_middle_nongrowing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem fourteen_eight_middle_nongrowing_source
    (b p z : Nat) (hb4 : 4 ≤ b) (hb8 : b ≤ 8)
    (hpbit : p < 2) (hzbit : z < 2)
    (s : List Nat) (h : NoOverflow [14,8+9*p,b+9*z] s 0 0) :
    s = [7,4+4*p,10*p+(b+9*z)/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (8+9*p) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 4+4*p := by omega
  have hz1' : z1 = p := by omega
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (b+9*z) a2 0 p z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10*p+(b+9*z)/2 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.seven_four_small_nongrowing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem seven_four_small_nongrowing_source
    (v : Nat) (hvlow : 2 ≤ v) (hvhigh : v ≤ 8)
    (s : List Nat) (h : NoOverflow [7,4,v] s 0 0) :
    s = [3,12,(v-1)/2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique v a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = (v-1)/2 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_seven_four_small_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_seven_four_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hvlow : 2 ≤ v) (hvhigh : v ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,v]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 7 [4,v] (by decide) (by decide)
    (seven_four_growing_impossible v) q K hadm
    (by change 3 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [7,4,v] hadm hK ho hip
  have hsource := seven_four_small_nongrowing_source v hvlow hvhigh _ hno
  exact actual_three_twelve_small_impossible (t-1) K ((v-1)/2) e
    (by omega) (by omega) he hsource

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_fourteen_eight_middle_impossible
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_fourteen_eight_middle_impossible
    (t L b p z : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb4 : 4 ≤ b) (hb8 : b ≤ 8) (hpbit : p < 2) (hzbit : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,8+9*p,b+9*z]) : False := by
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
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 14 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [14,8+9*p,b+9*z] hadm (by omega) ho hip
  have hsource := fourteen_eight_middle_nongrowing_source b p z hb4 hb8 hpbit hzbit _ hno
  by_cases hpzero : p = 0
  · have hs : wordPrefix q 3 = [7,4,(b+9*z)/2] := by
      simpa only [hpzero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hsource
    exact actual_seven_four_small_impossible (t-1) K ((b+9*z)/2) e
      (by omega) (by omega) (by omega) he hs
  · have hpone : p = 1 := by omega
    have hs : wordPrefix q 3 = [7,8,10+(b+9*z)/2] := by
      simpa only [hpone,Nat.mul_one] using hsource
    exact actual_seven_eight_large_impossible (t-1) K (10+(b+9*z)/2) e
      (by omega) (by omega) he hs

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.five_thirteen_twelve_plus_nongrowing_source
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem five_thirteen_twelve_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2)
    (s : List Nat) (h : NoOverflow [5,13,12+4*z,10*z+5*r] s 0 0) :
    s = [2,16,15+2*z,9+5*z+3*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (12+4*z) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 15+2*z := by omega
  have hz2' : z2 = 1 := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 9+5*z+3*r := by
    have hzc : z = 0 ∨ z = 1 := by omega
    have hrc : r = 0 ∨ r = 1 := by omega
    rcases hzc with rfl | rfl <;> rcases hrc with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

-- Existing declaration: P196.Actual196AOneElevenSevenRestriction.actual_five_thirteen_twelve_plus_nongrowing_predecessor
-- Source 0b58aedb4ae92dd8a54f6c6f228a78098199cfeb.
theorem actual_five_thirteen_twelve_plus_nongrowing_predecessor
    (t L z r : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,12+4*z,10*z+5*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,16,15+2*z,9+5*z+3*r] := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · exact hz
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨p,u,hpbit,hubit,hsource⟩ :=
        five_thirteen_twelve_plus_growing_source q K z r hadm (by omega) hzbit hone hip
      exact False.elim (actual_fourteen_eight_middle_impossible
        (t-1) K (4+4*z) p u e hK (by omega) (by omega) hpbit hubit he hsource)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [5,13,12+4*z,10*z+5*r] hadm (by omega) ho hip
  have hsource := five_thirteen_twelve_plus_nongrowing_source z r hzbit hrbit _ hno
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource⟩

end Actual196FourteenSourceNineReturnSlice
