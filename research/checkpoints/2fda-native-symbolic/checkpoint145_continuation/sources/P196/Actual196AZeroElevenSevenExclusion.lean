import P196.Actual196AZeroElevenSevenGrowingHistory

/-!
Exclude the SAME retained source-nine a=0 ancestry.
The supplied J=[5,13,15,14] has a genuine growing source
Q=[14,8+9*p,7+9*z,7+9*r]. Both possible p values are excluded
using genuine earlier canonical rows, without selecting unrelated witnesses.
Existing head-one-large and actual [7,8] growing-predecessor endpoints are reused.
The canonical-width adapter supplies all required positivity; no additional
original age hypothesis is introduced. The other source-nine a=1 arm and
the entire source-fourteen arm remain represented by the original history.
Eight private structural utilities are exact attributed copies from R22.
This source and its inherited unexecuted dependencies remain strict pending.
-/
namespace Actual196AZeroElevenSevenExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch (forward_head_gt_ten_nongrowing)
open Actual196SevenHighIncomingGrowth (actual_one_large_impossible)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingSecondPort (actual_seven_eight_growing_predecessor)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources (TwoNineActualGrowingHistory FiveNineRetainedGrowingCases)
open Actual196AZeroElevenSevenGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

private theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

private theorem first_three_of_four
    (q : Nat → Nat) (a b c v : Nat)
    (hp : wordPrefix q 4 = [a,b,c,v]) :
    wordPrefix q 3 = [a,b,c] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  rw [prefix_three,h0,h1,h2]

private theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hlow : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)

/-- The same next reverse port forces source eighteen and a third output at least eight. -/
theorem three_twelve_growing_third_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [12,v] s 12 1 1) :
    8 ≤ v := by
  obtain ⟨a,z,_s1,_hs,ha,hz,_hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hsource : a = 18 := by
    have hsplit := Nat.mod_add_div (a+1) 10
    have hreverse := Nat.mod_add_div (a+w) 10
    simp only [SevenColumn.carry] at hy2
    simp only [SevenColumn.lowDigit] at hv
    omega
  rw [hsource] at hv2
  change v = (b+1)%10 + (18+w)%10 at hv2
  omega

/-- Only the first two inverse columns are fixed; the third source remains genuine. -/
theorem three_twelve_nongrowing_prefix
    (v : Nat) (s : List Nat) (h : NoOverflow [3,12,v] s 0 0) :
    ∃ u, s = [1,16,u] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  obtain ⟨a2,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨a2,by rw [hs0,hs1,hs2,h0,h1]⟩

/-- Width supplies positivity on every actual row used in this obstruction. -/
theorem actual_three_twelve_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : v < 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,12,v]) : False := by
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
  have hdead : ∀ s, OverflowTail [12,v] s 12 1 1 → False := by
    intro s h
    have hb := three_twelve_growing_third_lower v s h
    omega
  have ho := short_forward_nongrowing 3 [12,v] (by decide) (by decide)
    hdead q K hadm (by change 3 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [3,12,v] hadm hK ho hip
  obtain ⟨u,hsource⟩ := three_twelve_nongrowing_prefix v _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change q 0 = 1 at h0
  change q 1 = 16 at h1
  have hprev := actual_width_four_positive (t-1) K e (by omega) he
  exact actual_one_large_impossible (t-1) K e hprev (by omega) he h0 (by omega)

/-- The first emitted four is below the head-seven growing lower bound. -/
theorem seven_four_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [4,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 4 a z (by decide) hz hy hv
  omega

theorem seven_four_three_plus_nongrowing_source
    (z : Nat) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [7,4,3+5*z] s 0 0) :
    s = [3,12,1+2*z] := by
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
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (3+5*z) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1+2*z := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_seven_four_three_plus_impossible
    (t L z : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,3+5*z]) : False := by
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
  have ho := short_forward_nongrowing 7 [4,3+5*z] (by decide) (by decide)
    (seven_four_growing_impossible (3+5*z)) q K hadm
    (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [7,4,3+5*z] hadm (by omega) ho hip
  have hsource := seven_four_three_plus_nongrowing_source z hz _ hno
  exact actual_three_twelve_small_impossible (t-1) K (1+2*z) e
    (by omega) (by omega) he hsource

/-- The same next reverse carry gives base one, so the third output is at most eleven. -/
theorem seven_eight_large_growing_impossible
    (v : Nat) (hvlarge : 12 ≤ v) (s : List Nat)
    (h : OverflowTail [8,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 7 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hb := growing_output_bounds 1 z v b w hz hw hy2 hv2
  omega

/-- Reuse the existing genuine [7,8] growing predecessor instead of repeating its inverse proof. -/
theorem actual_seven_eight_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hvlarge : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,8,v]) : False := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 8 at h1
  obtain ⟨e,K,he,hwidth,hcols,ho,hKL⟩ :=
    actual_seven_eight_growing_predecessor t L d hL hd h0 h1
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q K = 1 at ho
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 7 [8,v] (by decide) (by decide)
    (seven_eight_large_growing_impossible v hvlarge) q K hadm
    (by change 3 ≤ K; omega) hip
  omega

theorem fourteen_eight_seven_nongrowing_source
    (p z : Nat) (hp : p < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [14,8+9*p,7+9*z] s 0 0) :
    s = [7,4+4*p,3+5*z+10*p] := by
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
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (7+9*z) a2 0 p z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3+5*z+10*p := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Both p values are excluded on the same actual nongrowing predecessor. -/
theorem actual_fourteen_eight_seven_impossible
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,8+9*p,7+9*z,7+9*r]) : False := by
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
  have hshort := first_three_of_four (columnSum d L) 14 (8+9*p) (7+9*z) (7+9*r) hp
  have hip := (image_three q K L d (by omega) hcols).trans hshort
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 14 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [14,8+9*p,7+9*z] hadm (by omega) ho hip
  have hsource := fourteen_eight_seven_nongrowing_source p z hpbit hzbit _ hno
  by_cases hpzero : p = 0
  · have hs : wordPrefix q 3 = [7,4,3+5*z] := by
      simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hsource
    exact actual_seven_four_three_plus_impossible (t-1) K z e
      (by omega) hzbit he hs
  · have hpone : p = 1 := by omega
    have hs : wordPrefix q 3 = [7,8,13+5*z] := by
      simpa only [hpone,Nat.mul_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hsource
    exact actual_seven_eight_large_impossible (t-1) K (13+5*z) e
      (by omega) (by omega) he hs

/-- The complete supplied J history contains the same impossible Q, with every terminal bit retained. -/
theorem five_thirteen_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : FiveThirteenFifteenFourteenGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,he,_hKL,hK,_hwidth,_hcols,_ho,
    p,z,r,_n,hports,_hc4,hsource,_hcenter⟩ := history
  exact actual_fourteen_eight_seven_impossible (t-1) K p z r e
    (by omega) hports.1 hports.2.1 he hsource

theorem actual_five_thirteen_fifteen_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,15,14]) : False := by
  exact five_thirteen_growing_history_impossible t L d
    (actual_five_thirteen_fifteen_fourteen_growing_history t L d hL hd hp)

theorem eleven_seven_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenSevenTwelveNineGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hwidth,_hcols,_ho,_hsource,hJ⟩ := history
  exact five_thirteen_growing_history_impossible (t-1) K e hJ

theorem actual_eleven_seven_twelve_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,7,12,9]) : False := by
  exact eleven_seven_growing_history_impossible t L d
    (actual_eleven_seven_twelve_nine_growing_history t L d hL hd hp)

theorem two_nine_zero_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hK,_hwidth,_hcols,_ho,
    _z,_r,_n,_hports,_hsource,_hcases,hH⟩ := history
  exact eleven_seven_growing_history_impossible (t-1) K e hH

theorem two_nine_zero_original_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L 0 d) : False := by
  exact two_nine_zero_growing_history_impossible t L d
    (refine_two_nine_zero_same_growing_history t L d history)

theorem actual_two_nine_ten_two_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,2]) : False := by
  exact two_nine_zero_growing_history_impossible t L d
    (actual_two_nine_zero_growing_history t L d hL hd hp)

/-- The original history itself is preserved while its first bit is forced to one. -/
theorem two_nine_growing_history_first_bit_one
    (t L a : Nat) (d : Nat → Nat) (ha : a < 2)
    (history : TwoNineActualGrowingHistory t L a d) : a = 1 := by
  by_cases hazero : a = 0
  · subst a
    exact False.elim (two_nine_zero_original_history_impossible t L d history)
  · omega

def FiveNineFirstBitOneCases
    (t L d a b : Nat) (g : Nat → Nat) : Prop :=
  a = 1 ∧ FiveNineRetainedGrowingCases t L d a b g

theorem refine_five_nine_cases_first_bit_one
    (t L d a b : Nat) (g : Nat → Nat) (ha : a < 2)
    (history : FiveNineRetainedGrowingCases t L d a b g) :
    FiveNineFirstBitOneCases t L d a b g := by
  refine ⟨?_,history⟩
  rcases history with hsourceNine | hsourceFourteen
  · obtain ⟨_hpos,_hp,_hports,hmore⟩ := hsourceNine
    exact two_nine_growing_history_first_bit_one t L a g ha hmore
  · exact hsourceFourteen.1

theorem five_nine_first_bit_one_preserves_cases
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineFirstBitOneCases t L d a b g) :
    FiveNineRetainedGrowingCases t L d a b g := history.2

#print axioms three_twelve_growing_third_lower
#print axioms three_twelve_nongrowing_prefix
#print axioms actual_three_twelve_small_impossible
#print axioms seven_four_growing_impossible
#print axioms seven_four_three_plus_nongrowing_source
#print axioms actual_seven_four_three_plus_impossible
#print axioms seven_eight_large_growing_impossible
#print axioms actual_seven_eight_large_impossible
#print axioms fourteen_eight_seven_nongrowing_source
#print axioms actual_fourteen_eight_seven_impossible
#print axioms five_thirteen_growing_history_impossible
#print axioms actual_five_thirteen_fifteen_fourteen_impossible
#print axioms eleven_seven_growing_history_impossible
#print axioms actual_eleven_seven_twelve_nine_impossible
#print axioms two_nine_zero_growing_history_impossible
#print axioms two_nine_zero_original_history_impossible
#print axioms actual_two_nine_ten_two_impossible
#print axioms two_nine_growing_history_first_bit_one
#print axioms refine_five_nine_cases_first_bit_one
#print axioms five_nine_first_bit_one_preserves_cases

end Actual196AZeroElevenSevenExclusion
