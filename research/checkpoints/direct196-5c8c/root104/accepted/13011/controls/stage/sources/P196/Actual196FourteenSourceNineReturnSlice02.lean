import P196.Actual196FourteenSourceNineReturnSlice01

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

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.actual_three_twelve_small_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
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
  exact actual_one_large_impossible (t-1) K e hprev (by omega) he h0
    (by change 11 ≤ q 1; omega)

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.actual_seven_four_three_plus_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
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

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingSecondPort.actual_width_five_three
-- Source e50938082e8ec146c05cac761adfa73adccb059a.
theorem actual_width_five_three
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingSecondPort.seven_eight_nongrowing_source
-- Source e50938082e8ec146c05cac761adfa73adccb059a.
theorem seven_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,8] s 0 0) :
    s = [3,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hzport1,_hlow1⟩ := nongrowing_inverse_unique 8 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 14 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

-- Existing declaration: P196.Actual196SevenHighIncomingGrowth.nongrowth_three_large_source
-- Source c7560107022e2f1ea89cd531c5076bee708d6036.
theorem nongrowth_three_large_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : DecimalDigits.carry q L = 0)
    (hzero : nextColumns q L 0 = 3)
    (hsecond : 13 ≤ nextColumns q L 1) :
    q 0 = 1 ∧ 16 ≤ q 1 := by
  obtain ⟨he0,he1,hp1⟩ := nongrowth_front_equations q L ha hL hg
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  omega

-- Existing declaration: P196.Actual196SevenHighIncomingGrowth.actual_three_large_impossible
-- Source c7560107022e2f1ea89cd531c5076bee708d6036.
theorem actual_three_large_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 3)
    (hsecond : 13 ≤ columnSum d L 1) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  change nextWidth q K = L at hwidth
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 2 ≤ K := by omega
  have he0 : nextColumns q K 0 = 3 := (hcols 0 (by omega)).trans hzero
  have he1 : 13 ≤ nextColumns q K 1 := by
    rw [hcols 1 (by omega)]
    exact hsecond
  have hip : wordPrefix (nextColumns q K) 2 = [3,columnSum d L 1] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),hzero]
  have hdead : ∀ s, OverflowTail [columnSum d L 1] s 12 1 1 → False := by
    intro s htail
    obtain ⟨a,z,_s,_heq,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons htail
    simp only [SevenColumn.lowDigit] at hv
    omega
  have hg := short_forward_nongrowing 3 [columnSum d L 1]
    (by decide) (by decide) hdead q K ha (by change 2 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,hg] using hwidth
  obtain ⟨hs0,hs1⟩ := nongrowth_three_large_source q K ha hK hg he0 he1
  exact actual_one_large_impossible (t-1) K e (by omega) (by omega)
    he hs0 (by change 11 ≤ q 1; omega)

-- Existing declaration: P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingSecondPort.actual_seven_eight_growing_predecessor
-- Source e50938082e8ec146c05cac761adfa73adccb059a.
theorem actual_seven_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hzero : columnSum d L 0 = 7) (hsecond : columnSum d L 1 = 8) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  have ht := actual_width_five_three t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip : wordPrefix (nextColumns q K) 2 = [7,8] := by
    rw [wordPrefix_eq_range_map]
    change [nextColumns q K 0,nextColumns q K 1] = [7,8]
    rw [hcols 0 (by omega),hcols 1 (by omega),hzero,hsecond]
  have hone : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      have hno := nongrowing_prefix q K 2 [7,8] ha (by omega) ho hip
      have hs := seven_eight_nongrowing_source _ hno
      have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
      have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
      change q 0 = 3 at h0
      change q 1 = 14 at h1
      exact False.elim (actual_three_large_impossible (t-1) K e
        (by omega) (by omega) he h0 (by change 13 ≤ q 1; omega))
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,hone] using hwidth
  exact ⟨e,K,he,hwidth,hcols,hone,hKL⟩

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.seven_eight_large_growing_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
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

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.actual_seven_eight_large_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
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

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.actual_fourteen_eight_seven_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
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
      have harith : 3+5*z+10 = 13+5*z := by omega
      simpa only [hpone,Nat.mul_one,Nat.reduceAdd,harith] using hsource
    exact actual_seven_eight_large_impossible (t-1) K (13+5*z) e
      (by omega) (by omega) he hs

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.five_thirteen_growing_history_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem five_thirteen_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : FiveThirteenFifteenFourteenGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,he,_hKL,hK,_hwidth,_hcols,_ho,
    p,z,r,_n,hports,_hc4,hsource,_hcenter⟩ := history
  exact actual_fourteen_eight_seven_impossible (t-1) K p z r e
    (by omega) hports.1 hports.2.1 he hsource

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.eleven_seven_growing_history_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem eleven_seven_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenSevenTwelveNineGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hwidth,_hcols,_ho,_hsource,hJ⟩ := history
  exact five_thirteen_growing_history_impossible (t-1) K e hJ

-- Existing declaration: P196.Actual196AZeroElevenSevenExclusion.two_nine_zero_growing_history_impossible
-- Source f1d2e4f6253f4cd2f812d7861ddf56f7b6ed0dfa.
theorem two_nine_zero_growing_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroGrowingHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hK,_hwidth,_hcols,_ho,
    _z,_r,_n,_hports,_hsource,_hcases,hH⟩ := history
  exact eleven_seven_growing_history_impossible (t-1) K e hH

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.ElevenSevenTwelveNineNongrowingHistory
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
def ElevenSevenTwelveNineNongrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [11,7,12,9] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,13,15,14]

-- Existing declaration: P196.Actual196AZeroElevenSevenHistory.TwoNineZeroNongrowingHistory
-- Source 28e480f6bbc2307c63559e4ef6febddb4dfba0d9.
def TwoNineZeroNongrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,10,2] ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 8 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases 0 0 z r n (columnSum e K) ∧
        ElevenSevenTwelveNineNongrowingHistory (t-1) K e

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.five_thirteen_fifteen_fourteen_nongrowing_source
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem five_thirteen_fifteen_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,13,15,14] s 0 0) :
    s = [2,16,17,6] := by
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
  have hc1 : SevenColumn.carry a1 0 = 1 := by simpa using hlow1
  rw [hc1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  have hc2 : SevenColumn.carry a2 1 = 1 := by simpa using hlow2
  rw [hc2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 14 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 6 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

-- Existing declaration: P196.Actual196AZeroElevenSevenGrowingHistory.two_sixteen_seventeen_six_nongrowing_source
-- Source 2325f79db84ab1ee6b3a053c82ffc589b401c841.
theorem two_sixteen_seventeen_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,16,17,6] s 0 0) :
    s = [1,8,8,13] := by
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
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 6 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 13 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

end Actual196FourteenSourceNineReturnSlice
