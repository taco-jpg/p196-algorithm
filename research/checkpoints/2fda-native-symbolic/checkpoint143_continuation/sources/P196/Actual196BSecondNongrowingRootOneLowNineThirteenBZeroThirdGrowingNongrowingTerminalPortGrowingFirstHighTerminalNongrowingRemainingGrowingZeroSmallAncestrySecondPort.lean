import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryFirstPort

/-!
Refine the retained fourth-column cases of the same growing source.
With the earlier first port zero, the r=1,b=0 case would give
[12,1,8,0]. Its genuine nongrowing prefix is incompatible with the
fourth zero, so the same second port is one.
The r=0 case also has width at least nine: at width eight the
retained terminal reverse port and actual carry4 would coincide.
No general [12,1] or [1,10] exclusion is claimed. All original
witnesses, remaining r/c/n cases and time31/width7 stay unchanged.
Five private structural utilities are exact attributed copies.
This source and its unexecuted parents remain strict pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestrySecondPort

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196NineNineSixteenIncomingModes
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingFirstBit

open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport (GrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing (BranchGrowingFourth five_three_plus_width)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort (BothPortsBranchGrowingSources)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation (fourteen_terminal_width)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstLowCaseHistory (LowCaseFourStepHistory)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalHistory (HighTerminalGrowingPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode (TenNineOneGrowingPorts TenNineOneGrowingSources)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowing (eleven_image_nongrowing)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation (growing_equal_balance)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch (forward_head_gt_ten_nongrowing)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingPort
open Actual196SevenHighIncomingGrowth (actual_three_large_impossible)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHeadBit (actual_one_zero_small_impossible)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingNext

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroTerminal

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroAncestry
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode (actual_one_six_two_impossible)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroIncomingMode
open Actual196BSecondNongrowingRootOneLowFourNineSeventeenObstruction (actual_two_four_eighteen_small_impossible)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction (nine_zero_one_cases)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroRestriction

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroFirstPort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroMiddlePort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallSource
open Actual196SevenHighIncomingGrowth (actual_one_large_impossible)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion (three_two_nongrowing_source)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallFirstPort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallSecondPort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallThirdPort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestry

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryFirstPort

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

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

private theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

theorem twelve_one_eight_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [12,1,8,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hport1 : z1 = 1 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,_hs3,_ha3,_hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  simp only [SevenColumn.carry] at hy3
  simp only [SevenColumn.lowDigit] at hv3
  omega

theorem actual_twelve_one_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,1,8,0]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [12,1,8,0] ha (by omega) ho hip
  exact twelve_one_eight_zero_nongrowing_impossible _ hno

theorem actual_three_four_nine_growing_second_port_one
    (t K r p b c n : Nat) (d : Nat → Nat)
    (hK : 4 ≤ K) (hd : Canonical (orbit 196 t) d K)
    (hports : FiveTwelveGrowingPorts (columnSum d K) K p b c n)
    (hcases : ThreeFourNineGrowingCases r (columnSum d K) K p b c n)
    (hpzero : p = 0) : b = 1 := by
  by_cases hbzero : b = 0
  · rcases hcases with ⟨_hrzero,hbone,_hc0,_hn0,_hcarry,_hsource,_hwidth⟩ |
      ⟨_hrone,hcb,_hcarry,hsource,_hnone,_hwidth⟩
    · omega
    · have hczero : c = 0 := by omega
      have hfixed : wordPrefix (columnSum d K) 4 = [12,1,8,0] := by
        simpa only [hpzero,hbzero,hczero,Nat.mul_zero,Nat.add_zero] using hsource
      exact False.elim (actual_twelve_one_eight_zero_impossible t K d hK hd hfixed)
  · have hb := hports.2.1
    omega

theorem three_four_nine_zero_case_width_nine
    (r : Nat) (q : Nat → Nat) (K p b c n : Nat)
    (hports : FiveTwelveGrowingPorts q K p b c n)
    (hcases : ThreeFourNineGrowingCases r q K p b c n)
    (hrzero : r = 0) : 9 ≤ K := by
  rcases hcases with ⟨_hrzero,_hb1,_hc0,hnzero,hcarry,_hsource,hK8⟩ |
    ⟨hrone,_hcb,_hcarry,_hsource,_hnone,_hwidth⟩
  · have hnport := hports.2.2.2.2.2.2.2.1
    by_cases hKexact : K = 8
    · have hindex : K-4 = 4 := by omega
      rw [hindex] at hnport
      omega
    · omega
  · omega

def TwelveSeventeenSeventeenEarlierSecondPortHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [12,17,17,11+3*r] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [6,8,18,15+r] ∧
      TwelveSeventeenSeventeenNongrowingPorts (columnSum e K) K r ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [3,4,9,7+r] ∧
        SixEightEighteenNongrowingPorts (columnSum f H) H r ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧ 7 ≤ J ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 1 ∧
          ∃ p b c n, FiveTwelveGrowingPorts (columnSum g J) J p b c n ∧
            ThreeFourNineGrowingCases r (columnSum g J) J p b c n ∧ p = 0 ∧ b = 1 ∧
              (r = 0 → 9 ≤ J)

theorem refine_twelve_seventeen_seventeen_earlier_second_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierFirstPortHistory t L r d) :
    TwelveSeventeenSeventeenEarlierSecondPortHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero⟩ := history
  have hbone := actual_three_four_nine_growing_second_port_one
    (t-3) J r p b c n g (by omega) hg hgports hcases hpzero
  have hwidth : r = 0 → 9 ≤ J := by
    intro hrzero
    exact three_four_nine_zero_case_width_nine r (columnSum g J) J p b c n
      hgports hcases hrzero
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth⟩

theorem twelve_seventeen_seventeen_earlier_second_port_preserves_earlier_first_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierSecondPortHistory t L r d) :
    TwelveSeventeenSeventeenEarlierFirstPortHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,_hbone,_hwidth⟩ := history
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero⟩

theorem actual_twelve_seventeen_seventeen_earlier_second_port_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,17,17,11+3*r]) :
    TwelveSeventeenSeventeenEarlierSecondPortHistory t L r d := by
  exact refine_twelve_seventeen_seventeen_earlier_second_port_history t L r d
    (actual_twelve_seventeen_seventeen_earlier_first_port_history t L r d hL hr hd hp)

def FourteenSevenEightNextSecondPortHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [14,7,8,6+9*r] ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,3,14,2+5*r] ∧
      FourteenSevenEightNongrowingPorts (columnSum e K) K r ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [3,11,16,10+3*r] ∧
        SevenThreeFourteenNongrowingPorts (columnSum f H) H r ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧ 8 ≤ J ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 1 ∧
          Actual196ThreeElevenPredecessor.GrowthPorts (columnSum g J) J ∧
          ∃ a b c n, FiveTwelveGrowingPorts (columnSum g J) J a b c n ∧
            DecimalDigits.carry (columnSum g J) 4 = c ∧
            wordPrefix (columnSum g J) 4 = [12,8+9*a,8+9*b,2+3*r+9*c] ∧ a = 1 ∧ b = 1 ∧ c = 1 ∧
              TwelveSeventeenSeventeenEarlierSecondPortHistory (t-3) J r g

theorem refine_fourteen_seven_eight_next_second_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextFirstPortHistory t L r d) :
    FourteenSevenEightNextSecondPortHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hnew := refine_twelve_seventeen_seventeen_earlier_second_port_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hnew⟩

theorem fourteen_seven_eight_next_second_port_preserves_next_first_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextSecondPortHistory t L r d) :
    FourteenSevenEightNextFirstPortHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hprior := twelve_seventeen_seventeen_earlier_second_port_preserves_earlier_first_port_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hprior⟩

theorem actual_fourteen_seven_eight_next_second_port_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,6+9*r]) :
    FourteenSevenEightNextSecondPortHistory t L r d := by
  exact refine_fourteen_seven_eight_next_second_port_history t L r d
    (actual_fourteen_seven_eight_next_first_port_history t L r d hL hr hd hp)

def ElevenFiveTwelveSmallNextSecondPortHistory
    (t L p : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [11,5+9*p,12,9] ∧ p = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,12,15,14] ∧
      ElevenFiveTwelveNongrowingPorts (columnSum e K) K ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = K ∧ 8 ≤ H ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 1 ∧
        ∃ u z r n, FiveTwelveGrowingPorts (columnSum f H) H u z r n ∧
          DecimalDigits.carry (columnSum f H) 4 = r ∧
          wordPrefix (columnSum f H) 4 = [14,7+9*u,8+9*z,6+9*r] ∧
          (u = 0 → z = 0) ∧
          (u = 0 → FourteenSevenEightNextSecondPortHistory (t-2) H r f)

theorem refine_eleven_five_twelve_small_next_second_port_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextFirstPortHistory t L p d) :
    ElevenFiveTwelveSmallNextSecondPortHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hnew : u = 0 → FourteenSevenEightNextSecondPortHistory (t-2) H r f := by
    intro hu0
    exact refine_fourteen_seven_eight_next_second_port_history (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnew⟩

theorem eleven_five_twelve_small_next_second_port_preserves_small_next_first_port_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextSecondPortHistory t L p d) :
    ElevenFiveTwelveSmallNextFirstPortHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hprior : u = 0 → FourteenSevenEightNextFirstPortHistory (t-2) H r f := by
    intro hu0
    exact fourteen_seven_eight_next_second_port_preserves_next_first_port_history
      (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hprior⟩

theorem actual_eleven_five_twelve_small_next_second_port_history
    (t L p : Nat) (d : Nat → Nat) (hL : 9 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,5+9*p,12,9]) :
    ElevenFiveTwelveSmallNextSecondPortHistory t L p d := by
  exact refine_eleven_five_twelve_small_next_second_port_history t L p d
    (actual_eleven_five_twelve_small_next_first_port_history t L p d hL hpbit hd hp)

def NineNineThirteenSmallNextSecondPortHistory
    (t L c a : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a] ∧ a = 1 ∧ 10 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [4,14,16,5] ∧
      NineNineThirteenSurvivingPorts (columnSum e K) K c ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [2,7,8,2] ∧
        FourFourteenSixteenFivePorts (columnSum f H) H ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧ 9 ≤ J ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 1 ∧
          ∃ p, TwoSevenEightTwoGrowingPorts (columnSum g J) J p ∧
            wordPrefix (columnSum g J) 4 = [11,5+9*p,12,9] ∧
            ElevenFiveTwelveSmallNextSecondPortHistory (t-3) J p g

theorem refine_nine_nine_thirteen_small_next_second_port_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextFirstPortHistory t L c a d) :
    NineNineThirteenSmallNextSecondPortHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hprior⟩ := history
  have hnew := refine_eleven_five_twelve_small_next_second_port_history
    (t-3) J p g hprior
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩

theorem nine_nine_thirteen_small_next_second_port_preserves_small_next_first_port_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextSecondPortHistory t L c a d) :
    NineNineThirteenSmallNextFirstPortHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩ := history
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,
    eleven_five_twelve_small_next_second_port_preserves_small_next_first_port_history (t-3) J p g hnew⟩

theorem actual_nine_nine_thirteen_small_next_second_port_history
    (t L c a : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hc : c < 2) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a]) :
    NineNineThirteenSmallNextSecondPortHistory t L c a d := by
  exact refine_nine_nine_thirteen_small_next_second_port_history t L c a d
    (actual_nine_nine_thirteen_small_next_first_port_history t L c a d hL hc ha hd hp)

def SixteenTenSixteenSmallNextSecondPortHistory
    (t L c : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [16,10,16,3+9*c] ∧ 12 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [8,5,8,1+5*c] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [4,2,14,2*c] ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 0 ∧
          wordPrefix (columnSum g J) 4 = [2,1,7,c] ∧
          ∃ h M, Canonical (orbit 196 (t-4)) h M ∧ M = J ∧
            nextWidth (columnSum h M) M = J ∧
            (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h M) M = 0 ∧
            wordPrefix (columnSum h M) 4 = [1,0,13,9+c] ∧
            ∃ v N, Canonical (orbit 196 (t-5)) v N ∧ N+1 = M ∧ 7 ≤ N ∧
              nextWidth (columnSum v N) N = M ∧
              (∀ i, i < M → nextColumns (columnSum v N) N i = columnSum h M i) ∧
              DecimalDigits.carry (columnSum v N) N = 1 ∧
              ∃ s n, OneZeroThirteenGrowingPorts (columnSum v N) N s n ∧
                wordPrefix (columnSum v N) 4 = [10,9,3,6+c+9*s] ∧
                (N = 7 → c = s) ∧ s = 0 ∧
                ∃ w P, Canonical (orbit 196 (t-6)) w P ∧ P+1 = N ∧ 7 ≤ P ∧
                  nextWidth (columnSum w P) P = N ∧
                  (∀ i, i < N → nextColumns (columnSum w P) P i = columnSum v N i) ∧
                  DecimalDigits.carry (columnSum w P) P = 1 ∧
                  ∃ a m, TenNineThreeGrowingPorts (columnSum w P) P a m ∧
                    wordPrefix (columnSum w P) 4 = [9,9,13,2+c+9*a] ∧
                    (P = 7 → c = a) ∧
                    NineNineThirteenSmallNextSecondPortHistory (t-6) P c a w

theorem refine_sixteen_ten_sixteen_small_next_second_port_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextFirstPortHistory t L c d) :
    SixteenTenSixteenSmallNextSecondPortHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩ := history
  have hnew := refine_nine_nine_thirteen_small_next_second_port_history (t-6) P c a w hprior
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩

theorem sixteen_ten_sixteen_small_next_second_port_preserves_small_next_first_port_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextSecondPortHistory t L c d) :
    SixteenTenSixteenSmallNextFirstPortHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩ := history
  have hprior := nine_nine_thirteen_small_next_second_port_preserves_small_next_first_port_history (t-6) P c a w hnew
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩

theorem actual_sixteen_ten_sixteen_small_next_second_port_history
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,16,3+9*c]) :
    SixteenTenSixteenSmallNextSecondPortHistory t L c d := by
  exact refine_sixteen_ten_sixteen_small_next_second_port_history t L c d
    (actual_sixteen_ten_sixteen_small_next_first_port_history t L c d hL hc hd hp)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [8,4,9,4] ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [4,2,4,12] ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 0 ∧
        wordPrefix (columnSum f H) 4 = [2,1,2,6] ∧
        ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
          nextWidth (columnSum g J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
          DecimalDigits.carry (columnSum g J) J = 0 ∧
          wordPrefix (columnSum g J) 4 = [1,0,11,2] ∧
          ∃ h M, Canonical (orbit 196 (t-4)) h M ∧ M+1 = J ∧ 6 ≤ M ∧
            nextWidth (columnSum h M) M = J ∧
            (∀ i, i < J → nextColumns (columnSum h M) M i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h M) M = 1 ∧
            ∃ r s, HighTerminalGrowingPorts (columnSum h M) M r s ∧
              wordPrefix (columnSum h M) 4 = [10,9,1,1+9*r] ∧
              ∃ v N, Canonical (orbit 196 (t-5)) v N ∧ N+1 = M ∧ 5 ≤ N ∧
                nextWidth (columnSum v N) N = M ∧
                (∀ i, i < M → nextColumns (columnSum v N) N i = columnSum h M i) ∧
                DecimalDigits.carry (columnSum v N) N = 1 ∧
                ∃ z w, TenNineOneGrowingPorts (columnSum v N) N z w ∧
                  TenNineOneGrowingSources r (columnSum v N) z w ∧
                  ∃ a P, Canonical (orbit 196 (t-6)) a P ∧ P = N ∧ 5 ≤ P ∧
                    nextWidth (columnSum a P) P = N ∧
                    (∀ i, i < N → nextColumns (columnSum a P) P i = columnSum v N i) ∧
                    DecimalDigits.carry (columnSum a P) P = 0 ∧
                    ∃ b p, NineNineElevenNongrowingPorts (columnSum a P) P b p ∧
                      NineNineElevenNongrowingSources r z (columnSum a P) b p ∧ b = 1 ∧
                      ∃ a1 Q, Canonical (orbit 196 (t-7)) a1 Q ∧ Q = P ∧
                        nextWidth (columnSum a1 Q) Q = P ∧
                        (∀ i, i < P → nextColumns (columnSum a1 Q) Q i = columnSum a P i) ∧
                        DecimalDigits.carry (columnSum a1 Q) Q = 0 ∧
                        ∃ k, FourFourteenFifteenNongrowingPorts (columnSum a1 Q) Q k ∧
                          ∃ a2 R, Canonical (orbit 196 (t-8)) a2 R ∧ R+1 = Q ∧ 4 ≤ R ∧
                            nextWidth (columnSum a2 R) R = Q ∧
                            (∀ i, i < Q → nextColumns (columnSum a2 R) R i = columnSum a1 Q i) ∧
                            DecimalDigits.carry (columnSum a2 R) R = 1 ∧
                            ∃ c0 c1 c2 c3,
                              TwoSevenSevenGrowingPorts (columnSum a2 R) R c0 c1 c2 c3 ∧
                              FourFourteenFifteenNongrowingSources r z
                                (columnSum a P) (columnSum a1 Q) k ∧
                              TwoSevenSevenGrowingSources (columnSum a1 Q 3)
                                (columnSum a2 R) c0 c1 c2 c3 ∧ c0 = 0 ∧
                              ∃ a3 S, Canonical (orbit 196 (t-9)) a3 S ∧ S = R ∧ 6 ≤ S ∧
                                  nextWidth (columnSum a3 S) S = R ∧
                                  (∀ i, i < R → nextColumns (columnSum a3 S) S i = columnSum a2 R i) ∧
                                  DecimalDigits.carry (columnSum a3 S) S = 0 ∧
                                  ∃ j, ElevenFiveNongrowingPorts (columnSum a3 S) S c1 j ∧
                                    ElevenFiveRemainingNongrowingSources (columnSum a1 Q 3) c1 c2 (columnSum a3 S) j ∧
                                    ∃ a4 T, Canonical (orbit 196 (t-10)) a4 T ∧ T+1 = S ∧ 5 ≤ T ∧
                                      nextWidth (columnSum a4 T) T = S ∧
                                      (∀ i, i < S → nextColumns (columnSum a4 T) T i = columnSum a3 S i) ∧
                                      DecimalDigits.carry (columnSum a4 T) T = 1 ∧
                                      ∃ d0 d1 d2 d3, FiveTwelveGrowingPorts (columnSum a4 T) T d0 d1 d2 d3 ∧
                                        RemainingSecondPortSources (columnSum a1 Q 3) c1 c2 (columnSum a3 S) (columnSum a4 T) j d0 d1 d2 d3 ∧
                                        (c1 = 1 → d0 = 1) ∧ 7 ≤ T ∧
                                        (columnSum a1 Q 3 = 9 → 8 ≤ T) ∧
                                        (T = 7 → columnSum a1 Q 3 = 11 ∧ d2 = 0) ∧
                                        (c1 = 1 → d1 = 1) ∧
                                        (d0 = 1 →
                                          ∃ a5 U, Canonical (orbit 196 (t-11)) a5 U ∧ U = T ∧
                                            nextWidth (columnSum a5 U) U = T ∧
                                            (∀ i, i < T → nextColumns (columnSum a5 U) U i = columnSum a4 T i) ∧
                                            DecimalDigits.carry (columnSum a5 U) U = 0 ∧
                                            wordPrefix (columnSum a5 U) 2 = [7,8] ∧
                                            ∃ a6 V, Canonical (orbit 196 (t-12)) a6 V ∧ V+1 = U ∧
                                              nextWidth (columnSum a6 V) V = U ∧
                                              (∀ i, i < U → nextColumns (columnSum a6 V) V i = columnSum a5 U i) ∧
                                              DecimalDigits.carry (columnSum a6 V) V = 1 ∧
                                              wordPrefix (columnSum a6 V) 2 = [16,10] ∧
                                              (columnSum a1 Q 3 = 11 ∧ d2 = 0 →
                                                ∃ c n, SevenEightEightTenGrowingPorts (columnSum a6 V) V 1 c n ∧
                                                  wordPrefix (columnSum a6 V) 4 = [16,10,16,3+9*c] ∧
                                                  13 ≤ T ∧
                                                  SixteenTenSixteenSmallNextSecondPortHistory (t-12) V c a6))

theorem refine_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,hfirst,hseven,hvnine,hwidthseven,hsecond,hpreviousNext⟩ := history
  have hnext : (d0 = 1 →
                                          ∃ a5 U, Canonical (orbit 196 (t-11)) a5 U ∧ U = T ∧
                                            nextWidth (columnSum a5 U) U = T ∧
                                            (∀ i, i < T → nextColumns (columnSum a5 U) U i = columnSum a4 T i) ∧
                                            DecimalDigits.carry (columnSum a5 U) U = 0 ∧
                                            wordPrefix (columnSum a5 U) 2 = [7,8] ∧
                                            ∃ a6 V, Canonical (orbit 196 (t-12)) a6 V ∧ V+1 = U ∧
                                              nextWidth (columnSum a6 V) V = U ∧
                                              (∀ i, i < U → nextColumns (columnSum a6 V) V i = columnSum a5 U i) ∧
                                              DecimalDigits.carry (columnSum a6 V) V = 1 ∧
                                              wordPrefix (columnSum a6 V) 2 = [16,10] ∧
                                              (columnSum a1 Q 3 = 11 ∧ d2 = 0 →
                                                ∃ c n, SevenEightEightTenGrowingPorts (columnSum a6 V) V 1 c n ∧
                                                  wordPrefix (columnSum a6 V) 4 = [16,10,16,3+9*c] ∧
                                                  13 ≤ T ∧
                                                  SixteenTenSixteenSmallNextSecondPortHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hpreviousNext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,_hwidth,hprior⟩ := hrestriction hguard
    have hnew := refine_sixteen_ten_sixteen_small_next_second_port_history (t-12) V c a6 hprior
    have hV12 : 12 ≤ V := hnew.2.1
    exact ⟨c,n,hnewports,hnewsource,by omega,hnew⟩
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,hfirst,hseven,hvnine,hwidthseven,hsecond,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_preserves_remaining_growing_zero_small_next_first_port
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,hfirst,hseven,hvnine,hwidthseven,hsecond,hnext⟩ := history
  have hprior : (d0 = 1 →
                                          ∃ a5 U, Canonical (orbit 196 (t-11)) a5 U ∧ U = T ∧
                                            nextWidth (columnSum a5 U) U = T ∧
                                            (∀ i, i < T → nextColumns (columnSum a5 U) U i = columnSum a4 T i) ∧
                                            DecimalDigits.carry (columnSum a5 U) U = 0 ∧
                                            wordPrefix (columnSum a5 U) 2 = [7,8] ∧
                                            ∃ a6 V, Canonical (orbit 196 (t-12)) a6 V ∧ V+1 = U ∧
                                              nextWidth (columnSum a6 V) V = U ∧
                                              (∀ i, i < U → nextColumns (columnSum a6 V) V i = columnSum a5 U i) ∧
                                              DecimalDigits.carry (columnSum a6 V) V = 1 ∧
                                              wordPrefix (columnSum a6 V) 2 = [16,10] ∧
                                              (columnSum a1 Q 3 = 11 ∧ d2 = 0 →
                                                ∃ c n, SevenEightEightTenGrowingPorts (columnSum a6 V) V 1 c n ∧
                                                  wordPrefix (columnSum a6 V) 4 = [16,10,16,3+9*c] ∧
                                                  13 ≤ T ∧
                                                  SixteenTenSixteenSmallNextFirstPortHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hnext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,hwidth,hnew⟩ := hrestriction hguard
    exact ⟨c,n,hnewports,hnewsource,by omega,
      sixteen_ten_sixteen_small_next_second_port_preserves_small_next_first_port_history (t-12) V c a6 hnew⟩
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,hfirst,hseven,hvnine,hwidthseven,hsecond,hprior⟩

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_first_port_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory
    (u a b c t L : Nat) (d : Nat → Nat) : Prop :=
  SevenFamilyRestrictions u a b c ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ x y z r, SevenGrowingActualPorts (columnSum e K) K x y z r ∧
        columnSum e K 0 = 16 ∧ columnSum e K 1 = 4+4*a+9*x ∧
        SevenGrowingFullSource u a b c (columnSum e K) K x y z r ∧
        (a = 0 → x = 1) ∧
        (a = 0 → y = 0) ∧
        (a = 1 → b = 0 → x = 0 → y = 0) ∧
        (a = 1 → b = 1 → x = 0) ∧
        a = 1 ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          (a = 0 → LowCaseFourStepHistory
            (10+((u-6+9*c)/2-3+9*z-1)/2) (t-2) H f) ∧
          (b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
  (u = 9 ∨ u = 14) ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      ∃ a b c r, FourColumnGrowingPorts (columnSum e K) K a b c r (u-6) ∧
        wordPrefix (columnSum e K) 4 = [15,2+9*a,6+9*b,u-6+9*c] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 4 =
            [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2] ∧
          SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [7,1,11,15+w] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 4 = [3,10,15,7] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J+1 = H ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        DecimalDigits.carry (columnSum g J) J = 1 ∧
        ∃ p, p < 2 ∧ wordPrefix (columnSum g J) 4 = [12,7+9*p,17,9] ∧
          DecimalDigits.carry (columnSum g J) 3 = 1 ∧
          DecimalDigits.carry (columnSum g J) 4 = 1 ∧
          DecimalDigits.carry (columnSum g J) (J-3) = 0 ∧
          DecimalDigits.carry (columnSum g J) (J-4) = 0 ∧ p = 1 ∧
          ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
            nextWidth (columnSum h N) N = J ∧
            (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
            DecimalDigits.carry (columnSum h N) N = 0 ∧
            ∃ u, (u = 9 ∨ u = 14) ∧
              wordPrefix (columnSum h N) 4 = [6,8,8,u] ∧
              DecimalDigits.carry (columnSum h N) 3 = 0 ∧
              DecimalDigits.carry (columnSum h N) (N-3) = 1 ∧
              DecimalDigits.carry (columnSum h N) (N-4) = 1 ∧
              ((u = 9 ∧ DecimalDigits.carry (columnSum h N) 4 = 0) ∨
               (u = 14 ∧ DecimalDigits.carry (columnSum h N) 4 = 1)) ∧
              HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      a+b+c+v+w ≤ 4 ∧
      wordPrefix (columnSum e K) 4 =
        [2,11+3*a,15*(1-a)+2*b,
          10*((10*(1-a)+(3+v+9*b)/2-1)%2)+
            (10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2-(1-a))/2]) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 5 = [5,1,10,3+5*r,12+5*z-10*r] ∧
    ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H = 0 ∧
      wordPrefix (columnSum f H) 5 = [2,10,14,11+2*r,5+5*r+3*z] ∧
      ∃ g J, Canonical (orbit 196 (t-3)) g J ∧
        nextWidth (columnSum g J) J = H ∧
        (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
        ((DecimalDigits.carry (columnSum g J) J = 1 ∧ J+1 = H ∧
          ∃ v w k, v < 2 ∧ w < 2 ∧ k < 2 ∧
            wordPrefix (columnSum g J) 5 =
              [11,8,6+9*v,5+2*r+9*w,3*r+3*z+9*k] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 0 ∧
              wordPrefix (columnSum h N) 4 = [5,14,2+5*v,12+r+5*w-10*v] ∧
              r+w ≤ 1+v ∧
              ∃ i P, Canonical (orbit 196 (t-5)) i P ∧ P = N ∧
                nextWidth (columnSum i P) P = N ∧
                (∀ a, a < N → nextColumns (columnSum i P) P a = columnSum h N a) ∧
                DecimalDigits.carry (columnSum i P) P = 0 ∧
                wordPrefix (columnSum i P) 4 =
                  [2,17,3*v,10*(1-v)+(12+r+5*w-10*v)/2] ∧
                ∃ j Q, Canonical (orbit 196 (t-6)) j Q ∧ Q = P ∧
                  nextWidth (columnSum j Q) Q = P ∧
                  (∀ a, a < P → nextColumns (columnSum j Q) Q a = columnSum i P a) ∧
                  DecimalDigits.carry (columnSum j Q) Q = 0 ∧
                  wordPrefix (columnSum j Q) 4 = [1,8,10+v,7+3*v+w] ∧
                  ∃ l R, Canonical (orbit 196 (t-7)) l R ∧ R+1 = Q ∧
                    nextWidth (columnSum l R) R = Q ∧
                    (∀ a, a < Q → nextColumns (columnSum l R) R a = columnSum j Q a) ∧
                    DecimalDigits.carry (columnSum l R) R = 1 ∧
                    ∃ a b c, a < 2 ∧ b < 2 ∧ c < 2 ∧
                      wordPrefix (columnSum l R) 4 =
                        [10,7+9*a,3+v+9*b,4+2*v+w+9*c] ∧
                      HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_history_preserves_remaining_growing_zero_small_next_first_port
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_preserves_remaining_growing_zero_small_next_first_port (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_history_preserves_remaining_growing_zero_small_next_first_port u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_six_eight_eight_history_preserves_remaining_growing_zero_small_next_first_port
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_history_preserves_remaining_growing_zero_small_next_first_port
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextFirstPortGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hgwidth,hgcols,hchoice⟩ := history
  refine ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,g,J,hg,hgwidth,hgcols,?_⟩
  rcases hchoice with hG | hN
  · obtain ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hprevious⟩ := hG
    have hR : 4 ≤ R := by omega
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 31 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,13,8,10,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧
        GrowingSources 0 (wordPrefix (columnSum e K) 5)) ∨
       (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
        wordPrefix (columnSum e K) 5 = [4,16,13,14,14] ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          wordPrefix (columnSum f H) 5 = [2,8,6,17,6] ∧
          ∃ g J, Canonical (orbit 196 (t-3)) g J ∧ J = H ∧
            nextWidth (columnSum g J) J = H ∧
            (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
            DecimalDigits.carry (columnSum g J) J = 0 ∧
            wordPrefix (columnSum g J) 5 = [1,4,3,8,13] ∧
            ∃ h N, Canonical (orbit 196 (t-4)) h N ∧ N+1 = J ∧
              nextWidth (columnSum h N) N = J ∧
              (∀ i, i < J → nextColumns (columnSum h N) N i = columnSum g J i) ∧
              DecimalDigits.carry (columnSum h N) N = 1 ∧
              (∃ r z, r ≤ 1 ∧ z ≤ 1 ∧
                wordPrefix (columnSum h N) 5 = [10,3,0,8+9*r,5+9*z] ∧
                HighTerminalNongrowingRemainingGrowingZeroSmallNextSecondPortGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_first_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms twelve_one_eight_zero_nongrowing_impossible
#print axioms actual_twelve_one_eight_zero_impossible
#print axioms actual_three_four_nine_growing_second_port_one
#print axioms three_four_nine_zero_case_width_nine
#print axioms refine_twelve_seventeen_seventeen_earlier_second_port_history
#print axioms twelve_seventeen_seventeen_earlier_second_port_preserves_earlier_first_port_history
#print axioms actual_twelve_seventeen_seventeen_earlier_second_port_history
#print axioms refine_fourteen_seven_eight_next_second_port_history
#print axioms fourteen_seven_eight_next_second_port_preserves_next_first_port_history
#print axioms actual_fourteen_seven_eight_next_second_port_history
#print axioms refine_eleven_five_twelve_small_next_second_port_history
#print axioms eleven_five_twelve_small_next_second_port_preserves_small_next_first_port_history
#print axioms actual_eleven_five_twelve_small_next_second_port_history
#print axioms refine_nine_nine_thirteen_small_next_second_port_history
#print axioms nine_nine_thirteen_small_next_second_port_preserves_small_next_first_port_history
#print axioms actual_nine_nine_thirteen_small_next_second_port_history
#print axioms refine_sixteen_ten_sixteen_small_next_second_port_history
#print axioms sixteen_ten_sixteen_small_next_second_port_preserves_small_next_first_port_history
#print axioms actual_sixteen_ten_sixteen_small_next_second_port_history
#print axioms refine_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_preserves_remaining_growing_zero_small_next_first_port
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_history_preserves_remaining_growing_zero_small_next_first_port
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_six_eight_eight_history_preserves_remaining_growing_zero_small_next_first_port
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_second_port_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestrySecondPort
