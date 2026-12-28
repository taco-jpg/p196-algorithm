import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingSecondPort

/-!
Refine the SAME retained source-nine arm after the second new port is one.
Its actual [2,9,10+2*a,2+5*a] row has a genuine growing predecessor.
The SAME first reverse port of that predecessor is zero, using the already
proved actual [5,18] obstruction through [11,16], without reproving [5,18].
The source-fourteen arm, both a values and all original terminal histories remain.
Thirteen private structural utilities are exact attributed copies.
All new source and inherited unexecuted histories remain strict pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources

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

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestrySecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction (actual_one_ten_small_impossible)

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryContinuation

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingContinuation

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingSecondPort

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

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

private theorem growing_four_frame
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

theorem one_four_sixteen_growing_impossible
    (s : List Nat) (h : OverflowTail [4,16] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 1 3 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 3 z 16 b w hz hw hy2 hv2
  omega

theorem actual_one_four_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,4,16]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [4,16] (by decide) (by decide)
    one_four_sixteen_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

theorem two_nine_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,9,12] s 0 0) :
    s = [1,4,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- This new prefix uses the previously proved actual [5,18] endpoint. -/
theorem eleven_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [11,16] s 0 0) :
    s = [5,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 16 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 18 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,h0,h1]

theorem actual_eleven_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,16]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := Actual196BSecondNongrowingRootOneLowFifthZeroBranch.forward_head_gt_ten_nongrowing
    q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 2 [11,16] ha (by omega) ho hip
  have hsource := eleven_sixteen_nongrowing_source _ hno
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196BSecondNongrowingRootOneLowFifthFirstPort.actual_five_eighteen_impossible
    (t-1) K e htime (by omega) he hsource

/-- The SAME first reverse port is zero on this actual head-eleven source. -/
theorem actual_eleven_seven_port_zero
    (t L p : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,7+9*p]) : p = 0 := by
  by_cases hpzero : p = 0
  · exact hpzero
  · have hpone : p = 1 := by omega
    have hbad : wordPrefix (columnSum d L) 2 = [11,16] := by
      simpa only [hpone] using hp
    exact False.elim (actual_eleven_sixteen_impossible t L d hL hd hbad)

/-- The fourth output two retains its exceptional source-nine terminal ports. -/
def TwoNineGrowingSourceCases (a p z r n : Nat) (q : Nat → Nat) : Prop :=
  (a = 0 ∧ z = 1 ∧ r = 0 ∧ n = 0 ∧
    wordPrefix q 4 = [11,7+9*p,12,9] ∧ DecimalDigits.carry q 4 = 1) ∨
  (a = 1 ∧ wordPrefix q 4 = [11,7+9*p,5+9*z,2+9*r] ∧
    DecimalDigits.carry q 4 = r)

/-- All four bits are actual reverse carries of the SAME source row. -/
theorem two_nine_growing_shape
    (q : Nat → Nat) (K a : Nat) (hadm : Admissible K q) (hK : 6 ≤ K)
    (ha : a < 2) (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,9,10+2*a,2+5*a]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      wordPrefix q 2 = [11,7+9*p] ∧ TwoNineGrowingSourceCases a p z r n q := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 2 9 (10+2*a) (2+5*a)
    (by decide) (by decide) q K hadm (by omega) ho hp
  change q 0 = 11 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hrbit : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 10+2*a at he2
  change nextColumns q K 3 = 2+5*a at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 2 7 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 7+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  have he2' : nextColumns q K 2 = 7+(3+2*a) := by omega
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 7 (3+2*a) p hadm
    (by decide) (by omega) ho (by omega) (by omega) hpbit h1 hc2 hupper2 he2'
  change q 2 = 3+2*a+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hy2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hy2,hterminal⟩
  have hprefix2 : wordPrefix q 2 = [11,7+9*p] := by
    rw [prefix_two,h0,h1]
  refine ⟨p,z,r,n,hports,hprefix2,?_⟩
  by_cases ha0 : a = 0
  · have hdelay := folded_delay_update q K 2 (by omega) hadm.2.2.2.1
    rw [hi23,h2] at hdelay
    have em3 := folded_emission_overflow q K 3 (by omega) ho
    rw [he3,hc3,hdelay] at em3
    change 2+5*a = lowDigit (q 3) z + lowDigit (3+2*a+9*z) r at em3
    have hy0 : SevenColumn.carry (3+9*z) r = z := by
      rw [h2] at hy2
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hy2
    have hv0 : 3-1 = lowDigit (q 3) z + lowDigit (3+9*z) r := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using em3
    have hbound := hadm.2.2.1 3 (by omega)
    obtain ⟨hz1,hr0,h3,hlow⟩ := growing_minus_one_balance 3 z (q 3) r
      (by decide) hzbit (by omega) hrbit hy0 hv0
    have hn0 : n = 0 := by
      rw [h3,hr0] at hterminal
      simp only [SevenColumn.carry] at hterminal
      omega
    have h2t : q 2 = 12 := by omega
    have hsource : wordPrefix q 4 = [11,7+9*p,12,9] := by
      rw [prefix_four,h0,h1,h2t,h3]
    have hc4 : DecimalDigits.carry q 4 = 1 := by
      change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = 1
      rw [hc3]
      exact hlow
    exact Or.inl ⟨ha0,hz1,hr0,hn0,hsource,hc4⟩
  · have ha1 : a = 1 := by omega
    have h2t : q 2 = 5+9*z := by
      simpa only [ha1] using h2
    have hi3 : K-3+1 = K-2 := by omega
    have hupper3 : DecimalDigits.carry q (K-3+1) = z := by rw [hi3]
    have he3' : nextColumns q K 3 = 5+2 := by omega
    obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 5 2 z hadm
      (by decide) (by omega) ho (by decide) (by decide) hzbit
      (by simpa using h2t) hc3 hupper3 he3'
    change q 3 = 2+9*r at h3
    change DecimalDigits.carry q 4 = r at hc4
    have hsource : wordPrefix q 4 = [11,7+9*p,5+9*z,2+9*r] := by
      rw [prefix_four,h0,h1,h2t,h3]
    exact Or.inr ⟨ha1,hsource,hc4⟩

/-- Reflection and central parity are applied to the SAME source. -/
theorem two_nine_growing_source_width
    (a p z r n K : Nat) (q : Nat → Nat)
    (hadm : Admissible K q) (hK : 6 ≤ K)
    (hports : FiveTwelveGrowingPorts q K p z r n)
    (hcases : TwoNineGrowingSourceCases a p z r n q) :
    7 ≤ K ∧ (a = 0 → 8 ≤ K) ∧ (K = 7 → a = 1 ∧ r = 0) := by
  obtain ⟨_hp,hz,hr,_hn,_hpeq,_hzeq,_hreq,_hneq,_hc1,_hc2,_hc3,_hy2,_hterm⟩ := hports
  have hK7 : 7 ≤ K := by
    by_cases h6 : K = 6
    · have hsym := hadm.2.2.2.1 2 (by omega)
      have heq : q 2 = q 3 := by simpa only [h6] using hsym
      rcases hcases with hzero | hone
      · have h2 := congrArg (fun s : List Nat => s.getD 2 0) hzero.2.2.2.2.1
        have h3 := congrArg (fun s : List Nat => s.getD 3 0) hzero.2.2.2.2.1
        change q 2 = 12 at h2
        change q 3 = 9 at h3
        omega
      · have h2 := congrArg (fun s : List Nat => s.getD 2 0) hone.2.1
        have h3 := congrArg (fun s : List Nat => s.getD 3 0) hone.2.1
        change q 2 = 5+9*z at h2
        change q 3 = 2+9*r at h3
        omega
    · omega
  have hzeroWidth : a = 0 → 8 ≤ K := by
    intro ha0
    by_cases h7 : K = 7
    · rcases hcases with hzero | hone
      · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hzero.2.2.2.2.1
        change q 3 = 9 at h3
        have heven := hadm.2.2.2.2 3 (by omega) (by omega)
        rw [h3] at heven
        omega
      · have ha1 := hone.1
        omega
    · omega
  have hcenter : K = 7 → a = 1 ∧ r = 0 := by
    intro h7
    rcases hcases with hzero | hone
    · have h8 := hzeroWidth hzero.1
      omega
    · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hone.2.1
      change q 3 = 2+9*r at h3
      have heven := hadm.2.2.2.2 3 (by omega) (by omega)
      rw [h3] at heven
      exact ⟨hone.1,by omega⟩
  exact ⟨hK7,hzeroWidth,hcenter⟩

/-- A full growing predecessor of the identical source-nine actual row. -/
def TwoNineActualGrowingHistory (t L a : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,10+2*a,2+5*a] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases a 0 z r n (columnSum e K) ∧
        (a = 0 → 8 ≤ K) ∧ (K = 7 → a = 1 ∧ r = 0)

theorem actual_two_nine_shape_growing_history
    (t L a : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10+2*a,2+5*a]) :
    TwoNineActualGrowingHistory t L a d := by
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
  have ho1 : DecimalDigits.carry q K = 1 := by
    by_cases ho : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
      have hshort := first_three_of_four (nextColumns q K) 2 9 (10+2*a) (2+5*a) hip
      have hno := nongrowing_prefix q K 3 [2,9,10+2*a] hadm (by omega) ho hshort
      have htime := actual_width_four_positive (t-1) K e (by omega) he
      by_cases ha0 : a = 0
      · have hno0 : NoOverflow [2,9,10] (wordPrefix q 3) 0 0 := by
          simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hno
        have hsource := two_nine_ten_nongrowing_source _ hno0
        exact False.elim (actual_one_four_fifteen_impossible
          (t-1) K e htime (by omega) he hsource)
      · have ha1 : a = 1 := by omega
        have hno1 : NoOverflow [2,9,12] (wordPrefix q 3) 0 0 := by
          simpa only [ha1] using hno
        have hsource := two_nine_twelve_nongrowing_source _ hno1
        exact False.elim (actual_one_four_sixteen_impossible
          (t-1) K e htime (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho1] using hwidth
  obtain ⟨p,z,r,n,hports,hprefix2,hcases⟩ :=
    two_nine_growing_shape q K a hadm hK ha ho1 hip
  have hpzero := actual_eleven_seven_port_zero (t-1) K p e
    (by omega) hports.1 he hprefix2
  have hports0 : FiveTwelveGrowingPorts q K 0 z r n := by
    simpa only [hpzero] using hports
  have hprefix0 : wordPrefix q 2 = [11,7] := by
    simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hprefix2
  have hcases0 : TwoNineGrowingSourceCases a 0 z r n q := by
    simpa only [hpzero] using hcases
  obtain ⟨hK7,hzeroWidth,hcenter⟩ :=
    two_nine_growing_source_width a 0 z r n K q hadm hK hports0 hcases0
  exact ⟨hp,by omega,e,K,he,hKL,hK7,hwidth,hcols,ho1,z,r,n,
    hports0,hprefix0,hcases0,hzeroWidth,hcenter⟩

theorem two_nine_actual_growing_history_width
    (t L a : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L a d) :
    8 ≤ L ∧ (a = 0 → 9 ≤ L) := by
  obtain ⟨_hp,hL,e,K,_he,hKL,_hK,_hew,_hec,_heo,z,r,n,
    _hports,_hprefix,_hcases,hzero,_hcenter⟩ := history
  refine ⟨hL,?_⟩
  intro ha0
  have hK8 := hzero ha0
  omega

/-- The source-fourteen alternative is retained without a new mode assertion. -/
def FiveNineRetainedGrowingCases
    (t L d a b : Nat) (g : Nat → Nat) : Prop :=
  (1 ≤ d+b ∧ wordPrefix (columnSum g L) 4 = [2,9,10+2*a,2*b+5*a] ∧
    FiveNineSourceNinePorts (columnSum g L) L d a b ∧
    TwoNineActualGrowingHistory t L a g) ∨
  (a = 1 ∧ b = 1 ∧ wordPrefix (columnSum g L) 4 = [2,14,11,17] ∧
    FiveNineSourceFourteenPorts (columnSum g L) L d)

def TenEighteenNongrowingGrowingHistory
    (t L d a b : Nat) (e : Nat → Nat) : Prop :=
  wordPrefix (columnSum e L) 4 = [10,18,9*a,1+2*d+9*b] ∧ 8 ≤ L ∧
    d < 2 ∧ a < 2 ∧ b < 2 ∧ a ≤ b ∧ 1 ≤ d+b ∧ (L = 7 → d = 1) ∧ (L = 7 → a = 0) ∧ b = 1 ∧ (a = 0 → 9 ≤ L) ∧
    ∃ f K, Canonical (orbit 196 (t-1)) f K ∧ K = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum e L i) ∧
      DecimalDigits.carry (columnSum f K) K = 0 ∧
      wordPrefix (columnSum f K) 4 = [5,9,4*a,d+5*b+10*a] ∧
      TenEighteenNongrowingPorts (columnSum f K) K d a b ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧ H = K ∧
        nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum f K i) ∧
        DecimalDigits.carry (columnSum g H) H = 0 ∧
        FiveNineRetainedGrowingCases (t-2) H d a b g

/-- Refine only the SAME source-nine g,H already present in R21. -/
theorem refine_ten_eighteen_nongrowing_growing_history
    (t L d a b : Nat) (e : Nat → Nat)
    (history : TenEighteenSecondPortOneHistory t L d a b e) :
    TenEighteenNongrowingGrowingHistory t L d a b e := by
  obtain ⟨history,hbone⟩ := history
  obtain ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases⟩ := history
  have hcases' : FiveNineRetainedGrowingCases (t-2) H d a b g := by
    rcases hcases with hnine | hfourteen
    · obtain ⟨hpositiveG,hgp,hgports⟩ := hnine
      have hgp' : wordPrefix (columnSum g H) 4 = [2,9,10+2*a,2+5*a] := by
        simpa only [hbone,Nat.mul_one] using hgp
      have hnew := actual_two_nine_shape_growing_history (t-2) H a g
        (by omega) ha hg hgp'
      exact Or.inl ⟨hpositiveG,hgp,hgports,hnew⟩
    · exact Or.inr hfourteen
  have hL8 : 8 ≤ L := by
    rcases hcases' with hnine | hfourteen
    · have hw := two_nine_actual_growing_history_width (t-2) H a g hnine.2.2.2
      have hH8 := hw.1
      omega
    · have ha1 := hfourteen.1
      by_cases h7 : L = 7
      · have ha0 := hcenterA h7
        omega
      · omega
  have hzeroWidth : a = 0 → 9 ≤ L := by
    intro ha0
    rcases hcases' with hnine | hfourteen
    · have hw := two_nine_actual_growing_history_width (t-2) H a g hnine.2.2.2
      have h9 := hw.2 ha0
      omega
    · have ha1 := hfourteen.1
      omega
  exact ⟨hp,hL8,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases'⟩

theorem ten_eighteen_nongrowing_growing_preserves_second_port_one_history
    (t L d a b : Nat) (e : Nat → Nat)
    (history : TenEighteenNongrowingGrowingHistory t L d a b e) :
    TenEighteenSecondPortOneHistory t L d a b e := by
  obtain ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,_hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases⟩ := history
  have hcases' : FiveNineActualNongrowingCases (columnSum g H) H d a b := by
    rcases hcases with hnine | hfourteen
    · exact Or.inl ⟨hnine.1,hnine.2.1,hnine.2.2.1⟩
    · exact Or.inr hfourteen
  exact ⟨⟨hp,by omega,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases'⟩,hbone⟩

theorem actual_ten_eighteen_nongrowing_growing_history
    (t L d a b : Nat) (e : Nat → Nat) (hL : 7 ≤ L)
    (hd : d < 2) (ha : a < 2) (hb : b < 2) (hab : a ≤ b)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) 4 = [10,18,9*a,1+2*d+9*b]) :
    TenEighteenNongrowingGrowingHistory t L d a b e := by
  exact refine_ten_eighteen_nongrowing_growing_history t L d a b e
    (actual_ten_eighteen_second_port_one_history t L d a b e hL hd ha hb hab he hp)

def TwelveOneSeventeenEarlierFurtherGrowingHistory
    (t L d : Nat) (e : Nat → Nat) : Prop :=
  wordPrefix (columnSum e L) 4 = [12,1,17,9*d] ∧ 9 ≤ L ∧
    ∃ f K, Canonical (orbit 196 (t-1)) f K ∧ K = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum e L i) ∧
      DecimalDigits.carry (columnSum f K) K = 0 ∧
      wordPrefix (columnSum f K) 4 = [6,0,18,9+5*d] ∧
      TwelveOneSeventeenNongrowingPorts (columnSum f K) K d ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧ H = K ∧
        nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum f K i) ∧
        DecimalDigits.carry (columnSum g H) H = 0 ∧
        wordPrefix (columnSum g H) 4 = [3,0,9,4+3*d] ∧
        SixZeroEighteenNongrowingPorts (columnSum g H) H d ∧
        ∃ h J, Canonical (orbit 196 (t-3)) h J ∧ J = H ∧
          nextWidth (columnSum h J) J = H ∧
          (∀ i, i < H → nextColumns (columnSum h J) J i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h J) J = 0 ∧
          wordPrefix (columnSum h J) 4 = [1,10,9,1+2*d] ∧
          ThreeZeroNineNongrowingPorts (columnSum h J) J d ∧
          ∃ k M, Canonical (orbit 196 (t-4)) k M ∧ M+1 = J ∧ 7 ≤ M ∧
            nextWidth (columnSum k M) M = J ∧
            (∀ i, i < J → nextColumns (columnSum k M) M i = columnSum h J i) ∧
            DecimalDigits.carry (columnSum k M) M = 1 ∧
            ∃ a b n, FiveTwelveGrowingPorts (columnSum k M) M 1 a b n ∧
              wordPrefix (columnSum k M) 4 = [10,18,9*a,1+2*d+9*b] ∧
              DecimalDigits.carry (columnSum k M) 4 = b ∧ a ≤ b ∧
              (M = 7 → b = 1) ∧
              TenEighteenNongrowingGrowingHistory (t-4) M d a b k ∧
              (d = 0 → 9 ≤ L)

/-- Refine the identical R21 E row and retain every earlier column map and port. -/
theorem refine_twelve_one_seventeen_earlier_further_growing_history
    (t L d : Nat) (e : Nat → Nat)
    (history : TwelveOneSeventeenEarlierPortOneHistory t L d e) :
    TwelveOneSeventeenEarlierFurtherGrowingHistory t L d e := by
  obtain ⟨hp,hL,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext,hwidth⟩ := history
  have hnext' := refine_ten_eighteen_nongrowing_growing_history (t-4) M d a b k hnext
  have hM8 := hnext'.2.1
  exact ⟨hp,by omega,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext',hwidth⟩

theorem twelve_one_seventeen_earlier_further_growing_preserves_port_one_history
    (t L d : Nat) (e : Nat → Nat)
    (history : TwelveOneSeventeenEarlierFurtherGrowingHistory t L d e) :
    TwelveOneSeventeenEarlierPortOneHistory t L d e := by
  obtain ⟨hp,hL,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext,hwidth⟩ := history
  have hnext' := ten_eighteen_nongrowing_growing_preserves_second_port_one_history
    (t-4) M d a b k hnext
  exact ⟨hp,by omega,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext',hwidth⟩

theorem actual_twelve_one_seventeen_earlier_further_growing_history
    (t L d : Nat) (e : Nat → Nat) (hL : 7 ≤ L) (hd : d < 2)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) 4 = [12,1,17,9*d]) :
    TwelveOneSeventeenEarlierFurtherGrowingHistory t L d e := by
  exact refine_twelve_one_seventeen_earlier_further_growing_history t L d e
    (actual_twelve_one_seventeen_earlier_port_one_history t L d e hL hd he hp)

def TwelveSeventeenSeventeenEarlierNongrowingGrowingSourcesHistory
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
              (r = 0 → 9 ≤ J) ∧
              (r = 0 → TwelveOneSeventeenEarlierFurtherGrowingHistory (t-3) J 1 g) ∧
              (r = 1 → TwelveOneSeventeenEarlierFurtherGrowingHistory (t-3) J c g)

/-- Original r0 and r1/c1 remain distinct; each supplied g,J is refined in place. -/
theorem refine_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierNongrowingSecondPortHistory t L r d) :
    TwelveSeventeenSeventeenEarlierNongrowingGrowingSourcesHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero,hone⟩ := history
  have hzero' : r = 0 → TwelveOneSeventeenEarlierFurtherGrowingHistory (t-3) J 1 g := by
    intro hr0
    exact refine_twelve_one_seventeen_earlier_further_growing_history (t-3) J 1 g (hzero hr0)
  have hone' : r = 1 → TwelveOneSeventeenEarlierFurtherGrowingHistory (t-3) J c g := by
    intro hr1
    exact refine_twelve_one_seventeen_earlier_further_growing_history (t-3) J c g (hone hr1)
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero',hone'⟩

theorem twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_preserves_earlier_nongrowing_second_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierNongrowingGrowingSourcesHistory t L r d) :
    TwelveSeventeenSeventeenEarlierNongrowingSecondPortHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero,hone⟩ := history
  have hzero' : r = 0 → TwelveOneSeventeenEarlierPortOneHistory (t-3) J 1 g := by
    intro hr0
    exact twelve_one_seventeen_earlier_further_growing_preserves_port_one_history
      (t-3) J 1 g (hzero hr0)
  have hone' : r = 1 → TwelveOneSeventeenEarlierPortOneHistory (t-3) J c g := by
    intro hr1
    exact twelve_one_seventeen_earlier_further_growing_preserves_port_one_history
      (t-3) J c g (hone hr1)
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero',hone'⟩

theorem actual_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,17,17,11+3*r]) :
    TwelveSeventeenSeventeenEarlierNongrowingGrowingSourcesHistory t L r d := by
  exact refine_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history t L r d
    (actual_twelve_seventeen_seventeen_earlier_nongrowing_second_port_history
      t L r d hL hr hd hp)

def FourteenSevenEightNextNongrowingGrowingSourcesHistory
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
              TwelveSeventeenSeventeenEarlierNongrowingGrowingSourcesHistory (t-3) J r g

theorem refine_fourteen_seven_eight_next_nongrowing_growing_sources_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextNongrowingSecondPortHistory t L r d) :
    FourteenSevenEightNextNongrowingGrowingSourcesHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hnew := refine_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hnew⟩

theorem fourteen_seven_eight_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextNongrowingGrowingSourcesHistory t L r d) :
    FourteenSevenEightNextNongrowingSecondPortHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hprior := twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_preserves_earlier_nongrowing_second_port_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hprior⟩

theorem actual_fourteen_seven_eight_next_nongrowing_growing_sources_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,6+9*r]) :
    FourteenSevenEightNextNongrowingGrowingSourcesHistory t L r d := by
  exact refine_fourteen_seven_eight_next_nongrowing_growing_sources_history t L r d
    (actual_fourteen_seven_eight_next_nongrowing_second_port_history t L r d hL hr hd hp)

def ElevenFiveTwelveSmallNextNongrowingGrowingSourcesHistory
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
          (u = 0 → FourteenSevenEightNextNongrowingGrowingSourcesHistory (t-2) H r f)

theorem refine_eleven_five_twelve_small_next_nongrowing_growing_sources_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextNongrowingSecondPortHistory t L p d) :
    ElevenFiveTwelveSmallNextNongrowingGrowingSourcesHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hnew : u = 0 → FourteenSevenEightNextNongrowingGrowingSourcesHistory (t-2) H r f := by
    intro hu0
    exact refine_fourteen_seven_eight_next_nongrowing_growing_sources_history (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnew⟩

theorem eleven_five_twelve_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextNongrowingGrowingSourcesHistory t L p d) :
    ElevenFiveTwelveSmallNextNongrowingSecondPortHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hprior : u = 0 → FourteenSevenEightNextNongrowingSecondPortHistory (t-2) H r f := by
    intro hu0
    exact fourteen_seven_eight_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
      (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hprior⟩

theorem actual_eleven_five_twelve_small_next_nongrowing_growing_sources_history
    (t L p : Nat) (d : Nat → Nat) (hL : 9 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,5+9*p,12,9]) :
    ElevenFiveTwelveSmallNextNongrowingGrowingSourcesHistory t L p d := by
  exact refine_eleven_five_twelve_small_next_nongrowing_growing_sources_history t L p d
    (actual_eleven_five_twelve_small_next_nongrowing_second_port_history t L p d hL hpbit hd hp)

def NineNineThirteenSmallNextNongrowingGrowingSourcesHistory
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
            ElevenFiveTwelveSmallNextNongrowingGrowingSourcesHistory (t-3) J p g

theorem refine_nine_nine_thirteen_small_next_nongrowing_growing_sources_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextNongrowingSecondPortHistory t L c a d) :
    NineNineThirteenSmallNextNongrowingGrowingSourcesHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hprior⟩ := history
  have hnew := refine_eleven_five_twelve_small_next_nongrowing_growing_sources_history
    (t-3) J p g hprior
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩

theorem nine_nine_thirteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextNongrowingGrowingSourcesHistory t L c a d) :
    NineNineThirteenSmallNextNongrowingSecondPortHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩ := history
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,
    eleven_five_twelve_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history (t-3) J p g hnew⟩

theorem actual_nine_nine_thirteen_small_next_nongrowing_growing_sources_history
    (t L c a : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hc : c < 2) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a]) :
    NineNineThirteenSmallNextNongrowingGrowingSourcesHistory t L c a d := by
  exact refine_nine_nine_thirteen_small_next_nongrowing_growing_sources_history t L c a d
    (actual_nine_nine_thirteen_small_next_nongrowing_second_port_history t L c a d hL hc ha hd hp)

def SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory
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
                    NineNineThirteenSmallNextNongrowingGrowingSourcesHistory (t-6) P c a w

theorem refine_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextNongrowingSecondPortHistory t L c d) :
    SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩ := history
  have hnew := refine_nine_nine_thirteen_small_next_nongrowing_growing_sources_history (t-6) P c a w hprior
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩

theorem sixteen_ten_sixteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory t L c d) :
    SixteenTenSixteenSmallNextNongrowingSecondPortHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩ := history
  have hprior := nine_nine_thirteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history (t-6) P c a w hnew
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩

theorem actual_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,16,3+9*c]) :
    SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory t L c d := by
  exact refine_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history t L c d
    (actual_sixteen_ten_sixteen_small_next_nongrowing_second_port_history t L c d hL hc hd hp)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                                  SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory (t-12) V c a6))

theorem refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory t L d := by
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
                                                  SixteenTenSixteenSmallNextNongrowingGrowingSourcesHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hpreviousNext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,_hwidth,hprior⟩ := hrestriction hguard
    have hnew := refine_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history (t-12) V c a6 hprior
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

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortHistory t L d := by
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
                                                  SixteenTenSixteenSmallNextNongrowingSecondPortHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hnext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,hwidth,hnew⟩ := hrestriction hguard
    exact ⟨c,n,hnewports,hnewsource,by omega,
      sixteen_ten_sixteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history (t-12) V c a6 hnew⟩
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

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_history_preserves_prior_nongrowing_second_port_history
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_history_preserves_prior_nongrowing_second_port_history u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_six_eight_eight_history_preserves_prior_nongrowing_second_port_history
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_history_preserves_prior_nongrowing_second_port_history
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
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
                HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingGrowingSourcesGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_second_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms one_four_sixteen_growing_impossible
#print axioms actual_one_four_sixteen_impossible
#print axioms two_nine_twelve_nongrowing_source
#print axioms eleven_sixteen_nongrowing_source
#print axioms actual_eleven_sixteen_impossible
#print axioms actual_eleven_seven_port_zero
#print axioms two_nine_growing_shape
#print axioms two_nine_growing_source_width
#print axioms actual_two_nine_shape_growing_history
#print axioms two_nine_actual_growing_history_width
#print axioms refine_ten_eighteen_nongrowing_growing_history
#print axioms ten_eighteen_nongrowing_growing_preserves_second_port_one_history
#print axioms actual_ten_eighteen_nongrowing_growing_history
#print axioms refine_twelve_one_seventeen_earlier_further_growing_history
#print axioms twelve_one_seventeen_earlier_further_growing_preserves_port_one_history
#print axioms actual_twelve_one_seventeen_earlier_further_growing_history
#print axioms refine_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history
#print axioms twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_preserves_earlier_nongrowing_second_port_history
#print axioms actual_twelve_seventeen_seventeen_earlier_nongrowing_growing_sources_history
#print axioms refine_fourteen_seven_eight_next_nongrowing_growing_sources_history
#print axioms fourteen_seven_eight_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
#print axioms actual_fourteen_seven_eight_next_nongrowing_growing_sources_history
#print axioms refine_eleven_five_twelve_small_next_nongrowing_growing_sources_history
#print axioms eleven_five_twelve_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
#print axioms actual_eleven_five_twelve_small_next_nongrowing_growing_sources_history
#print axioms refine_nine_nine_thirteen_small_next_nongrowing_growing_sources_history
#print axioms nine_nine_thirteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
#print axioms actual_nine_nine_thirteen_small_next_nongrowing_growing_sources_history
#print axioms refine_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history
#print axioms sixteen_ten_sixteen_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
#print axioms actual_sixteen_ten_sixteen_small_next_nongrowing_growing_sources_history
#print axioms refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_preserves_prior_nongrowing_second_port_history
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_history_preserves_prior_nongrowing_second_port_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_six_eight_eight_history_preserves_prior_nongrowing_second_port_history
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_growing_sources_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources
