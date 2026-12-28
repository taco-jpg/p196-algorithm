import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenAncestry

/-!
Refine the SAME retained source-fourteen ancestry at its terminal-nine boundary.
The new local obstruction excludes only the R25 case p=1,z=0,r=0.
Every other bit case, canonical witness, width equation, forward column map
and original terminal port remains in the strengthened history.
The source reuses the existing actual [3,4] and seven-high incoming-mode lemmas.
Thirteen private structural/numeric helpers are exact attributed copies from
the complete parent API. No inverse search, execution or global resolution
is claimed; this source and unexecuted ancestors remain strict pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenBoundary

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
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory (growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape (growing_actual_plus_nine_balance growing_actual_minus_one_balance)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort (FiveTwelveGrowingPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenAncestry
open Actual196SevenHighIncomingGrowth (actual_seven_high_growing_predecessor)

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

private theorem nongrowing_eighteen_source
    (a x y z : Nat) (ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hy : SevenColumn.carry a z = y)
    (hv : 18 = lowDigit a x + lowDigit a z) :
    a = 10*y+(18-x)/2 ∧ z = (18-x)%2 ∧ SevenColumn.carry a x = y := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem actual_width_five_three
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The SAME next reverse port gives source one before a third output at most eleven. -/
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

/-- Reuse the existing actual [3,4] mode theorem on the supplied canonical row. -/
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

/-- Both bit values use the same second reverse port; the plus-nine boundary is explicit. -/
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

/-- The public seven-high theorem rules out the alternative nongrowing mode first. -/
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

/-- The nongrowing inverse is unique here; none of these three outputs is nine. -/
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

/-- The same nongrowing ancestor would have the excluded actual prefix [3,4,14]. -/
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

/-- Source nine has lower carry one and reverse carry zero; its next reverse port is zero. -/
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

/-- The second output eighteen and final output nine use their exact boundary lemmas. -/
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

/-- Width five is excluded on the SAME source before its genuine backward steps. -/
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

/-- Remove only the special actual source [12,18,16,9]; all other R25 cases remain. -/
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

def ThreeTenPlusBoundaryCases
    (q : Nat → Nat) (p z r a b c n : Nat) : Prop :=
  ThreeTenPlusGrowingCases q p z r a b c n ∧ (p = 1 → z = 1 ∨ r = 1)

def ThreeTenPlusBoundaryHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ a b c n, FiveTwelveGrowingPorts (columnSum e K) K a b c n ∧
        ThreeTenPlusBoundaryCases (columnSum e K) p z r a b c n

theorem refine_three_ten_plus_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : ThreeTenPlusGrowingHistory t L p z r d) :
    ThreeTenPlusBoundaryHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hK,hwidth,hcols,ho,a,b,c,n,hports,hcases⟩ := history
  have hrestriction := actual_three_ten_plus_boundary (t-1) K p z r a b c n e hK he hcases
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hK,hwidth,hcols,ho,a,b,c,n,hports,hcases,hrestriction⟩

theorem three_ten_plus_boundary_preserves_growing_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : ThreeTenPlusBoundaryHistory t L p z r d) :
    ThreeTenPlusGrowingHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hK,hwidth,hcols,ho,a,b,c,n,hports,hcases,_hrestriction⟩ := history
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hK,hwidth,hcols,ho,a,b,c,n,hports,hcases⟩

theorem actual_three_ten_plus_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [3,10+2*p,11+5*p+2*z,6+5*z+2*r]) :
    ThreeTenPlusBoundaryHistory t L p z r d := by
  exact refine_three_ten_plus_boundary_history t L p z r d
    (actual_three_ten_plus_growing_history t L p z r d hL hpbit hzbit hrbit hd hp)

def SevenOnePlusBoundaryHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 =
    [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [3,10+2*p,11+5*p+2*z,6+5*z+2*r] ∧
      SevenOnePlusNongrowingPorts (columnSum e K) K p z r ∧
      ThreeTenPlusBoundaryHistory (t-1) K p z r e

theorem refine_seven_one_plus_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : SevenOnePlusEarlierHistory t L p z r d) :
    SevenOnePlusBoundaryHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_three_ten_plus_boundary_history (t-1) K p z r e hnext
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem seven_one_plus_boundary_preserves_earlier_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : SevenOnePlusBoundaryHistory t L p z r d) :
    SevenOnePlusEarlierHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := three_ten_plus_boundary_preserves_growing_history (t-1) K p z r e hnext
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_seven_one_plus_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r]) :
    SevenOnePlusBoundaryHistory t L p z r d := by
  exact refine_seven_one_plus_boundary_history t L p z r d
    (actual_seven_one_plus_earlier_history t L p z r d hL hpbit hzbit hrbit hd hp)

def FourteenTwoBoundaryHistory
    (t L p z r : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
    6 ≤ L ∧ p < 2 ∧ z < 2 ∧ r < 2 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 =
        [7,1+4*p,3+5*z+10*p,FourteenTwoFourth p z r] ∧
      FourteenTwoNongrowingPorts (columnSum e K) K p z r ∧
      SevenOnePlusBoundaryHistory (t-1) K p z r e

theorem refine_fourteen_two_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : FourteenTwoEarlierHistory t L p z r d) :
    FourteenTwoBoundaryHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_seven_one_plus_boundary_history (t-1) K p z r e hnext
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem fourteen_two_boundary_preserves_earlier_history
    (t L p z r : Nat) (d : Nat → Nat)
    (history : FourteenTwoBoundaryHistory t L p z r d) :
    FourteenTwoEarlierHistory t L p z r d := by
  obtain ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := seven_one_plus_boundary_preserves_earlier_history (t-1) K p z r e hnext
  exact ⟨hp,hL,hpb,hzb,hrb,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem fourteen_two_boundary_bit_restriction
    (t L p z r : Nat) (d : Nat → Nat)
    (history : FourteenTwoBoundaryHistory t L p z r d) :
    p = 1 → z = 1 ∨ r = 1 := by
  obtain ⟨_hp,_hL,_hpb,_hzb,_hrb,_e,_K,_he,_hKL,_hwidth,_hcols,_ho,_hsource,_hports,hnext⟩ := history
  obtain ⟨_hp1,_hL1,_hpb1,_hzb1,_hrb1,_f,_H,_hf,_hHK,_hfw,_hfc,_hfo,_hfp,_hfports,hlast⟩ := hnext
  obtain ⟨_hp2,_hL2,_hpb2,_hzb2,_hrb2,_g,_J,_hg,_hJH,_hJ,_hgw,_hgc,_hgo,
    _a,_b,_c,_n,_hgports,_hcases,hrestriction⟩ := hlast
  exact hrestriction

theorem actual_fourteen_two_boundary_history
    (t L p z r : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hpbit : p < 2) (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,2+9*p,7+9*z,7+9*r]) :
    FourteenTwoBoundaryHistory t L p z r d := by
  exact refine_fourteen_two_boundary_history t L p z r d
    (actual_fourteen_two_earlier_history t L p z r d hL hpbit hzbit hrbit hd hp)

def FiveSevenNineFourteenBoundaryHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [5,7,9,14] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 6 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4 = r ∧
        wordPrefix (columnSum e K) 4 = [14,2+9*p,7+9*z,7+9*r] ∧
        (K = 6 → z = r ∧ n = p) ∧ (K = 7 → r = 1 ∧ n = z) ∧
        FourteenTwoBoundaryHistory (t-1) K p z r e ∧
        (K = 6 → p = 0 ∧ z = 1 ∧ r = 1 ∧ n = 0)

theorem refine_five_seven_nine_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSevenNineFourteenEarlierHistory t L d) :
    FiveSevenNineFourteenBoundaryHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,hearlier,hsmall⟩ := history
  have hboundary := refine_fourteen_two_boundary_history (t-1) K p z r e hearlier
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,hboundary,hsmall⟩

theorem five_seven_nine_fourteen_boundary_preserves_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSevenNineFourteenBoundaryHistory t L d) :
    FiveSevenNineFourteenEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,hboundary,hsmall⟩ := history
  have hearlier := fourteen_two_boundary_preserves_earlier_history (t-1) K p z r e hboundary
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,h6,h7,hearlier,hsmall⟩

theorem actual_five_seven_nine_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,7,9,14]) :
    FiveSevenNineFourteenBoundaryHistory t L d := by
  exact refine_five_seven_nine_fourteen_boundary_history t L d
    (actual_five_seven_nine_fourteen_earlier_history t L d hL hd hp)

def TenFifteenNineBoundaryHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [10,15,9,8] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,7,9,14] ∧
      FiveSevenNineNongrowingPorts (columnSum e K) K ∧
      FiveSevenNineFourteenBoundaryHistory (t-1) K e

theorem refine_ten_fifteen_nine_boundary_history
    (t L : Nat) (d : Nat → Nat)
    (history : TenFifteenNineEarlierHistory t L d) :
    TenFifteenNineBoundaryHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_five_seven_nine_fourteen_boundary_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem ten_fifteen_nine_boundary_preserves_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : TenFifteenNineBoundaryHistory t L d) :
    TenFifteenNineEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := five_seven_nine_fourteen_boundary_preserves_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_ten_fifteen_nine_boundary_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,15,9,8]) :
    TenFifteenNineBoundaryHistory t L d := by
  exact refine_ten_fifteen_nine_boundary_history t L d
    (actual_ten_fifteen_nine_earlier_history t L d hL hd hp)

def OneSevenFiveEighteenBoundaryHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [1,7,5,18] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ n, OneSevenFiveGrowingPorts (columnSum e K) K n ∧
        wordPrefix (columnSum e K) 4 = [10,15,9,8] ∧ (K = 7 → n = 1) ∧
        TenFifteenNineBoundaryHistory (t-1) K e

theorem refine_one_seven_five_eighteen_boundary_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenEarlierHistory t L d) :
    OneSevenFiveEighteenBoundaryHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext⟩ := history
  have hnext' := refine_ten_fifteen_nine_boundary_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext'⟩

theorem one_seven_five_eighteen_boundary_preserves_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneSevenFiveEighteenBoundaryHistory t L d) :
    OneSevenFiveEighteenEarlierHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext⟩ := history
  have hnext' := ten_fifteen_nine_boundary_preserves_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,n,hports,hsource,hcenter,hnext'⟩

theorem actual_one_seven_five_eighteen_boundary_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,7,5,18]) :
    OneSevenFiveEighteenBoundaryHistory t L d := by
  exact refine_one_seven_five_eighteen_boundary_history t L d
    (actual_one_seven_five_eighteen_earlier_history t L d hL hd hp)

def TwoFourteenBoundaryIncomingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,14,11,17] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,7,5,18] ∧
      TwoFourteenNongrowingPorts (columnSum e K) K ∧
      OneSevenFiveEighteenBoundaryHistory (t-1) K e

theorem refine_two_fourteen_boundary_incoming_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenEarlierIncomingHistory t L d) :
    TwoFourteenBoundaryIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := refine_one_seven_five_eighteen_boundary_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem two_fourteen_boundary_incoming_preserves_earlier_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoFourteenBoundaryIncomingHistory t L d) :
    TwoFourteenEarlierIncomingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext⟩ := history
  have hnext' := one_seven_five_eighteen_boundary_preserves_earlier_history (t-1) K e hnext
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,hnext'⟩

theorem actual_two_fourteen_boundary_incoming_history
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,14,11,17]) :
    TwoFourteenBoundaryIncomingHistory t L d := by
  exact refine_two_fourteen_boundary_incoming_history t L d
    (actual_two_fourteen_earlier_incoming_history t L d hL hd hp)

def FiveNineBothBoundaryIncomingHistories
    (t L d a b : Nat) (g : Nat → Nat) : Prop :=
  (1 ≤ d+b ∧ wordPrefix (columnSum g L) 4 = [2,9,10+2*a,2*b+5*a] ∧
    FiveNineSourceNinePorts (columnSum g L) L d a b ∧
    TwoNineActualGrowingHistory t L a g) ∨
  (a = 1 ∧ b = 1 ∧ wordPrefix (columnSum g L) 4 = [2,14,11,17] ∧
    FiveNineSourceFourteenPorts (columnSum g L) L d ∧
    TwoFourteenBoundaryIncomingHistory t L g)

theorem refine_five_nine_both_boundary_incoming_histories
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineBothEarlierIncomingHistories t L d a b g) :
    FiveNineBothBoundaryIncomingHistories t L d a b g := by
  rcases history with hnine | hfourteen
  · exact Or.inl hnine
  · obtain ⟨ha,hb,hp,hports,hnext⟩ := hfourteen
    exact Or.inr ⟨ha,hb,hp,hports,refine_two_fourteen_boundary_incoming_history t L g hnext⟩

theorem five_nine_both_boundary_incoming_preserves_earlier_histories
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineBothBoundaryIncomingHistories t L d a b g) :
    FiveNineBothEarlierIncomingHistories t L d a b g := by
  rcases history with hnine | hfourteen
  · exact Or.inl hnine
  · obtain ⟨ha,hb,hp,hports,hnext⟩ := hfourteen
    exact Or.inr ⟨ha,hb,hp,hports,two_fourteen_boundary_incoming_preserves_earlier_history t L g hnext⟩

def TenEighteenNongrowingFourteenBoundaryHistory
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
        FiveNineBothBoundaryIncomingHistories (t-2) H d a b g

theorem refine_ten_eighteen_nongrowing_fourteen_boundary_history
    (t L d a b : Nat) (e : Nat → Nat)
    (history : TenEighteenNongrowingFourteenAncestryHistory t L d a b e) :
    TenEighteenNongrowingFourteenBoundaryHistory t L d a b e := by
  obtain ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases⟩ := history
  have hcases' := refine_five_nine_both_boundary_incoming_histories (t-2) H d a b g hcases
  exact ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases'⟩

theorem ten_eighteen_nongrowing_fourteen_boundary_preserves_fourteen_ancestry_history
    (t L d a b : Nat) (e : Nat → Nat)
    (history : TenEighteenNongrowingFourteenBoundaryHistory t L d a b e) :
    TenEighteenNongrowingFourteenAncestryHistory t L d a b e := by
  obtain ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases⟩ := history
  have hcases' := five_nine_both_boundary_incoming_preserves_earlier_histories (t-2) H d a b g hcases
  exact ⟨hp,hL,hd,ha,hb,hab,hpositive,hcenterD,hcenterA,hbone,hzeroWidth,
    f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hcases'⟩

theorem actual_ten_eighteen_nongrowing_fourteen_boundary_history
    (t L d a b : Nat) (e : Nat → Nat) (hL : 7 ≤ L)
    (hd : d < 2) (ha : a < 2) (hb : b < 2) (hab : a ≤ b)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) 4 = [10,18,9*a,1+2*d+9*b]) :
    TenEighteenNongrowingFourteenBoundaryHistory t L d a b e := by
  exact refine_ten_eighteen_nongrowing_fourteen_boundary_history t L d a b e
    (actual_ten_eighteen_nongrowing_fourteen_ancestry_history t L d a b e hL hd ha hb hab he hp)

def TwelveOneSeventeenEarlierFourteenBoundaryHistory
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
              TenEighteenNongrowingFourteenBoundaryHistory (t-4) M d a b k ∧
              (d = 0 → 9 ≤ L)

theorem refine_twelve_one_seventeen_earlier_fourteen_boundary_history
    (t L d : Nat) (e : Nat → Nat)
    (history : TwelveOneSeventeenEarlierFourteenAncestryHistory t L d e) :
    TwelveOneSeventeenEarlierFourteenBoundaryHistory t L d e := by
  obtain ⟨hp,hL,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext,hwidth⟩ := history
  have hnext' := refine_ten_eighteen_nongrowing_fourteen_boundary_history (t-4) M d a b k hnext
  have hM8 := hnext'.2.1
  exact ⟨hp,by omega,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext',hwidth⟩

theorem twelve_one_seventeen_earlier_fourteen_boundary_preserves_fourteen_ancestry_history
    (t L d : Nat) (e : Nat → Nat)
    (history : TwelveOneSeventeenEarlierFourteenBoundaryHistory t L d e) :
    TwelveOneSeventeenEarlierFourteenAncestryHistory t L d e := by
  obtain ⟨hp,hL,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext,hwidth⟩ := history
  have hnext' := ten_eighteen_nongrowing_fourteen_boundary_preserves_fourteen_ancestry_history
    (t-4) M d a b k hnext
  exact ⟨hp,by omega,f,K,hf,hKL,hfw,hfc,hfo,hfp,hfports,
    g,H,hg,hHK,hgw,hgc,hgo,hgp,hgports,
    h,J,hh,hJH,hhw,hhc,hho,hhp,hhports,
    k,M,hk,hMJ,hM7,hkw,hkc,hko,a,b,n,hkports,hkp,hkc4,hab,hcenter,hnext',hwidth⟩

theorem actual_twelve_one_seventeen_earlier_fourteen_boundary_history
    (t L d : Nat) (e : Nat → Nat) (hL : 7 ≤ L) (hd : d < 2)
    (he : Canonical (orbit 196 t) e L)
    (hp : wordPrefix (columnSum e L) 4 = [12,1,17,9*d]) :
    TwelveOneSeventeenEarlierFourteenBoundaryHistory t L d e := by
  exact refine_twelve_one_seventeen_earlier_fourteen_boundary_history t L d e
    (actual_twelve_one_seventeen_earlier_fourteen_ancestry_history t L d e hL hd he hp)

def TwelveSeventeenSeventeenEarlierNongrowingFourteenBoundaryHistory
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
              (r = 0 → TwelveOneSeventeenEarlierFourteenBoundaryHistory (t-3) J 1 g) ∧
              (r = 1 → TwelveOneSeventeenEarlierFourteenBoundaryHistory (t-3) J c g)

theorem refine_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierNongrowingFourteenAncestryHistory t L r d) :
    TwelveSeventeenSeventeenEarlierNongrowingFourteenBoundaryHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero,hone⟩ := history
  have hzero' : r = 0 → TwelveOneSeventeenEarlierFourteenBoundaryHistory (t-3) J 1 g := by
    intro hr0
    exact refine_twelve_one_seventeen_earlier_fourteen_boundary_history (t-3) J 1 g (hzero hr0)
  have hone' : r = 1 → TwelveOneSeventeenEarlierFourteenBoundaryHistory (t-3) J c g := by
    intro hr1
    exact refine_twelve_one_seventeen_earlier_fourteen_boundary_history (t-3) J c g (hone hr1)
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero',hone'⟩

theorem twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_preserves_earlier_nongrowing_fourteen_ancestry_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveSeventeenSeventeenEarlierNongrowingFourteenBoundaryHistory t L r d) :
    TwelveSeventeenSeventeenEarlierNongrowingFourteenAncestryHistory t L r d := by
  obtain ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero,hone⟩ := history
  have hzero' : r = 0 → TwelveOneSeventeenEarlierFourteenAncestryHistory (t-3) J 1 g := by
    intro hr0
    exact twelve_one_seventeen_earlier_fourteen_boundary_preserves_fourteen_ancestry_history
      (t-3) J 1 g (hzero hr0)
  have hone' : r = 1 → TwelveOneSeventeenEarlierFourteenAncestryHistory (t-3) J c g := by
    intro hr1
    exact twelve_one_seventeen_earlier_fourteen_boundary_preserves_fourteen_ancestry_history
      (t-3) J c g (hone hr1)
  exact ⟨hp,hL,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ7,hgw,hgc,hgo,p,b,c,n,hgports,hcases,hpzero,hbone,hwidth,hzero',hone'⟩

theorem actual_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,17,17,11+3*r]) :
    TwelveSeventeenSeventeenEarlierNongrowingFourteenBoundaryHistory t L r d := by
  exact refine_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history t L r d
    (actual_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_history
      t L r d hL hr hd hp)

def FourteenSevenEightNextNongrowingFourteenBoundaryHistory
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
              TwelveSeventeenSeventeenEarlierNongrowingFourteenBoundaryHistory (t-3) J r g

theorem refine_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextNongrowingFourteenAncestryHistory t L r d) :
    FourteenSevenEightNextNongrowingFourteenBoundaryHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hnew := refine_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hnew⟩

theorem fourteen_seven_eight_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
    (t L r : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightNextNongrowingFourteenBoundaryHistory t L r d) :
    FourteenSevenEightNextNongrowingFourteenAncestryHistory t L r d := by
  obtain ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hmore⟩ := history
  have hprior := twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_preserves_earlier_nongrowing_fourteen_ancestry_history
    (t-3) J r g hmore
  exact ⟨hp,hL9,e,K,he,hKL,hew,hec,heo,hep,heports,
    f,H,hf,hHK,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJH,hJ8,hgw,hgc,hgo,hgbase,a,b,c,n,hgports,hgc4,hgp,haone,hbone,hcone,hprior⟩

theorem actual_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history
    (t L r : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,6+9*r]) :
    FourteenSevenEightNextNongrowingFourteenBoundaryHistory t L r d := by
  exact refine_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history t L r d
    (actual_fourteen_seven_eight_next_nongrowing_fourteen_ancestry_history t L r d hL hr hd hp)

def ElevenFiveTwelveSmallNextNongrowingFourteenBoundaryHistory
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
          (u = 0 → FourteenSevenEightNextNongrowingFourteenBoundaryHistory (t-2) H r f)

theorem refine_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextNongrowingFourteenAncestryHistory t L p d) :
    ElevenFiveTwelveSmallNextNongrowingFourteenBoundaryHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hnew : u = 0 → FourteenSevenEightNextNongrowingFourteenBoundaryHistory (t-2) H r f := by
    intro hu0
    exact refine_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnew⟩

theorem eleven_five_twelve_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
    (t L p : Nat) (d : Nat → Nat)
    (history : ElevenFiveTwelveSmallNextNongrowingFourteenBoundaryHistory t L p d) :
    ElevenFiveTwelveSmallNextNongrowingFourteenAncestryHistory t L p d := by
  obtain ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hnext⟩ := history
  have hprior : u = 0 → FourteenSevenEightNextNongrowingFourteenAncestryHistory (t-2) H r f := by
    intro hu0
    exact fourteen_seven_eight_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
      (t-2) H r f (hnext hu0)
  exact ⟨hp,hpzero,e,K,he,hKL,hwidth,hcols,ho,hsource,hports,
    f,H,hf,hHK,hH8,hfw,hfc,hfo,u,z,r,n,hfports,hc4,hfsource,hzero,hprior⟩

theorem actual_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history
    (t L p : Nat) (d : Nat → Nat) (hL : 9 ≤ L) (hpbit : p < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,5+9*p,12,9]) :
    ElevenFiveTwelveSmallNextNongrowingFourteenBoundaryHistory t L p d := by
  exact refine_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history t L p d
    (actual_eleven_five_twelve_small_next_nongrowing_fourteen_ancestry_history t L p d hL hpbit hd hp)

def NineNineThirteenSmallNextNongrowingFourteenBoundaryHistory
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
            ElevenFiveTwelveSmallNextNongrowingFourteenBoundaryHistory (t-3) J p g

theorem refine_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextNongrowingFourteenAncestryHistory t L c a d) :
    NineNineThirteenSmallNextNongrowingFourteenBoundaryHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hprior⟩ := history
  have hnew := refine_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history
    (t-3) J p g hprior
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩

theorem nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
    (t L c a : Nat) (d : Nat → Nat)
    (history : NineNineThirteenSmallNextNongrowingFourteenBoundaryHistory t L c a d) :
    NineNineThirteenSmallNextNongrowingFourteenAncestryHistory t L c a d := by
  obtain ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,hnew⟩ := history
  exact ⟨hp,haone,hL10,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf,hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp,
    eleven_five_twelve_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history (t-3) J p g hnew⟩

theorem actual_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history
    (t L c a : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hc : c < 2) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a]) :
    NineNineThirteenSmallNextNongrowingFourteenBoundaryHistory t L c a d := by
  exact refine_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history t L c a d
    (actual_nine_nine_thirteen_small_next_nongrowing_fourteen_ancestry_history t L c a d hL hc ha hd hp)

def SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory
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
                    NineNineThirteenSmallNextNongrowingFourteenBoundaryHistory (t-6) P c a w

theorem refine_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextNongrowingFourteenAncestryHistory t L c d) :
    SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩ := history
  have hnew := refine_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history (t-6) P c a w hprior
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩

theorem sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory t L c d) :
    SixteenTenSixteenSmallNextNongrowingFourteenAncestryHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩ := history
  have hprior := nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history (t-6) P c a w hnew
  exact ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hprior⟩

theorem actual_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,16,3+9*c]) :
    SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory t L c d := by
  exact refine_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history t L c d
    (actual_sixteen_ten_sixteen_small_next_nongrowing_fourteen_ancestry_history t L c d hL hc hd hp)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                                  SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory (t-12) V c a6))

theorem refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory t L d := by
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
                                                  SixteenTenSixteenSmallNextNongrowingFourteenBoundaryHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hpreviousNext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,_hwidth,hprior⟩ := hrestriction hguard
    have hnew := refine_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history (t-12) V c a6 hprior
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

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryHistory t L d := by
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
                                                  SixteenTenSixteenSmallNextNongrowingFourteenAncestryHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hnext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,hwidth,hnew⟩ := hrestriction hguard
    exact ⟨c,n,hnewports,hnewsource,by omega,
      sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history (t-12) V c a6 hnew⟩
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

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_history_preserves_prior_nongrowing_fourteen_ancestry_history
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_history_preserves_prior_nongrowing_fourteen_ancestry_history u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_six_eight_eight_history_preserves_prior_nongrowing_fourteen_ancestry_history
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_history_preserves_prior_nongrowing_fourteen_ancestry_history
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenAncestryGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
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
                HighTerminalNongrowingRemainingGrowingZeroSmallNextNongrowingFourteenBoundaryGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_ancestry_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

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
#print axioms refine_three_ten_plus_boundary_history
#print axioms three_ten_plus_boundary_preserves_growing_history
#print axioms actual_three_ten_plus_boundary_history
#print axioms refine_seven_one_plus_boundary_history
#print axioms seven_one_plus_boundary_preserves_earlier_history
#print axioms actual_seven_one_plus_boundary_history
#print axioms refine_fourteen_two_boundary_history
#print axioms fourteen_two_boundary_preserves_earlier_history
#print axioms fourteen_two_boundary_bit_restriction
#print axioms actual_fourteen_two_boundary_history
#print axioms refine_five_seven_nine_fourteen_boundary_history
#print axioms five_seven_nine_fourteen_boundary_preserves_earlier_history
#print axioms actual_five_seven_nine_fourteen_boundary_history
#print axioms refine_ten_fifteen_nine_boundary_history
#print axioms ten_fifteen_nine_boundary_preserves_earlier_history
#print axioms actual_ten_fifteen_nine_boundary_history
#print axioms refine_one_seven_five_eighteen_boundary_history
#print axioms one_seven_five_eighteen_boundary_preserves_earlier_history
#print axioms actual_one_seven_five_eighteen_boundary_history
#print axioms refine_two_fourteen_boundary_incoming_history
#print axioms two_fourteen_boundary_incoming_preserves_earlier_history
#print axioms actual_two_fourteen_boundary_incoming_history
#print axioms refine_five_nine_both_boundary_incoming_histories
#print axioms five_nine_both_boundary_incoming_preserves_earlier_histories
#print axioms refine_ten_eighteen_nongrowing_fourteen_boundary_history
#print axioms ten_eighteen_nongrowing_fourteen_boundary_preserves_fourteen_ancestry_history
#print axioms actual_ten_eighteen_nongrowing_fourteen_boundary_history
#print axioms refine_twelve_one_seventeen_earlier_fourteen_boundary_history
#print axioms twelve_one_seventeen_earlier_fourteen_boundary_preserves_fourteen_ancestry_history
#print axioms actual_twelve_one_seventeen_earlier_fourteen_boundary_history
#print axioms refine_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history
#print axioms twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_preserves_earlier_nongrowing_fourteen_ancestry_history
#print axioms actual_twelve_seventeen_seventeen_earlier_nongrowing_fourteen_boundary_history
#print axioms refine_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history
#print axioms fourteen_seven_eight_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_fourteen_seven_eight_next_nongrowing_fourteen_boundary_history
#print axioms refine_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history
#print axioms eleven_five_twelve_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_eleven_five_twelve_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history
#print axioms nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_nine_nine_thirteen_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history
#print axioms sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_sixteen_ten_sixteen_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_history_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_six_eight_eight_history_preserves_prior_nongrowing_fourteen_ancestry_history
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_small_next_nongrowing_fourteen_boundary_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingFourteenBoundary
