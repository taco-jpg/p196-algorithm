import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort
import P196.Actual196ThreeElevenPredecessor

/-!
Restrict the same final growing predecessor retained by RemainingSecondPort.
The x=1 arms force the same first reverse port p=1. All three original
terminal alternatives remain explicit; x=0 is not excluded.
Reflection strengthens the same source width without increasing any age guard.
The accepted ThreeEleven predecessor theorem is reused, not re-proved.
All copied private utilities retain exact attribution and full defining bodies.
This source is pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingPort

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

private theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem nongrowing_nine_low_one_high_one
    (a k : Nat) (ha : a < 19) (hk : k < 2)
    (hy : SevenColumn.carry a k = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a k) :
    a = 14 ∧ k = 0 ∧ SevenColumn.carry a 1 = 1 := by
  have hkcase : k = 0 ∨ k = 1 := by omega
  rcases hkcase with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    refine ⟨?_,?_,?_⟩ <;> omega

/-- The output eighteen uses the next reverse port; its source-nine boundary
forces the following output below ten. -/
theorem three_eleven_eighteen_large_growing_impossible
    (u : Nat) (hu : 10 ≤ u) (s : List Nat)
    (h : OverflowTail [11,18,u] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,k,_s3,_hs3,_hc,hk,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨haeq,hlow⟩ := growing_source_balance 3 8 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hmodb := Nat.mod_add_div (b+z) 10
  have hmodprev := Nat.mod_add_div (8+9*z+w) 10
  have hmodbound := Nat.mod_lt (b+z) (by decide : 0 < 10)
  simp only [SevenColumn.carry] at hy2
  simp only [SevenColumn.lowDigit] at hv2
  have hz0 : z = 0 := by omega
  have hw1 : w = 1 := by omega
  have hb9 : b = 9 := by omega
  have hlow2 : SevenColumn.carry b (SevenColumn.carry a 1) = 0 := by
    rw [hlow,hz0,hb9]
    decide
  rw [hb9,hw1] at hy3
  simp only [SevenColumn.carry] at hy3
  have hk1 : k = 1 := by omega
  rw [hlow2,hb9,hk1] at hv3
  have hlast := Nat.mod_lt c (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv3
  omega

/-- Reuse the accepted complete [3,11] predecessor theorem on this exact row. -/
theorem actual_three_eleven_eighteen_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hu : 10 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,11,18,u]) : False := by
  obtain ⟨a,W,ha,_hl,huwidth⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ ha)
  rw [← hLW] at huwidth
  have ht : 2 ≤ t := by omega
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change columnSum d L 0 = 3 at h0
  change columnSum d L 1 = 11 at h1
  have htarget : Actual196ThreeElevenPredecessor.TargetPrefix (columnSum d L) :=
    ⟨h0,h1⟩
  obtain ⟨e,he,ho,hports,hcols⟩ :=
    Actual196ThreeElevenPredecessor.actual_three_eleven_before
      t L d ht (by omega) hd htarget
  let q := columnSum e (L-1)
  have hqa : Admissible (L-1) q := canonical_admissible _ _ _ he
  change DecimalDigits.carry q (L-1) = 1 at ho
  have hhead : q 0 = 12 := hports.1
  have hlow : SevenColumn.carry (q 0) 0 = 1 := by
    rw [hhead]
    decide
  have htail := actual_overflowTail q (L-1) 1 3 hqa
    (by decide) (by omega) ho
  have hidx : (L-1)-1+1 = L-1 := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q (L-1)) 1 3)
    (segment q 1 3) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hip := (image_four q (L-1) L d (by omega) hcols).trans hp
  have hrest := congrArg List.tail hip
  change segment (nextColumns q (L-1)) 1 3 = [11,18,u] at hrest
  rw [hrest,hlow,hhead] at htail
  exact three_eleven_eighteen_large_growing_impossible u hu _ htail

theorem seven_three_eighteen_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [3,18,u] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 7 1 3 a z (by decide) hz hy hv
  omega

/-- Both fourth-column cases are retained before the actual contradiction. -/
theorem seven_three_eighteen_nongrowing_source
    (u : Nat) (hu : u = 9 ∨ u = 14) (s : List Nat)
    (h : NoOverflow [7,3,18,u] s 0 0) :
    (u = 9 ∧ s = [3,11,18,14]) ∨
      (u = 14 ∧ s = [3,11,18,16]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz01 : z0 = 1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_eighteen_source a2 1 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 18 := by simpa using heq2
  have hz21 : z2 = 1 := by simpa using hport2
  rw [hlow2,hz21] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases hu with hu9 | hu14
  · rw [hu9] at hv3
    obtain ⟨h3,_hz30,_hlow3⟩ :=
      nongrowing_nine_low_one_high_one a3 z3 ha3 hz3 hy3 hv3
    cases tail3
    refine Or.inl ⟨hu9,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · rw [hu14] at hv3
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 14 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have h3 : a3 = 16 := by simpa using heq3
    cases tail3
    refine Or.inr ⟨hu14,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_seven_three_eighteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,3,18,u]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hlen : ([3,18,u] : List Nat).length+1 ≤ K := by
    change 4 ≤ K
    exact hK
  have ho := short_forward_nongrowing 7 [3,18,u] (by decide) (by decide)
    (seven_three_eighteen_growing_impossible u) q K ha hlen hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [7,3,18,u] ha hK ho hip
  rcases seven_three_eighteen_nongrowing_source u hu _ hno with
    ⟨_hu9,hsource⟩ | ⟨_hu14,hsource⟩
  · exact actual_three_eleven_eighteen_large_impossible (t-1) K 14 e
      (by omega) (by decide) he hsource
  · exact actual_three_eleven_eighteen_large_impossible (t-1) K 16 e
      (by omega) (by decide) he hsource

theorem fourteen_seven_seventeen_nongrowing_source
    (u : Nat) (hu : u = 0 ∨ u = 9) (s : List Nat)
    (h : NoOverflow [14,7,17,u] s 0 0) :
    (u = 0 ∧ s = [7,3,18,9]) ∨
      (u = 9 ∧ s = [7,3,18,14]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 3 := by simpa using heq1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 18 := by simpa using heq2
  have hz21 : z2 = 1 := by simpa using hport2
  rw [hlow2,hz21] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases hu with hu0 | hu9
  · rw [hu0] at hv3
    have hidlow := Nat.mod_add_div (a3+1) 10
    have hidupper := Nat.mod_add_div (a3+z3) 10
    simp only [SevenColumn.carry] at hy3
    simp only [SevenColumn.lowDigit] at hv3
    have h3 : a3 = 9 := by omega
    cases tail3
    refine Or.inl ⟨hu0,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · rw [hu9] at hv3
    obtain ⟨h3,_hz30,_hlow3⟩ :=
      nongrowing_nine_low_one_high_one a3 z3 ha3 hz3 hy3 hv3
    cases tail3
    refine Or.inr ⟨hu9,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- The zero output has lower port one and upper port zero on the same tail. -/
theorem fourteen_seven_eight_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [14,7,8,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz00 : z0 = 0 := by simpa using hport0
  rw [hlow0,hz00] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz11 : z1 = 1 := by simpa using hport1
  rw [hlow1,hz11] at tail1
  obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have hz20 : z2 = 0 := by simpa using hport2
  rw [hlow2,hz20] at tail2
  obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  have hidlow := Nat.mod_add_div (a3+1) 10
  have hidupper := Nat.mod_add_div (a3+z3) 10
  simp only [SevenColumn.carry] at hy3
  simp only [SevenColumn.lowDigit] at hv3
  omega

theorem actual_fourteen_seven_seventeen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hu : u = 0 ∨ u = 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,17,u]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [14,7,17,u] ha hK ho hip
  rcases fourteen_seven_seventeen_nongrowing_source u hu _ hno with
    ⟨_hu0,hsource⟩ | ⟨_hu9,hsource⟩
  · exact actual_seven_three_eighteen_impossible (t-1) K 9 e
      (by omega) (Or.inl rfl) he hsource
  · exact actual_seven_three_eighteen_impossible (t-1) K 14 e
      (by omega) (Or.inr rfl) he hsource

theorem actual_fourteen_seven_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,0]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hno := nongrowing_prefix q K 4 [14,7,8,0] ha hK ho hip
  exact fourteen_seven_eight_zero_nongrowing_impossible _ hno

/-- No new predecessor replaces the supplied final actual row. -/
theorem remaining_second_port_high_first_one
    (t L v x y k p z r n : Nat) (d : Nat → Nat) (e : Nat → Nat)
    (hL : 5 ≤ L) (he : Canonical (orbit 196 t) e L)
    (hports : FiveTwelveGrowingPorts (columnSum e L) L p z r n)
    (hcases : RemainingSecondPortSources v x y d (columnSum e L) k p z r n) :
    x = 1 → p = 1 := by
  intro hxone
  have hp := hports.1
  have hz := hports.2.1
  have hr := hports.2.2.1
  by_cases hpzero : p = 0
  · rcases hcases with ⟨_hv,hxzero,_hy,_hk,_hd,_hdl,_he,_hz,_hr,_hn,_hel⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hz,_hr,_hn,_hel⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,hrz,_hn,_hel⟩
    · omega
    · have hs : wordPrefix (columnSum e L) 4 = [14,7,17,9] := by
        simpa only [hpzero] using hep
      exact False.elim (actual_fourteen_seven_seventeen_impossible t L 9 e
        hL (Or.inr rfl) he hs)
    · have hzcase : z = 0 ∨ z = 1 := by omega
      rcases hzcase with hz0 | hz1
      · have hr0 : r = 0 := by omega
        have hs : wordPrefix (columnSum e L) 4 = [14,7,8,0] := by
          simpa only [hpzero,hz0,hr0] using hep
        exact False.elim (actual_fourteen_seven_eight_zero_impossible t L e hL he hs)
      · have hs : wordPrefix (columnSum e L) 4 = [14,7,17,9*r] := by
          simpa only [hpzero,hz1] using hep
        have hrcase : 9*r = 0 ∨ 9*r = 9 := by omega
        exact False.elim (actual_fourteen_seven_seventeen_impossible t L (9*r) e
          hL hrcase he hs)
  · omega

/-- Reflection excludes widths five and six on the same growing source. -/
theorem remaining_second_port_width_seven
    (v x y L k p z r n : Nat) (d q : Nat → Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hcases : RemainingSecondPortSources v x y d q k p z r n) :
    7 ≤ L := by
  have hneq : q 1 ≠ q 3 ∧ q 2 ≠ q 3 := by
    rcases hcases with ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hz,_hr,_hn,_hel⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hz,_hr,_hn,_hel⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hrz,_hn,_hel⟩
    · have h1 := congrArg (fun s : List Nat => s.getD 1 0) hep
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hep
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
      change q 1 = 7+9*p at h1
      change q 2 = 3 at h2
      change q 3 = 9 at h3
      constructor <;> intro heq <;> omega
    · have h1 := congrArg (fun s : List Nat => s.getD 1 0) hep
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hep
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
      change q 1 = 7+9*p at h1
      change q 2 = 17 at h2
      change q 3 = 9 at h3
      constructor <;> intro heq <;> omega
    · have h1 := congrArg (fun s : List Nat => s.getD 1 0) hep
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hep
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
      change q 1 = 7+9*p at h1
      change q 2 = 8+9*z at h2
      change q 3 = 9*r at h3
      constructor <;> intro heq <;> omega
  by_cases h5 : L = 5
  · have hs := ha.2.2.2.1 1 (by omega)
    have heq : q 1 = q 3 := by simpa only [h5] using hs
    exact False.elim (hneq.1 heq)
  · by_cases h6 : L = 6
    · have hs := ha.2.2.2.1 2 (by omega)
      have heq : q 2 = q 3 := by simpa only [h6] using hs
      exact False.elim (hneq.2 heq)
    · omega

/-- At width seven the actual fourth column is twice the central digit. -/
theorem remaining_second_port_width_seven_case
    (v x y L k p z r n : Nat) (d e : Nat → Nat)
    (hr : r < 2) (hL : L = 7)
    (hcases : RemainingSecondPortSources v x y d (columnSum e L) k p z r n) :
    v = 11 ∧ r = 0 := by
  have hcenter : columnSum e L 3 = 2*e 3 := by
    simpa only [hL] using (FoldedDecimal.odd_center_input e 3)
  rcases hcases with ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hz,_hr,_hn,_hel⟩ |
    ⟨_hv,_hx,_hy,_hk,_hd,_hdl,hep,_hz,_hr,_hn,_hel⟩ |
    ⟨hv,_hx,_hy,_hk,_hd,_hdl,hep,_hrz,_hn,_hel⟩
  · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
    change columnSum e L 3 = 9 at h3
    omega
  · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
    change columnSum e L 3 = 9 at h3
    omega
  · have h3 := congrArg (fun s : List Nat => s.getD 3 0) hep
    change columnSum e L 3 = 9*r at h3
    exact ⟨hv,by omega⟩

/-- Every restriction refers to the supplied final row and its retained ports. -/
theorem actual_remaining_second_port_restrictions
    (t L v x y k p z r n : Nat) (d e : Nat → Nat)
    (hL : 5 ≤ L) (he : Canonical (orbit 196 t) e L)
    (hports : FiveTwelveGrowingPorts (columnSum e L) L p z r n)
    (hcases : RemainingSecondPortSources v x y d (columnSum e L) k p z r n) :
    (x = 1 → p = 1) ∧ 7 ≤ L ∧
      (v = 9 → 8 ≤ L) ∧ (L = 7 → v = 11 ∧ r = 0) := by
  have hfirst := remaining_second_port_high_first_one t L v x y k p z r n d e
    hL he hports hcases
  have hseven := remaining_second_port_width_seven v x y L k p z r n d
    (columnSum e L) (canonical_admissible _ _ _ he) hL hcases
  have hlast : L = 7 → v = 11 ∧ r = 0 := by
    intro hwidth
    exact remaining_second_port_width_seven_case v x y L k p z r n d e
      hports.2.2.1 hwidth hcases
  refine ⟨hfirst,hseven,?_,hlast⟩
  intro hv9
  by_cases hwidth : L = 7
  · have hv11 := (hlast hwidth).1
    omega
  · omega

def HighTerminalNongrowingRemainingGrowingPortHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                        (T = 7 → columnSum a1 Q 3 = 11 ∧ d2 = 0)

theorem refine_high_terminal_nongrowing_remaining_growing_port_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingSecondPortHistory t L d) :
    HighTerminalNongrowingRemainingGrowingPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases⟩ := history
  have hrestr := actual_remaining_second_port_restrictions (t-10) T
    (columnSum a1 Q 3) c1 c2 j d0 d1 d2 d3 (columnSum a3 S) a4
    hTfive ha4 ha4ports ha4cases
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,hrestr⟩

theorem high_terminal_nongrowing_remaining_growing_port_preserves_remaining_second_port
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingPortHistory t L d) :
    HighTerminalNongrowingRemainingSecondPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases,_restr⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,
    a3,S,ha3,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases⟩

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_port_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingPortHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_port_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_second_port_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingGrowingPortHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingPortGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingPortHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_port_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_port_family_history_preserves_remaining_second_port
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingSecondPortHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_port_preserves_remaining_second_port (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_port_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_second_port_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_port_family_history_preserves_remaining_second_port u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingPortGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_port_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_second_port_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_port_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_port_six_eight_eight_history_preserves_remaining_second_port
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_port_family_history_preserves_remaining_second_port
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_port_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_port_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_port_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_second_port_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_port_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_port_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_port_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_port_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_second_port_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_port_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_port_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_second_port_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_port_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_port_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_port_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_second_port_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_port_history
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
                HighTerminalNongrowingRemainingGrowingPortGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_second_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_port_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms three_eleven_eighteen_large_growing_impossible
#print axioms actual_three_eleven_eighteen_large_impossible
#print axioms seven_three_eighteen_growing_impossible
#print axioms seven_three_eighteen_nongrowing_source
#print axioms actual_seven_three_eighteen_impossible
#print axioms fourteen_seven_seventeen_nongrowing_source
#print axioms fourteen_seven_eight_zero_nongrowing_impossible
#print axioms actual_fourteen_seven_seventeen_impossible
#print axioms actual_fourteen_seven_eight_zero_impossible
#print axioms remaining_second_port_high_first_one
#print axioms remaining_second_port_width_seven
#print axioms remaining_second_port_width_seven_case
#print axioms actual_remaining_second_port_restrictions
#print axioms refine_high_terminal_nongrowing_remaining_growing_port_history
#print axioms high_terminal_nongrowing_remaining_growing_port_preserves_remaining_second_port
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_port_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_port_history
#print axioms high_terminal_nongrowing_remaining_growing_port_family_history_preserves_remaining_second_port
#print axioms high_terminal_nongrowing_remaining_growing_port_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_port_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history
#print axioms high_terminal_nongrowing_remaining_growing_port_six_eight_eight_history_preserves_remaining_second_port
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_port_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_port_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_port_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_port_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_port_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_port_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_port_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_port_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_port_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_port_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_port_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingPort
