import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingNext

/-!
Refine the same final growing source in the zero-fourth terminal arm.
The local actual obstruction [16,10,7,3+9*r] retains genuine predecessor rows.
It removes only the indicated second growing-port choice when the final row is
[14,16,17,0]; every other final source arm and all original history ports remain.
All time and width guards refer to the supplied canonical witnesses.
This source is pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroTerminal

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

private theorem zero_one_ports
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have _ha_explicit : a < 19 := ha
  have hreverse := Nat.mod_add_div (a+z) 10
  have hsource := Nat.mod_add_div a 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha10 : a = 10 := by omega
  have hz0 : z = 0 := by omega
  exact ⟨ha10,hz0,by simp [ha10,SevenColumn.carry]⟩

private theorem width_five_of_unequal_outer_four
    (q : Nat → Nat) (L a b c v : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [a,b,c,v]) (hne : a ≠ v) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 3 = v at h3
  by_cases h4 : L = 4
  · have hr := ha.2.2.2.1 0 (by omega)
    have heq : q 0 = q 3 := by simpa only [h4] using hr
    omega
  · omega

private theorem below_base_growing_impossible
    (v a b c : Nat) (hsmall : a+1 < v)
    (s : List Nat) (h : OverflowTail [a,b,c] s (v+9) 1 1) : False := by
  obtain ⟨x,z,_s1,_hs,_hx,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds v 1 a x z (by decide) hz hy hv
  omega

/-- The lower boundary at output one forces the same source-nine reverse port. -/
theorem two_one_five_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [1,5,v] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    2 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hmod := Nat.mod_lt (b+1) (by decide : 0 < 10)
  simp only [SevenColumn.carry] at hy2
  simp only [SevenColumn.lowDigit] at hv2
  omega

/-- All three constructors retain the same next reverse carry. -/
theorem one_zero_twelve_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [0,12,18] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,v,_s3,_hs3,_hc,hvbit,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hmod := Nat.mod_lt (c + SevenColumn.carry b (SevenColumn.carry a 1))
    (by decide : 0 < 10)
  simp only [SevenColumn.carry] at hy hy2 hy3 hmod
  simp only [SevenColumn.lowDigit,SevenColumn.carry] at hv hv2 hv3
  omega

theorem actual_one_zero_twelve_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,12,18]) : False := by
  have hLfive := width_five_of_unequal_outer_four (columnSum d L) L 1 0 12 18
    (canonical_admissible _ _ _ hd) hL hp (by decide)
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have hz := short_forward_nongrowing 1 [0,12,18] (by decide) (by decide)
    one_zero_twelve_eighteen_growing_impossible q K ha
    (by change 4 ≤ K; exact hK) hip
  omega

/-- At low/high ports one, both displayed outputs have the same source eighteen. -/
theorem seventeen_eighteen_one_ports
    (r a z : Nat) (hr : r < 2) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 17+r = lowDigit a 1 + lowDigit a z) :
    a = 18 ∧ z = r ∧ SevenColumn.carry a 1 = 1 := by
  have _ha_explicit : a < 19 := ha
  have hsource := Nat.mod_add_div (a+1) 10
  have hreverse := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  have ha18 : a = 18 := by omega
  have hzr : z = r := by omega
  exact ⟨ha18,hzr,by simp [ha18,SevenColumn.carry]⟩

theorem two_one_five_seventeen_eighteen_nongrowing_source
    (r : Nat) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [2,1,5,17+r] s 0 0) :
    s = [1,0,12,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by omega
  have hport0 : z0 = 0 := by omega
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by omega
  have hport1 : z1 = 1 := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 5 a2 0 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 12 := by omega
  have hport2 : z2 = 1 := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hport3,_hlow3⟩ := seventeen_eighteen_one_ports
    r a3 z3 hr ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem four_two_eleven_nongrowing_source
    (r : Nat) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [4,2,11,15+2*r] s 0 0) :
    s = [2,1,5,17+r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by omega
  have hport0 : z0 = 0 := by omega
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by omega
  have hport1 : z1 = 0 := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by omega
  have hport2 : z2 = 1 := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hzport3,_hlow3⟩ := nongrowing_inverse_unique (15+2*r) a3 0 1 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 17+r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem eight_five_three_nongrowing_source
    (r : Nat) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [8,5,3,11+5*r] s 0 0) :
    s = [4,2,11,15+2*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 4 := by omega
  have hport0 : z0 = 0 := by omega
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by omega
  have hport1 : z1 = 1 := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 := by omega
  have hport2 : z2 = 1 := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hzport3,_hlow3⟩ := nongrowing_inverse_unique (11+5*r) a3 1 1 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 15+2*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem sixteen_ten_seven_nongrowing_source
    (r : Nat) (hr : r < 2)
    (s : List Nat) (h : NoOverflow [16,10,7,3+9*r] s 0 0) :
    s = [8,5,3,11+5*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 16 a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 8 := by omega
  have hport0 : z0 = 0 := by omega
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by omega
  have hport1 : z1 = 0 := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 7 a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by omega
  have hport2 : z2 = 1 := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hzport3,_hlow3⟩ := nongrowing_inverse_unique (3+9*r) a3 0 1 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 11+5*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem fourteen_sixteen_seventeen_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,16,17,0] s 0 0) :
    s = [7,8,8,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by omega) (by omega) (by omega) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by omega
  have hport0 : z0 = 0 := by omega
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 8 := by omega
  have hport1 : z1 = 0 := by omega
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by omega
  have hport2 : z2 = 1 := by omega
  rw [hlow2,hport2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨h3,_hport3,_hlow3⟩ := zero_one_ports a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_two_one_five_seventeen_eighteen_impossible
    (t L r : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,1,5,17+r]) : False := by
  have hLfive := width_five_of_unequal_outer_four (columnSum d L) L 2 1 5 (17+r)
    (canonical_admissible _ _ _ hd) hL hp (by omega)
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 2 [1,5,17+r] (by decide) (by decide)
    (two_one_five_growing_impossible (17+r)) q K ha (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,1,5,17+r] ha hK ho hip
  have hsource := two_one_five_seventeen_eighteen_nongrowing_source r hr _ hno
  exact actual_one_zero_twelve_eighteen_impossible (t-1) K e (by omega) he hsource

theorem actual_four_two_eleven_impossible
    (t L r : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,2,11,15+2*r]) : False := by
  have hLfive := width_five_of_unequal_outer_four (columnSum d L) L 4 2 11 (15+2*r)
    (canonical_admissible _ _ _ hd) hL hp (by omega)
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 4 [2,11,15+2*r] (by decide) (by decide)
    (below_base_growing_impossible 4 2 11 (15+2*r) (by decide)) q K ha (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [4,2,11,15+2*r] ha hK ho hip
  have hsource := four_two_eleven_nongrowing_source r hr _ hno
  exact actual_two_one_five_seventeen_eighteen_impossible (t-1) K r e (by omega) hr he hsource

theorem actual_eight_five_three_impossible
    (t L r : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,5,3,11+5*r]) : False := by
  have hLfive := width_five_of_unequal_outer_four (columnSum d L) L 8 5 3 (11+5*r)
    (canonical_admissible _ _ _ hd) hL hp (by omega)
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := short_forward_nongrowing 8 [5,3,11+5*r] (by decide) (by decide)
    (below_base_growing_impossible 8 5 3 (11+5*r) (by decide)) q K ha (by change 4 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [8,5,3,11+5*r] ha hK ho hip
  have hsource := eight_five_three_nongrowing_source r hr _ hno
  exact actual_four_two_eleven_impossible (t-1) K r e (by omega) hr he hsource

theorem actual_sixteen_ten_seven_impossible
    (t L r : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,7,3+9*r]) : False := by
  have hLfive := width_five_of_unequal_outer_four (columnSum d L) L 16 10 7 (3+9*r)
    (canonical_admissible _ _ _ hd) hL hp (by omega)
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 16 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [16,10,7,3+9*r] ha hK ho hip
  have hsource := sixteen_ten_seven_nongrowing_source r hr _ hno
  exact actual_eight_five_three_impossible (t-1) K r e (by omega) hr he hsource

def SevenEightEightTenGrowingPorts
    (q : Nat → Nat) (K b c n : Nat) : Prop :=
  b < 2 ∧ c < 2 ∧ n < 2 ∧
    DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = b ∧
    DecimalDigits.carry q (K-3) = c ∧
    DecimalDigits.carry q (K-4) = n ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = b ∧ DecimalDigits.carry q 4 = c ∧
    SevenColumn.carry (q 2) c = b ∧ SevenColumn.carry (q 3) n = c

/-- All reverse bits are the actual carries of the supplied growing source. -/
theorem seven_eight_eight_ten_growing_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hzero : q 0 = 16) (hsecond : q 1 = 10)
    (hp : wordPrefix (nextColumns q K) 4 = [7,8,8,10]) :
    ∃ b c n, SevenEightEightTenGrowingPorts q K b c n ∧
      wordPrefix q 4 = [16,10,7+9*b,3+9*c] := by
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 8 at he1
  change nextColumns q K 2 = 8 at he2
  change nextColumns q K 3 = 10 at he3
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hzero]
  have hi1 : K-1+1 = K := by omega
  have hu1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2raw⟩ := growing_actual_interior_balance q K 1 7 1 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using hzero) hc1 hu1 he1
  have hpone : DecimalDigits.carry q (K-1) = 1 := by omega
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    simpa only [hpone] using hc2raw
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hb : b < 2 := by
    have hh := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [b]
    omega
  have hc : c < 2 := by
    have hh := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [c]
    omega
  have hn : n < 2 := by
    have hh := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have hi2 : K-2+1 = K-1 := by omega
  have hu2 : DecimalDigits.carry q (K-2+1) = 1 := by
    rw [hi2]
    exact hpone
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 1 7 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using hsecond) hc2 hu2 he2
  change q 2 = 7+9*b at h2
  change DecimalDigits.carry q 3 = b at hc3
  have hi3 : K-3+1 = K-2 := by omega
  have hu3 : DecimalDigits.carry q (K-3+1) = b := by rw [hi3]
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 3 b ha
    (by decide) (by omega) ho (by decide) (by decide) hb h2 hc3 hu3 he3
  change q 3 = 3+9*c at h3
  change DecimalDigits.carry q 4 = c at hc4
  have hi4 : K-1-2 = K-3 := by omega
  have hi5 : K-1-3 = K-4 := by omega
  have hr2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi4] at hr2
  have hreverse2 : SevenColumn.carry (q 2) c = b := hr2.symm
  have hr3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi5] at hr3
  have hreverse3 : SevenColumn.carry (q 3) n = c := hr3.symm
  refine ⟨b,c,n,⟨hb,hc,hn,hpone,rfl,rfl,rfl,hc1,hc2,hc3,hc4,hreverse2,hreverse3⟩,?_⟩
  rw [prefix_four,hzero,hsecond,h2,h3]

/-- Only the second new reverse bit is forced; the terminal two bits remain. -/
theorem actual_seven_eight_eight_ten_source_restriction
    (t K : Nat) (e : Nat → Nat)
    (hK : 4 ≤ K) (he : Canonical (orbit 196 t) e K)
    (ho : DecimalDigits.carry (columnSum e K) K = 1)
    (hzero : columnSum e K 0 = 16) (hsecond : columnSum e K 1 = 10)
    (hp : wordPrefix (nextColumns (columnSum e K) K) 4 = [7,8,8,10]) :
    ∃ c n, SevenEightEightTenGrowingPorts (columnSum e K) K 1 c n ∧
      wordPrefix (columnSum e K) 4 = [16,10,16,3+9*c] := by
  obtain ⟨b,c,n,hports,hsource⟩ := seven_eight_eight_ten_growing_shape
    (columnSum e K) K (canonical_admissible _ _ _ he) hK ho hzero hsecond hp
  have hbone : b = 1 := by
    by_cases hbzero : b = 0
    · have hs : wordPrefix (columnSum e K) 4 = [16,10,7,3+9*c] := by
        simpa only [hbzero,Nat.mul_zero,Nat.add_zero] using hsource
      exact False.elim (actual_sixteen_ten_seven_impossible t K c e hK hports.2.1 he hs)
    · have hb := hports.1
      omega
  rw [hbone] at hports hsource
  change wordPrefix (columnSum e K) 4 = [16,10,16,3+9*c] at hsource
  exact ⟨c,n,hports,hsource⟩

/-- Restrict the already supplied two predecessors, without choosing new rows. -/
theorem same_zero_terminal_second_source
    (tF tG L K H : Nat) (d f g : Nat → Nat)
    (hL : 5 ≤ L) (hK : K = L) (hH : H+1 = K)
    (hf : Canonical (orbit 196 tF) f K) (hg : Canonical (orbit 196 tG) g H)
    (hfo : DecimalDigits.carry (columnSum f K) K = 0)
    (hgo : DecimalDigits.carry (columnSum g H) H = 1)
    (hfc : ∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i)
    (hgc : ∀ i, i < K → nextColumns (columnSum g H) H i = columnSum f K i)
    (hp : wordPrefix (columnSum d L) 4 = [14,16,17,0])
    (hgp : wordPrefix (columnSum g H) 2 = [16,10]) :
    ∃ c n, SevenEightEightTenGrowingPorts (columnSum g H) H 1 c n ∧
      wordPrefix (columnSum g H) 4 = [16,10,16,3+9*c] := by
  have hip := (image_four (columnSum f K) K L d (by omega) hfc).trans hp
  have hno := nongrowing_prefix (columnSum f K) K 4 [14,16,17,0]
    (canonical_admissible _ _ _ hf) (by omega) hfo hip
  have hsource := fourteen_sixteen_seventeen_zero_nongrowing_source _ hno
  have hG := (image_four (columnSum g H) H K f (by omega) hgc).trans hsource
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hgp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hgp
  change columnSum g H 0 = 16 at h0
  change columnSum g H 1 = 10 at h1
  exact actual_seven_eight_eight_ten_source_restriction tG H g (by omega) hg hgo h0 h1 hG

def HighTerminalNongrowingRemainingGrowingZeroTerminalHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                                  wordPrefix (columnSum a6 V) 4 = [16,10,16,3+9*c]))

theorem refine_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingGrowingNextHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalHistory t L d := by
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
                                                  wordPrefix (columnSum a6 V) 4 = [16,10,16,3+9*c])) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p⟩ := hpreviousNext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    rintro ⟨hv11,hd2zero⟩
    have hE : wordPrefix (columnSum a4 T) 4 = [14,16,17,0] := by
      rcases ha4cases with ⟨hvcase,_hx,_hy,_hk,_hD,_hDl,_hE,_hz,_hr,_hn,_hEl⟩ |
        ⟨hvcase,_hx,_hy,_hk,_hD,_hDl,_hE,_hz,_hr,_hn,_hEl⟩ |
        ⟨_hvcase,hx,_hy,_hk,_hD,_hDl,hEp,_hrz,_hn,_hEl⟩
      · omega
      · omega
      · have hd1one := hsecond hx
        simpa only [hpone,hd1one,hd2zero,Nat.mul_zero,Nat.add_zero] using hEp
    exact same_zero_terminal_second_source (t-11) (t-12) T U V a4 a5 a6
      hTfive hU hV ha5 ha6 ha5o ha6o ha5c ha6c hE ha6p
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

theorem high_terminal_nongrowing_remaining_growing_zero_terminal_preserves_remaining_growing_next
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroTerminalHistory t L d) :
    HighTerminalNongrowingRemainingGrowingNextHistory t L d := by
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
                                              wordPrefix (columnSum a6 V) 2 = [16,10]) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,_restriction⟩ := hnext hpone
    exact ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p⟩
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

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_zero_terminal_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_zero_terminal_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_growing_next_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingGrowingZeroTerminalHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingNextGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingZeroTerminalHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_zero_terminal_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_terminal_family_history_preserves_remaining_growing_next
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingNextGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingGrowingNextHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_zero_terminal_preserves_remaining_growing_next (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_zero_terminal_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_growing_next_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_zero_terminal_family_history_preserves_remaining_growing_next u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroTerminalGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_growing_next_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_terminal_six_eight_eight_history_preserves_remaining_growing_next
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingNextGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_zero_terminal_family_history_preserves_remaining_growing_next
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_next_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_growing_next_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_terminal_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_growing_next_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_growing_next_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingNextGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_zero_terminal_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_next_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history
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
                HighTerminalNongrowingRemainingGrowingZeroTerminalGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_next_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms two_one_five_growing_impossible
#print axioms one_zero_twelve_eighteen_growing_impossible
#print axioms actual_one_zero_twelve_eighteen_impossible
#print axioms seventeen_eighteen_one_ports
#print axioms two_one_five_seventeen_eighteen_nongrowing_source
#print axioms four_two_eleven_nongrowing_source
#print axioms eight_five_three_nongrowing_source
#print axioms sixteen_ten_seven_nongrowing_source
#print axioms fourteen_sixteen_seventeen_zero_nongrowing_source
#print axioms actual_two_one_five_seventeen_eighteen_impossible
#print axioms actual_four_two_eleven_impossible
#print axioms actual_eight_five_three_impossible
#print axioms actual_sixteen_ten_seven_impossible
#print axioms seven_eight_eight_ten_growing_shape
#print axioms actual_seven_eight_eight_ten_source_restriction
#print axioms same_zero_terminal_second_source
#print axioms refine_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_terminal_preserves_remaining_growing_next
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_terminal_family_history_preserves_remaining_growing_next
#print axioms high_terminal_nongrowing_remaining_growing_zero_terminal_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_terminal_six_eight_eight_history_preserves_remaining_growing_next
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_terminal_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_terminal_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroTerminal
