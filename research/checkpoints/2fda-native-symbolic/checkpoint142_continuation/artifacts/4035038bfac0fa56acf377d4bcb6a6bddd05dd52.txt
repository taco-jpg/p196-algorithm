import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroIncomingMode
import P196.Actual196BSecondNongrowingRootOneLowFourNineSeventeenObstruction

/-!
Refine the same [9,9,13,2+c+9*a] row in the retained growing-zero ancestry.
The emitted-nine alternatives are kept until actual predecessor obstructions
exclude their precise branches. The surviving three earlier rows are retained
with complete canonical witnesses, forward maps and terminal reverse ports.
Existing [2,4,18] and [2,7,8] results are reused through their defining sources.
The original endpoint keeps its time31 and width7 hypotheses.
Private copies and the two-binder dependency successor are fully attributed.
This source is pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroRestriction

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

private theorem width_seven_of_unequal_middle_four
    (q : Nat → Nat) (L a b c v : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hp : wordPrefix q 4 = [a,b,c,v]) (hne : c ≠ v) : 7 ≤ L := by
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 2 = c at h2
  change q 3 = v at h3
  by_cases h6 : L = 6
  · have hr := ha.2.2.2.1 2 (by omega)
    have heq : q 2 = q 3 := by simpa only [h6] using hr
    omega
  · omega

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

private theorem actual_width_seven_time
    (t L : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hd : Canonical (orbit 196 t) d L) : 4 ≤ t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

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

private theorem two_seven_eight_growing_ports
    (b : Nat) (s : List Nat) (h : OverflowTail [7,8,b] s 11 1 1) :
    ∃ p q a z r, s = [5+9*p,3+9*q,a] ∧
      p < 2 ∧ q < 2 ∧ a < 19 ∧ z < 2 ∧ r < 2 ∧
      SevenColumn.carry (3+9*q) z = q ∧
      b = lowDigit a q + lowDigit (3+9*q) z ∧
      SevenColumn.carry a r = z := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hreverse3⟩ := tail3.outer_carry
  cases tail3
  refine ⟨z1,z2,a3,z3,r3,?_,hz1,hz2,ha3,hz3,hr3,hy3,hv3,hreverse3⟩
  rw [hs1,hs2,hs3,heq1,heq2]

/-- The upper-one final source is bounded; its emitted-nine branch is retained. -/
theorem nine_nine_thirteen_upper_source_bound
    (c b a z : Nat) (hc : c < 2) (hb : b < 2)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 2+c+9*b = lowDigit a 1 + lowDigit a z) :
    10 ≤ a ∧ a ≤ 15 := by
  have hlow := Nat.mod_add_div (a+1) 10
  have hrev := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hrev
  omega

/-- The lower-zero final source retains both parameter values and their reverse ports. -/
theorem nine_nine_thirteen_lower_source_cases
    (c b a z : Nat) (hc : c < 2) (hb : b < 2)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 2+c+9*b = lowDigit a 1 + lowDigit a z) :
    (b = 0 ∧ a = c ∧ z = 1-c) ∨ (b = 1 ∧ a = 5 ∧ z = c) := by
  have hlow := Nat.mod_add_div (a+1) 10
  have hrev := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hrev
  by_cases hbzero : b = 0
  · left
    refine ⟨hbzero,?_,?_⟩ <;> omega
  · right
    have hbone : b = 1 := by omega
    refine ⟨hbone,?_,?_⟩ <;> omega

/-- Both source-nine alternatives are exposed before either actual branch is excluded. -/
theorem nine_nine_thirteen_nongrowing_source
    (c b : Nat) (hc : c < 2) (hb : b < 2)
    (s : List Nat) (h : NoOverflow [9,9,13,2+c+9*b] s 0 0) :
    (∃ u, s = [4,9,16,u] ∧ 10 ≤ u ∧ u ≤ 15) ∨
      (b = 0 ∧ s = [4,14,16,c]) ∨
      (b = 1 ∧ s = [4,14,16,5]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hz0',hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with
    ⟨h1,hz1',hlow1⟩ | ⟨h1,hz1',hlow1⟩
  · rw [hlow1,hz1'] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 16 := by simpa using heq2
    have hz2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hz2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have hbnd := nine_nine_thirteen_upper_source_bound c b a3 z3
      hc hb ha3 hz3 hy3 hv3
    cases tail3
    left
    refine ⟨a3,?_,hbnd.1,hbnd.2⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2]
  · rw [hlow1,hz1'] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 16 := by simpa using heq2
    have hz2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hz2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have hcases := nine_nine_thirteen_lower_source_cases c b a3 z3
      hc hb ha3 hz3 hy3 hv3
    cases tail3
    right
    rcases hcases with ⟨hbzero,h3,_hz3⟩ | ⟨hbone,h3,_hz3⟩
    · left
      refine ⟨hbzero,?_⟩
      rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
    · right
      refine ⟨hbone,?_⟩
      rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- The same reverse port bounds the third output by fifteen. -/
theorem four_nine_sixteen_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [9,16,u] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 4 5 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hreverse
  rw [hlow,heq] at tail
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hbound := (growing_output_bounds 5 z 16 b w hz hw hy2 hv2).2
  omega

/-- The existing [2,4,18] obstruction is reached with its full fourth bound. -/
theorem four_nine_sixteen_nongrowing_source
    (u : Nat) (s : List Nat)
    (h : NoOverflow [4,9,16,u] s 0 0) :
    ∃ v, s = [2,4,18,v] ∧ v ≤ 9 := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1',hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 18 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,_hz3,hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  have hvbound : a3 ≤ 9 := by
    simp only [SevenColumn.carry] at hy3
    omega
  cases tail3
  refine ⟨a3,?_,hvbound⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/-- This branch calls the previously proved actual obstruction on the same predecessor. -/
theorem actual_four_nine_sixteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9,16,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [9,16,u] (by decide) (by decide)
    (four_nine_sixteen_growing_impossible u) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [4,9,16,u] ha hK ho hip
  obtain ⟨v,hsource,hv⟩ := four_nine_sixteen_nongrowing_source u _ hno
  exact actual_two_four_eighteen_small_impossible (t-1) K v e
    (by omega) (by omega) (by omega) he hsource

/-- A source with head thirteen cannot emit fourteen in its next column. -/
theorem four_fourteen_sixteen_growing_impossible
    (u : Nat) (s : List Nat)
    (h : OverflowTail [14,16,u] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem four_fourteen_sixteen_small_nongrowing_source
    (u : Nat) (hu : u < 2) (s : List Nat)
    (h : NoOverflow [4,14,16,u] s 0 0) :
    s = [2,7,8,0] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,_hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem four_fourteen_sixteen_five_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,14,16,5] s 0 0) :
    s = [2,7,8,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 5 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 2 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_four_fourteen_sixteen_nongrowing_predecessor
    (t L u : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,16,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [14,16,u] (by decide) (by decide)
    (four_fourteen_sixteen_growing_impossible u) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

/-- The fourth growing output has the lower bound forced by the same reverse tail. -/
theorem two_seven_eight_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [7,8,0] s 11 1 1) : False := by
  obtain ⟨_p,q,a,z,_r,_hshape,_hp,hq,_ha,hz,_hr,hy,hv,_hreverse⟩ :=
    two_seven_eight_growing_ports 0 s h
  have hbound := (growing_output_bounds 3 q 0 a z hq hz hy hv).1
  omega

/-- The existing actual [2,7,8] growing-predecessor theorem is reused. -/
theorem actual_two_seven_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat) (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,8,0]) : False := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho⟩ :=
    actual_two_seven_eight_growing_predecessor 0 t L d ht hL hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 2 7 8 0 (by decide) (by decide)
    q K ha (by omega) ho hip
  exact two_seven_eight_zero_growing_impossible _ htail

theorem actual_four_fourteen_sixteen_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hu : u < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,16,u]) : False := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho⟩ :=
    actual_four_fourteen_sixteen_nongrowing_predecessor t L u d (by omega) hL hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hno := nongrowing_prefix q K 4 [4,14,16,u] ha (by omega) ho hip
  have hsource := four_fourteen_sixteen_small_nongrowing_source u hu _ hno
  exact actual_two_seven_eight_zero_impossible (t-1) K e (by omega) (by omega) he hsource

/-- Every surviving reverse port is a carry of the same canonical source. -/
def NineNineThirteenSurvivingPorts (q : Nat → Nat) (K c : Nat) : Prop :=
  c < 2 ∧
    DecimalDigits.carry q (K-1) = 1 ∧ DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 0 ∧ DecimalDigits.carry q (K-4) = c ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 0 ∧
    SevenColumn.carry (q 3) c = 0

theorem nine_nine_thirteen_surviving_ports
    (c : Nat) (hc : c < 2) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [9,9,13,2+c+9])
    (hsource : wordPrefix q 4 = [4,14,16,5]) :
    NineNineThirteenSurvivingPorts q K c := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 0 = 4 at h0
  change q 1 = 14 at h1
  change q 2 = 16 at h2
  change q 3 = 5 at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 9 at he0
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 13 at he2
  change nextColumns q K 3 = 2+c+9 at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 1
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [h3,hc3]
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 0 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = c := by omega
  have hterminal : SevenColumn.carry (q 3) c = 0 := by
    rw [h3]
    simp only [SevenColumn.carry]
    omega
  exact ⟨hc,hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hterminal⟩

/-- The bit is restricted only after both competing actual predecessor branches are excluded. -/
theorem actual_nine_nine_thirteen_port_one_predecessor
    (t L c a : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (hc : c < 2) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a]) :
    a = 1 ∧
      ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
        nextWidth (columnSum e K) K = L ∧
        (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
        DecimalDigits.carry (columnSum e K) K = 0 ∧
        wordPrefix (columnSum e K) 4 = [4,14,16,5] ∧
        NineNineThirteenSurvivingPorts (columnSum e K) K c := by
  have hp3 := first_three_of_four (columnSum d L) 9 9 13 (2+c+9*a) hp
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho⟩ :=
    actual_nine_nine_large_nongrowing_predecessor t L 13 d (by omega)
      (by omega) (by decide) hd hp3
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hno := nongrowing_prefix q K 4 [9,9,13,2+c+9*a] hq (by omega) ho hip
  rcases nine_nine_thirteen_nongrowing_source c a hc ha _ hno with
    ⟨u,hsource,_humin,_humax⟩ | ⟨_hazero,hsource⟩ | ⟨haone,hsource⟩
  · exact False.elim (actual_four_nine_sixteen_impossible
      (t-1) K u e (by omega) (by omega) he hsource)
  · exact False.elim (actual_four_fourteen_sixteen_small_impossible
      (t-1) K c e (by omega) (by omega) hc he hsource)
  · have hip' : wordPrefix (nextColumns q K) 4 = [9,9,13,2+c+9] := by
      simpa only [haone,Nat.mul_one] using hip
    have hports := nine_nine_thirteen_surviving_ports c hc q K hq (by omega) ho hip' hsource
    exact ⟨haone,e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩

def FourFourteenSixteenFivePorts (q : Nat → Nat) (K : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 0 ∧ DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = 0 ∧ DecimalDigits.carry q (K-4) = 1 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 0 ∧
    SevenColumn.carry (q 3) 1 = 0

theorem four_fourteen_sixteen_five_ports
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [4,14,16,5])
    (hsource : wordPrefix q 4 = [2,7,8,2]) :
    FourFourteenSixteenFivePorts q K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 0 = 2 at h0
  change q 1 = 7 at h1
  change q 2 = 8 at h2
  change q 3 = 2 at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 4 at he0
  change nextColumns q K 1 = 14 at he1
  change nextColumns q K 2 = 16 at he2
  change nextColumns q K 3 = 5 at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 0
    rw [h3,hc3]
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 0 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 0 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = 1 := by omega
  have hterminal : SevenColumn.carry (q 3) 1 = 0 := by
    rw [h3]
    decide
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hterminal⟩

theorem actual_four_fourteen_sixteen_five_predecessor
    (t L : Nat) (d : Nat → Nat) (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,16,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,7,8,2] ∧
      FourFourteenSixteenFivePorts (columnSum e K) K := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho⟩ :=
    actual_four_fourteen_sixteen_nongrowing_predecessor t L 5 d ht hL hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hno := nongrowing_prefix q K 4 [4,14,16,5] ha (by omega) ho hip
  have hsource := four_fourteen_sixteen_five_nongrowing_source _ hno
  have hports := four_fourteen_sixteen_five_ports q K ha (by omega) ho hip hsource
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩

/-- The minus-one boundary fixes the third source coefficient to nine. -/
theorem two_seven_eight_two_growing_tail
    (s : List Nat) (h : OverflowTail [7,8,2] s 11 1 1) :
    ∃ p, p < 2 ∧ s = [5+9*p,12,9] := by
  obtain ⟨p,q,a,z,_r,hshape,hp,hq,ha,hz,_hr,hy,hv,_hreverse⟩ :=
    two_seven_eight_growing_ports 2 s h
  obtain ⟨hqone,_hzzero,ha9,_hlow⟩ :=
    growing_minus_one_balance 3 q a z (by decide) hq ha hz hy hv
  refine ⟨p,hp,?_⟩
  simpa only [hqone,Nat.mul_one,ha9] using hshape

def TwoSevenEightTwoGrowingPorts (q : Nat → Nat) (K p : Nat) : Prop :=
  p < 2 ∧
    DecimalDigits.carry q (K-1) = p ∧ DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 0 ∧ DecimalDigits.carry q (K-4) = 0 ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = p ∧
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 1 ∧
    SevenColumn.carry (q 3) 0 = 0

theorem two_seven_eight_two_growing_shape
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,7,8,2]) :
    ∃ p, TwoSevenEightTwoGrowingPorts q K p ∧
      wordPrefix q 4 = [11,5+9*p,12,9] := by
  obtain ⟨h0,htail⟩ := growing_four_frame 2 7 8 2 (by decide) (by decide)
    q K ha hK ho hp
  obtain ⟨p,hpbit,hrest⟩ := two_seven_eight_two_growing_tail _ htail
  have hsource : wordPrefix q 4 = [11,5+9*p,12,9] := by
    change q 0 :: segment q 1 3 = [11,5+9*p,12,9]
    rw [h0,hrest]
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 1 = 5+9*p at h1
  change q 2 = 12 at h2
  change q 3 = 9 at h3
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 7 at he1
  change nextColumns q K 2 = 8 at he2
  change nextColumns q K 3 = 2 at he3
  have hp01 : p = 0 ∨ p = 1 := by omega
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = p := by
    change (q 1+DecimalDigits.carry q 1)/10 = p
    rw [h1,hc1]
    rcases hp01 with rfl | rfl <;> decide
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
    rcases hp01 with rfl | rfl <;> decide
  have hc4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1
    rw [h3,hc3]
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have hd0 := folded_delay_update q K 0 ha.1 ha.2.2.2.1
  change extended q K (K-1) = lowDigit (q 0) (DecimalDigits.carry q (K-1)) at hd0
  rw [h0] at hd0
  have em1 := folded_emission_overflow q K 1 (by omega) ho
  rw [he1,hc1,hd0,h1] at em1
  simp only [SevenColumn.lowDigit] at em1
  have hr1 : DecimalDigits.carry q (K-1) = p := by omega
  have hd1 := folded_delay_update q K 1 (by omega) ha.2.2.2.1
  rw [hi2,h1] at hd1
  have em2 := folded_emission_overflow q K 2 (by omega) ho
  rw [he2,hc2,hd1,h2] at em2
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have hd2 := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi3,h2] at hd2
  have em3 := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hd2,h3] at em3
  have hr3 : DecimalDigits.carry q (K-3) = 0 := by omega
  have reverse := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi4,h3,hr3] at reverse
  have hr4 : DecimalDigits.carry q (K-4) = 0 := by omega
  have hterminal : SevenColumn.carry (q 3) 0 = 0 := by
    rw [h3]
    decide
  exact ⟨p,⟨hpbit,hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hterminal⟩,hsource⟩

/-- Widths six, seven and eight are excluded by reflection, central parity and the actual port4. -/
theorem actual_two_seven_eight_two_predecessor
    (t L : Nat) (d : Nat → Nat) (ht : 2 ≤ t) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,8,2]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 9 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p, TwoSevenEightTwoGrowingPorts (columnSum e K) K p ∧
        wordPrefix (columnSum e K) 4 = [11,5+9*p,12,9] := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho⟩ :=
    actual_two_seven_eight_growing_predecessor 2 t L d ht (by omega) hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hK6 : 6 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨p,hports,hsource⟩ := two_seven_eight_two_growing_shape q K ha (by omega) ho hip
  have hK7 := width_seven_of_unequal_middle_four q K 11 (5+9*p) 12 9
    ha hK6 hsource (by decide)
  have hne7 : K ≠ 7 := by
    intro h7
    have hc : columnSum e K 3 = 2*e 3 := by
      simpa only [h7] using (FoldedDecimal.odd_center_input e 3)
    have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
    change columnSum e K 3 = 9 at h3
    omega
  have hne8 : K ≠ 8 := by
    intro h8
    rcases hports with ⟨_hp,_hr1,_hr2,_hr3,hr4,_hc1,_hc2,_hc3,hc4,_terminal⟩
    have hz : DecimalDigits.carry q 4 = 0 := by simpa only [h8] using hr4
    omega
  have hK9 : 9 ≤ K := by omega
  exact ⟨e,K,he,hKL,hK9,hwidth,hcols,ho,p,hports,hsource⟩

def NineNineThirteenEarlierHistory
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
            wordPrefix (columnSum g J) 4 = [11,5+9*p,12,9]

/-- The current width supplies the local age; the original history acquires no new age hypothesis. -/
theorem actual_nine_nine_thirteen_earlier_history
    (t L c a : Nat) (d : Nat → Nat)
    (hL : 7 ≤ L) (hc : c < 2) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,13,2+c+9*a]) :
    NineNineThirteenEarlierHistory t L c a d := by
  have ht := actual_width_seven_time t L d hL hd
  obtain ⟨haone,e,K,he,hK,hew,hec,heo,hep,heports⟩ :=
    actual_nine_nine_thirteen_port_one_predecessor t L c a d ht (by omega) hc ha hd hp
  obtain ⟨f,H,hf,hH,hfw,hfc,hfo,hfp,hfports⟩ :=
    actual_four_fourteen_sixteen_five_predecessor (t-1) K e (by omega) (by omega) he hep
  have ht2 : (t-1)-1 = t-2 := by omega
  have hf' : Canonical (orbit 196 (t-2)) f H := by simpa only [ht2] using hf
  obtain ⟨g,J,hg,hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp⟩ :=
    actual_two_seven_eight_two_predecessor (t-2) H f (by omega) (by omega) hf' hfp
  have ht3 : (t-2)-1 = t-3 := by omega
  have hg' : Canonical (orbit 196 (t-3)) g J := by simpa only [ht3] using hg
  exact ⟨hp,haone,by omega,e,K,he,hK,hew,hec,heo,hep,heports,
    f,H,hf',hH,hfw,hfc,hfo,hfp,hfports,
    g,J,hg',hJ,hJ9,hgw,hgc,hgo,p,hgports,hgp⟩

def SixteenTenSixteenRestrictedHistory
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
                    NineNineThirteenEarlierHistory (t-6) P c a w

theorem refine_sixteen_ten_sixteen_restricted_history
    (t L c : Nat) (d : Nat → Nat) (hc : c < 2)
    (history : SixteenTenSixteenIncomingHistory t L c d) :
    SixteenTenSixteenRestrictedHistory t L c d := by
  obtain ⟨hp,hL9,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral⟩ := history
  have hnew := actual_nine_nine_thirteen_earlier_history
    (t-6) P c a w hP7 hc hwports.1 hw hwsource
  have hP10 : 10 ≤ P := hnew.2.2.1
  exact ⟨hp,by omega,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,hnew⟩

theorem sixteen_ten_sixteen_restricted_preserves_incoming_history
    (t L c : Nat) (d : Nat → Nat)
    (history : SixteenTenSixteenRestrictedHistory t L c d) :
    SixteenTenSixteenIncomingHistory t L c d := by
  obtain ⟨hp,hL12,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral,_hnew⟩ := history
  exact ⟨hp,by omega,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hhw,hhc,hho,hhp,
    v,N,hv,hN,hN7,hvw,hvc,hvo,s,n,hports,hsource,hcentral,hszero,
    w,P,hw,hP,hP7,hww,hwc,hwo,a,m,hwports,hwsource,hwcentral⟩

theorem actual_sixteen_ten_sixteen_restricted_history
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,10,16,3+9*c]) :
    SixteenTenSixteenRestrictedHistory t L c d := by
  exact refine_sixteen_ten_sixteen_restricted_history t L c d hc
    (actual_sixteen_ten_sixteen_incoming_history t L c d hL hc hd hp)

def HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                                  SixteenTenSixteenRestrictedHistory (t-12) V c a6))

theorem refine_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory t L d := by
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
                                                  SixteenTenSixteenRestrictedHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hpreviousNext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,_hwidth,hprior⟩ := hrestriction hguard
    have hc : c < 2 := hnewports.2.1
    have hnew := refine_sixteen_ten_sixteen_restricted_history (t-12) V c a6 hc hprior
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

theorem high_terminal_nongrowing_remaining_growing_zero_restriction_preserves_remaining_growing_zero_incoming_mode
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory t L d) :
    HighTerminalNongrowingRemainingGrowingZeroIncomingModeHistory t L d := by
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
                                                  10 ≤ T ∧
                                                  SixteenTenSixteenIncomingHistory (t-12) V c a6)) := by
    intro hpone
    obtain ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,hrestriction⟩ := hnext hpone
    refine ⟨a5,U,ha5,hU,ha5w,ha5c,ha5o,ha5p,
      a6,V,ha6,hV,ha6w,ha6c,ha6o,ha6p,?_⟩
    intro hguard
    obtain ⟨c,n,hnewports,hnewsource,hwidth,hnew⟩ := hrestriction hguard
    exact ⟨c,n,hnewports,hnewsource,by omega,
      sixteen_ten_sixteen_restricted_preserves_incoming_history (t-12) V c a6 hnew⟩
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

theorem actual_eight_four_nine_four_nongrowing_remaining_growing_zero_restriction_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_growing_zero_restriction_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_growing_zero_incoming_mode_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingGrowingZeroRestrictionHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_growing_zero_restriction_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_restriction_family_history_preserves_remaining_growing_zero_incoming_mode
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingGrowingZeroIncomingModeHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_growing_zero_restriction_preserves_remaining_growing_zero_incoming_mode (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_growing_zero_restriction_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_growing_zero_incoming_mode_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_growing_zero_restriction_family_history_preserves_remaining_growing_zero_incoming_mode u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_growing_zero_restriction_six_eight_eight_history_preserves_remaining_growing_zero_incoming_mode
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_growing_zero_restriction_family_history_preserves_remaining_growing_zero_incoming_mode
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_restriction_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingGrowingZeroIncomingModeGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_growing_zero_restriction_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history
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
                HighTerminalNongrowingRemainingGrowingZeroRestrictionGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_incoming_mode_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms nine_nine_thirteen_upper_source_bound
#print axioms nine_nine_thirteen_lower_source_cases
#print axioms nine_nine_thirteen_nongrowing_source
#print axioms four_nine_sixteen_growing_impossible
#print axioms four_nine_sixteen_nongrowing_source
#print axioms actual_four_nine_sixteen_impossible
#print axioms four_fourteen_sixteen_growing_impossible
#print axioms four_fourteen_sixteen_small_nongrowing_source
#print axioms four_fourteen_sixteen_five_nongrowing_source
#print axioms actual_four_fourteen_sixteen_nongrowing_predecessor
#print axioms two_seven_eight_zero_growing_impossible
#print axioms actual_two_seven_eight_zero_impossible
#print axioms actual_four_fourteen_sixteen_small_impossible
#print axioms nine_nine_thirteen_surviving_ports
#print axioms actual_nine_nine_thirteen_port_one_predecessor
#print axioms four_fourteen_sixteen_five_ports
#print axioms actual_four_fourteen_sixteen_five_predecessor
#print axioms two_seven_eight_two_growing_tail
#print axioms two_seven_eight_two_growing_shape
#print axioms actual_two_seven_eight_two_predecessor
#print axioms actual_nine_nine_thirteen_earlier_history
#print axioms refine_sixteen_ten_sixteen_restricted_history
#print axioms sixteen_ten_sixteen_restricted_preserves_incoming_history
#print axioms actual_sixteen_ten_sixteen_restricted_history
#print axioms refine_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_restriction_preserves_remaining_growing_zero_incoming_mode
#print axioms actual_eight_four_nine_four_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_restriction_family_history_preserves_remaining_growing_zero_incoming_mode
#print axioms high_terminal_nongrowing_remaining_growing_zero_restriction_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms high_terminal_nongrowing_remaining_growing_zero_restriction_six_eight_eight_history_preserves_remaining_growing_zero_incoming_mode
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_growing_zero_restriction_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_next_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms refine_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_growing_zero_restriction_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroRestriction
