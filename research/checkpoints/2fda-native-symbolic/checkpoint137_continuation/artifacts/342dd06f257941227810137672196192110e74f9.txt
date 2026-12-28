import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalHistory

/-!
The same actual terminal row [10,9,1,1+9*r] must have a growing predecessor
once its age is at least six. The proof excludes only its nongrowing incoming
mode, through three-column actual obstructions and the retained reverse carry.
The surviving growing source keeps both r values and every final reverse port.
All refinements extend the identical terminal witness already in the supplied
high-terminal history. Ten private structural/reflection utilities are exact
attributed copies from HighTerminalHistory and TenNineSixGrowingMode.
No inverse enumeration is used. Independent review and strict execution remain
pending for this source and its pending imported ancestors.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortBitRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingFirstBitRestriction
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortNongrowingFirstExclusion
open Actual196SevenHighIncomingGrowth
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstRestrictions
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstShape

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHeadBit

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstLowCaseHistory
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstMiddleBit

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighMiddleBit

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalBit
open Actual196TenNineSixExclusion

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstLowCaseExclusion

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalHistory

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

private theorem first_growing_below
    (v w : Nat) (p s : List Nat) (hsmall : w+1 < v)
    (h : OverflowTail (w :: p) s (v+9) 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds v 1 w a z (by decide) hz hy hv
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

private theorem width_five_of_unequal_middle_three
    (q : Nat → Nat) (L a b c : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 3 = [a,b,c]) (hne : b ≠ c) : 5 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change q 1 = b at h1
  change q 2 = c at h2
  by_cases h4 : L = 4
  · have hr := ha.2.2.2.1 1 (by omega)
    have heq : q 1 = q 2 := by simpa only [h4] using hr
    omega
  · omega

/-- The zero output with reverse carry one has source ten, not source zero. -/
private theorem zero_low_zero_reverse_one
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hsource := Nat.mod_add_div a 10
  have hreverse := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hv
  have heq : a = 10 := by omega
  have hport : z = 0 := by omega
  exact ⟨heq,hport,by simp [heq,SevenColumn.carry]⟩

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem two_twelve_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,4] s 0 0) :
    s = [1,6,2] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2 := by simpa using heq2
  have hport2 : z2 = 0 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem three_twelve_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,12,4] s 0 0) :
    s = [1,16,1] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem seven_four_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,4,10] s 0 0) :
    s = [3,12,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 10 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem fourteen_nine_zero_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,9,0] s 0 0) :
    s = [7,4,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨h2,hport2,hlow2⟩ := zero_low_zero_reverse_one a2 z2 ha2 hz2 hy2 hv2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem five_four_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,4,10] s 0 0) :
    s = [2,12,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hport0 : z0 = 1 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hzport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hport1 : z1 = 0 := by simpa using hzport1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 10 a2 1 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Exact nongrowing prefix on the supplied constructor chain. -/
theorem ten_nine_one_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,9,1] s 0 0) :
    s = [5,4,10] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hzport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hport0 : z0 = 0 := by simpa using hzport0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hzport2,hlow2⟩ := nongrowing_inverse_unique 1 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using heq2
  have hport2 : z2 = 1 := by simpa using hzport2
  rw [hlow2,hport2] at tail2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- The same following reverse carry bounds the third output below four. -/
theorem one_six_two_growing_impossible
    (s : List Nat) (h : OverflowTail [6,2] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨w,hw,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hreverse
  rw [hlow,heq] at tail
  obtain ⟨b,v,_r2,_hs2,_hb,hvbit,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hbound := growing_output_bounds 5 z 2 b v hz hvbit hy2 hv2
  omega

/-- The first emitted coefficient cannot exceed eleven. -/
theorem two_twelve_four_growing_impossible
    (s : List Nat) (h : OverflowTail [12,4] s 11 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv
  omega

/-- The next reverse carry removes source eight and forces the third output large. -/
theorem three_twelve_four_growing_impossible
    (s : List Nat) (h : OverflowTail [12,4] s 12 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,_hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_b,w,_r2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hsource := Nat.mod_add_div (a+1) 10
  have hreverse := Nat.mod_add_div (a+w) 10
  simp only [SevenColumn.carry] at hy2
  simp only [SevenColumn.lowDigit,SevenColumn.carry] at hv hv2
  omega

/-- A source-nine boundary followed by output ten forces source zero. -/
theorem five_four_ten_growing_source
    (s : List Nat) (h : OverflowTail [4,10] s 14 1 1) :
    s = [9,0] := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hpone,hzzero,ha9,hlow⟩ := growing_minus_one_balance
    5 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hzzero] at tail
  obtain ⟨b,w,_s2,hs1,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨v,hvbit,hreverse⟩ := tail2.outer_carry
  have hbzero : b = 0 := by
    have hmod := Nat.mod_add_div (b+1) 10
    simp only [SevenColumn.carry] at hy2 hreverse
    simp only [SevenColumn.lowDigit] at hv2
    omega
  cases tail2
  rw [hs0,hs1,ha9,hbzero]

theorem actual_one_six_two_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,6,2]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [6,2] (by decide) (by decide)
    one_six_two_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

theorem actual_two_twelve_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,12,4]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [12,4] (by decide) (by decide)
    two_twelve_four_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,12,4] ha hK ho hip
  have hsource := two_twelve_four_nongrowing_source _ hno
  exact actual_one_six_two_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_three_twelve_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,12,4]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 3 [12,4] (by decide) (by decide)
    three_twelve_four_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [3,12,4] ha hK ho hip
  have hsource := three_twelve_four_nongrowing_source _ hno
  have hzero := congrArg (fun s : List Nat => s.headD 0) hsource
  have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hsource
  change q 0 = 1 at hzero
  change q 1 = 16 at hsecond
  exact actual_one_large_impossible (t-1) K e (by omega) (by omega)
    he hzero (by omega)

theorem actual_seven_four_ten_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,10]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 7 [4,10] (by decide) (by decide)
    (fun s h => first_growing_below 7 4 [10] s (by decide) h) q K ha (by change 3 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [7,4,10] ha hK ho hip
  have hsource := seven_four_ten_nongrowing_source _ hno
  exact actual_three_twelve_four_impossible (t-1) K e (by omega) (by omega) he hsource

theorem actual_fourteen_nine_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,9,0]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [14,9,0] ha hK ho hip
  have hsource := fourteen_nine_zero_nongrowing_source _ hno
  exact actual_seven_four_ten_impossible (t-1) K e (by omega) (by omega) he hsource

private theorem five_four_ten_forward_growing_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 3 = [5,4,10]) :
    wordPrefix q 3 = [14,9,0] := by
  have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 2)
    (segment q 1 2) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 5 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 2 = [4,10] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [4,10] (segment q 1 2) 14 1 1 at htail
  have hs := five_four_ten_growing_source _ htail
  change q 0 :: segment q 1 2 = [14,9,0]
  rw [hzero,hs]

/-- Both incoming modes are excluded for this three-column actual prefix. -/
theorem actual_five_four_ten_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,4,10]) : False := by
  have hLfive := width_five_of_unequal_middle_three (columnSum d L) L 5 4 10
    (canonical_admissible _ _ _ hd) hL hp (by decide)
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 3 [5,4,10] ha (by omega) ho hip
    have hsource := five_four_ten_nongrowing_source _ hno
    exact actual_two_twelve_four_impossible (t-1) K e (by omega) (by omega) he hsource
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hsource := five_four_ten_forward_growing_source q K ha (by omega) ho1 hip
    exact actual_fourteen_nine_zero_impossible (t-1) K e (by omega) hK he hsource

/-- The fourth column is unrestricted in this incoming-mode theorem. -/
theorem actual_ten_nine_one_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [10,9,1]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,hz] using hwidth
      have hno := nongrowing_prefix q K 3 [10,9,1] ha (by omega) hz hip
      have hsource := ten_nine_one_nongrowing_source _ hno
      exact False.elim (actual_five_four_ten_impossible (t-1) K e
        (by omega) (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hwidth,hcols,ho,hKeq⟩

/-- The final actual reverse carry preserves the source-nine exception. -/
private theorem ten_nine_one_final_balance
    (r a z s : Nat) (hr : r < 2) (ha : a < 19)
    (hz : z < 2) (hs : s < 2)
    (hv : 1+9*r = lowDigit a 1 + lowDigit 11 z)
    (hy : SevenColumn.carry a s = z) :
    (r = 0 ∧ a = 9 ∧ z = 0 ∧ s = 0 ∧ SevenColumn.carry a 1 = 1) ∨
      (r = 1 ∧ a = 8+9*z ∧ SevenColumn.carry a 1 = z) := by
  have hrbit : r = 0 ∨ r = 1 := by omega
  rcases hrbit with hrzero | hrone
  · subst r
    have hmod := Nat.mod_add_div (a+1) 10
    simp only [SevenColumn.lowDigit] at hv
    simp only [SevenColumn.carry] at hy
    have hz0 : z = 0 := by omega
    have ha9 : a = 9 := by omega
    have hs0 : s = 0 := by omega
    exact Or.inl ⟨rfl,ha9,hz0,hs0,by simp [ha9,SevenColumn.carry]⟩
  · subst r
    have hmod := Nat.mod_add_div (a+1) 10
    have heq : a = 8+9*z := by
      have hzbit : z = 0 ∨ z = 1 := by omega
      rcases hzbit with hz0 | hz1
      · simp only [hz0,SevenColumn.lowDigit] at hv
        simp only [hz0,SevenColumn.carry] at hy
        omega
      · simp only [hz1,SevenColumn.lowDigit] at hv
        simp only [hz1,SevenColumn.carry] at hy
        omega
    have hlow : SevenColumn.carry a 1 = z := by
      rw [heq]
      simp only [SevenColumn.carry]
      omega
    exact Or.inr ⟨rfl,heq,hlow⟩

/-- These ports belong to the same actual source, including the terminal reverse port. -/
def TenNineOneGrowingPorts (q : Nat → Nat) (K z s : Nat) : Prop :=
  z < 2 ∧ s < 2 ∧
    z = DecimalDigits.carry q (K-3) ∧ s = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 0 ∧
    DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 1 ∧
    SevenColumn.carry (q 3) s = z

/-- Both original r values survive; source nine retains its distinct terminal port. -/
def TenNineOneGrowingSources (r : Nat) (q : Nat → Nat) (z s : Nat) : Prop :=
  (r = 0 ∧ z = 0 ∧ s = 0 ∧
    wordPrefix q 4 = [9,9,11,9] ∧ DecimalDigits.carry q 4 = 1) ∨
  (r = 1 ∧ wordPrefix q 4 = [9,9,11,8+9*z] ∧
    DecimalDigits.carry q 4 = z)

theorem ten_nine_one_forward_growing_source
    (q : Nat → Nat) (K r : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hr : r < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,9,1,1+9*r]) :
    ∃ z s, TenNineOneGrowingPorts q K z s ∧
      TenNineOneGrowingSources r q z s := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx1 : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx1,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hout0 := congrArg (fun a : List Nat => a.getD 0 0) hp
  have hout1 := congrArg (fun a : List Nat => a.getD 1 0) hp
  have hout2 := congrArg (fun a : List Nat => a.getD 2 0) hp
  have hout3 := congrArg (fun a : List Nat => a.getD 3 0) hp
  change nextColumns q K 0 = 10 at hout0
  change nextColumns q K 1 = 9 at hout1
  change nextColumns q K 2 = 1 at hout2
  change nextColumns q K 3 = 1+9*r at hout3
  have hemit0 := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit0
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := hout0.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hb := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z0,hz0,hy0⟩ := htail.outer_carry
  obtain ⟨_hbound,heq⟩ := overflowFirst_eq hq0 hz0 hy0 houter
  have hzero : q 0 = 9 := by
    change 9 = q 0 at heq
    exact heq.symm
  have hlow1 : DecimalDigits.carry q 1 = 0 := by
    change SevenColumn.carry (q 0) 0 = 0
    rw [hzero]
    decide
  have hb1 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hrev1 := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero,ho,hzero] at hrev1
  have hreverse1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have hdelay0 := folded_delay_update q K 0 ha.1 ha.2.2.2.1
  simp only [Nat.sub_zero,hzero,hreverse1] at hdelay0
  have hemit1 := folded_emission_overflow q K 1 (by omega) ho
  rw [hout1,hlow1,hdelay0] at hemit1
  change 9 = SevenColumn.lowDigit (q 1) 0 + SevenColumn.lowDigit 9 1 at hemit1
  have hq1 := ha.2.2.1 1 (by omega)
  have hfirst : q 1 = 9 := by
    have hmod := Nat.mod_add_div (q 1) 10
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hemit1
    omega
  have hlow2 : DecimalDigits.carry q 2 = 0 := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1) = 0
    rw [hfirst,hlow1]
    decide
  have hidx2 : K-1-1 = K-2 := by omega
  have hb2 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hrev2 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [hidx2,hfirst,hreverse1] at hrev2
  have hreverse2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have hdelay1 := folded_delay_update q K 1 (by omega) ha.2.2.2.1
  rw [hidx2,hfirst,hreverse2] at hdelay1
  have hemit2 := folded_emission_overflow q K 2 (by omega) ho
  rw [hout2,hlow2,hdelay1] at hemit2
  change 1 = SevenColumn.lowDigit (q 2) 0 + SevenColumn.lowDigit 9 1 at hemit2
  have hidx3 : K-1-2 = K-3 := by omega
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hrev3 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hidx3,hreverse2] at hrev3
  have hq2 := ha.2.2.1 2 (by omega)
  have hsecond : q 2 = 11 := by
    have hmod := Nat.mod_add_div (q 2) 10
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hemit2
    omega
  have hlow3 : DecimalDigits.carry q 3 = 1 := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2) = 1
    rw [hsecond,hlow2]
    decide
  let z := DecimalDigits.carry q (K-3)
  let s := DecimalDigits.carry q (K-4)
  have hz : z < 2 := by
    dsimp [z]
    omega
  have hs : s < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [s]
    omega
  have hdelay2 := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hidx3,hsecond] at hdelay2
  have hemit3 := folded_emission_overflow q K 3 (by omega) ho
  rw [hout3,hlow3,hdelay2] at hemit3
  change 1+9*r = SevenColumn.lowDigit (q 3) 1 + SevenColumn.lowDigit 11 z at hemit3
  have hidx4 : K-1-3 = K-4 := by omega
  have hterminal := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hidx4] at hterminal
  have hterminal' : SevenColumn.carry (q 3) s = z := hterminal.symm
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  have hlast := ten_nine_one_final_balance r (q 3) z s hr hq3 hz hs hemit3 hterminal'
  have hlow4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) 1 := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = SevenColumn.carry (q 3) 1
    rw [hlow3]
  refine ⟨z,s,⟨hz,hs,rfl,rfl,hlow1,hlow2,hlow3,hreverse1,hreverse2,hterminal'⟩,?_⟩
  rcases hlast with ⟨hr0,hthree,hz3,hs4,hlastlow⟩ | ⟨hr1,hthree,hlastlow⟩
  · left
    refine ⟨hr0,hz3,hs4,?_,hlow4.trans hlastlow⟩
    rw [prefix_four,hzero,hfirst,hsecond,hthree]
  · right
    refine ⟨hr1,?_,hlow4.trans hlastlow⟩
    rw [prefix_four,hzero,hfirst,hsecond,hthree]

/-- The same supplied actual row has a genuine growing predecessor with both terminal cases. -/
theorem actual_ten_nine_one_terminal_predecessor
    (t L r : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 6 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,9,1,1+9*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z s, TenNineOneGrowingPorts (columnSum e K) K z s ∧
        TenNineOneGrowingSources r (columnSum e K) z s := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [10,9,1] at hp3
  obtain ⟨e,K,he,hwidth,hcols,ho,hKeq⟩ :=
    actual_ten_nine_one_growing_predecessor t L d ht (by omega) hd hp3
  have hip := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨z,s,hports,hsource⟩ := ten_nine_one_forward_growing_source
    (columnSum e K) K r (canonical_admissible _ _ _ he) (by omega) hr ho hip
  exact ⟨e,K,he,hKeq,by omega,hwidth,hcols,ho,z,s,hports,hsource⟩

def HighTerminalIncomingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                  TenNineOneGrowingSources r (columnSum v N) z w

/-- Extend the identical retained final h,M; every earlier witness and port is unchanged. -/
theorem refine_high_terminal_incoming_history
    (t L : Nat) (d : Nat → Nat) (ht : 10 ≤ t)
    (history : HighTerminalFourStepHistory t L d) :
    HighTerminalIncomingHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource⟩ := history
  obtain ⟨v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hnewports,hnewsource⟩ :=
    actual_ten_nine_one_terminal_predecessor (t-4) M r h
      (by omega) hMsix hports.1 hh hsource
  have htime : t-4-1 = t-5 := by omega
  have hv' : Canonical (orbit 196 (t-5)) v N := by
    simpa only [htime] using hv
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv',hN,hNfive,hvw,hvc,hvo,z,w,hnewports,hnewsource⟩

theorem high_terminal_incoming_preserves_four_step
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalIncomingHistory t L d) :
    HighTerminalFourStepHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,_hnext⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource⟩

theorem actual_eight_four_nine_four_incoming_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalIncomingHistory t L d := by
  apply refine_high_terminal_incoming_history t L d ht
  exact actual_eight_four_nine_four_high_terminal_history t L d
    (by omega) hL hd hp

def SevenFamilyHighTerminalIncomingGrowingTwoStepHistory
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
          (b = 1 → HighTerminalIncomingHistory (t-2) H f)

def HighTerminalIncomingGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalIncomingGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalIncomingGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalIncomingGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalIncomingGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalIncomingGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalIncomingGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalIncomingGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalIncomingGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalIncomingGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalIncomingGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Retain the same f,H and all earlier fields, refining only its existing b=1 history. -/
theorem refine_seven_family_high_terminal_incoming_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalIncomingHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_incoming_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_incoming_family_history_preserves_high_terminal
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalFourStepHistory (t-2) H f := by
    intro hbone
    exact high_terminal_incoming_preserves_four_step (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_incoming_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_family_bone_width u a b c t L d hb
    (high_terminal_incoming_family_history_preserves_high_terminal u a b c t L d history)

theorem actual_seven_family_high_terminal_incoming_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalIncomingGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_incoming_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_incoming_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalIncomingGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_incoming_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_incoming_six_eight_eight_history_preserves_high_terminal
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalIncomingGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_incoming_family_history_preserves_high_terminal
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_incoming_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalIncomingGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_incoming_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_incoming_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalIncomingGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_incoming_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_incoming_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalIncomingGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_incoming_history w t L d ht hLfive
  exact actual_terminal_high_terminal_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_incoming_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalIncomingGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_incoming_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_incoming_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalIncomingGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_incoming_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_incoming_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalIncomingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_incoming_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_incoming_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalIncomingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_incoming_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_incoming_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalIncomingGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_incoming_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_incoming_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalIncomingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_incoming_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_incoming_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalIncomingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_incoming_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_incoming_history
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
                HighTerminalIncomingGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_incoming_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms two_twelve_four_nongrowing_source
#print axioms three_twelve_four_nongrowing_source
#print axioms seven_four_ten_nongrowing_source
#print axioms fourteen_nine_zero_nongrowing_source
#print axioms five_four_ten_nongrowing_source
#print axioms ten_nine_one_nongrowing_source
#print axioms one_six_two_growing_impossible
#print axioms two_twelve_four_growing_impossible
#print axioms three_twelve_four_growing_impossible
#print axioms five_four_ten_growing_source
#print axioms actual_one_six_two_impossible
#print axioms actual_two_twelve_four_impossible
#print axioms actual_three_twelve_four_impossible
#print axioms actual_seven_four_ten_impossible
#print axioms actual_fourteen_nine_zero_impossible
#print axioms actual_five_four_ten_impossible
#print axioms actual_ten_nine_one_growing_predecessor
#print axioms ten_nine_one_forward_growing_source
#print axioms actual_ten_nine_one_terminal_predecessor
#print axioms refine_high_terminal_incoming_history
#print axioms high_terminal_incoming_preserves_four_step
#print axioms actual_eight_four_nine_four_incoming_history
#print axioms refine_seven_family_high_terminal_incoming_history
#print axioms high_terminal_incoming_family_history_preserves_high_terminal
#print axioms high_terminal_incoming_family_bone_width
#print axioms actual_seven_family_high_terminal_incoming_history
#print axioms refine_six_eight_eight_high_terminal_incoming_history
#print axioms high_terminal_incoming_six_eight_eight_history_preserves_high_terminal
#print axioms actual_six_eight_eight_high_terminal_incoming_history
#print axioms refine_terminal_high_terminal_incoming_history
#print axioms actual_terminal_high_terminal_incoming_history
#print axioms refine_terminal_branch_high_terminal_incoming_history
#print axioms actual_both_ports_high_terminal_incoming_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_incoming_history
#print axioms actual_five_three_plus_high_terminal_incoming_history
#print axioms refine_next_high_terminal_incoming_history
#print axioms refine_third_high_terminal_incoming_history
#print axioms actual_zero_ports_third_high_terminal_incoming_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_incoming_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalIncomingMode
