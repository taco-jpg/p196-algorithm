import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstLowCaseHistory

/-!
A necessary middle-port restriction on the a=1,b=0,x=0 branch.
The arbitrary-fourth actual prefix [16,8,13,u] reaches a head-one
fourth-column obstruction through four genuine nongrowing predecessors.
Source-nine and emitted-nine alternatives are retained by exact bounds.
The previously supplied low-case continuation and every other history arm remain.
Eleven private structural utilities are exact attributed inherited copies.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighMiddleBit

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

private theorem source_nine_first_output_lower
    (u : Nat) (p s : List Nat)
    (h : OverflowTail (u :: p) s 9 1 0) : 9 ≤ u := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hz0 : z = 0 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz0] at hv
  have h9 : SevenColumn.lowDigit 9 0 = 9 := by decide
  rw [h9] at hv
  omega

private theorem high_zero_source_bound
    (a z : Nat) (hy : SevenColumn.carry a z = 0) : a ≤ 9 := by
  simp only [SevenColumn.carry] at hy
  omega


private theorem high_one_source_bounds
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1) : 9 ≤ a ∧ a ≤ 18 := by
  simp only [SevenColumn.carry] at hy
  constructor <;> omega

/-- At zero/zero ports, the actual output bound includes emitted nine. -/
private theorem zero_zero_large_source_bounds
    (u a z : Nat) (hu : 9 ≤ u) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : u = lowDigit a 0 + lowDigit a z) :
    4 ≤ a ∧ a ≤ 9 := by
  have hsum : a+z < 10 := by
    simp only [SevenColumn.carry] at hy
    omega
  have ha : a < 10 := by omega
  simp only [SevenColumn.lowDigit,Nat.add_zero,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hsum] at hv
  constructor <;> omega

/-- Source nine remains allowed at the low/high zero/one boundary. -/
private theorem zero_one_small_source_bounds
    (u a z : Nat) (hu : u ≤ 9) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : u = lowDigit a 0 + lowDigit a z) :
    9 ≤ a ∧ a ≤ 14 := by
  have hmod0 := Nat.mod_add_div a 10
  have hmod1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hv
  constructor <;> omega

/-- At low/high ports one/one, an output at least nine forces source>=14. -/
private theorem one_one_large_source_lower
    (u a z : Nat) (hu : 9 ≤ u) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : u = lowDigit a 1 + lowDigit a z) : 14 ≤ a := by
  have hmod0 := Nat.mod_add_div (a+1) 10
  have hmod1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry] at hy
  simp only [SevenColumn.lowDigit] at hv
  omega

/-- The same next reverse carry bounds the intermediate source; output10
then forces source0, whose next contribution is at most one. -/
private theorem source_nine_zero_next_upper
    (u : Nat) (s : List Nat)
    (h : OverflowTail [10,u] s 9 1 0) : u ≤ 10 := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,tail⟩ := overflow_uncons h
  have hz0 : z = 0 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz0] at hv tail
  obtain ⟨b,z2,_r2,_hs2,_hb,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have habound := high_zero_source_bound a z2 hy2
  have ha0 : a = 0 := by
    have hmod := Nat.mod_add_div (a+1) 10
    simp only [SevenColumn.lowDigit] at hv
    omega
  rw [ha0] at hv2
  have hlow : SevenColumn.carry 0 1 = 0 := by decide
  rw [hlow] at hv2
  have hmod := Nat.mod_lt (b+0) (by decide : 0 < 10)
  have hsmall : 0+z2 < 10 := by omega
  simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hsmall] at hv2
  omega

theorem one_zero_ten_large_growing_impossible
    (u : Nat) (hu : 14 ≤ u)
    (s : List Nat) (h : OverflowTail [0,10,u] s 10 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    1 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail
  have hbound := source_nine_zero_next_upper u _ tail
  omega

theorem two_one_one_growing_impossible
    (s : List Nat) (h : OverflowTail [1,1] s 11 1 1) : False := by
  obtain ⟨a,z,_r,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance
    2 1 a z (by decide) (by decide) ha hz hy hv
  rw [hlow,ha9,hz0] at tail
  have hbound := source_nine_first_output_lower 1 [] _ tail
  omega


theorem sixteen_eight_thirteen_nongrowing_source
    (u : Nat) (s : List Nat) (h : NoOverflow [16,8,13,u] s 0 0) :
    ∃ a, 9 ≤ a ∧ a ≤ 18 ∧ s = [8,4,6,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 16 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 8 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 4 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 6 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hlo,hhi⟩ := high_one_source_bounds a3 z3 ha3 hz3 hy3
  cases tail3
  refine ⟨a3,hlo,hhi,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem eight_four_six_large_nongrowing_source
    (u : Nat) (hu : 9 ≤ u)
    (s : List Nat) (h : NoOverflow [8,4,6,u] s 0 0) :
    ∃ a, 4 ≤ a ∧ a ≤ 9 ∧ s = [4,2,3,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 4 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 6 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hlo,hhi⟩ := zero_zero_large_source_bounds u a3 z3 hu hz3 hy3 hv3
  cases tail3
  refine ⟨a3,hlo,hhi,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem four_two_three_small_nongrowing_source
    (u : Nat) (hu : u ≤ 9)
    (s : List Nat) (h : NoOverflow [4,2,3,u] s 0 0) :
    ∃ a, 9 ≤ a ∧ a ≤ 14 ∧ s = [2,1,1,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using heq1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hlo,hhi⟩ := zero_one_small_source_bounds u a3 z3 hu ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,hlo,hhi,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem two_one_one_large_nongrowing_source
    (u : Nat) (hu : 9 ≤ u)
    (s : List Nat) (h : NoOverflow [2,1,1,u] s 0 0) :
    ∃ a, 14 ≤ a ∧ a ≤ 18 ∧ s = [1,0,10,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 1 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hlo := one_one_large_source_lower u a3 z3 hu ha3 hz3 hy3 hv3
  have hhi : a3 ≤ 18 := by omega
  cases tail3
  refine ⟨a3,hlo,hhi,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]


theorem one_zero_ten_large_width
    (u L : Nat) (q : Nat → Nat)
    (hu : 14 ≤ u) (hL : 4 ≤ L) (ha : Admissible L q)
    (hp : wordPrefix q 4 = [1,0,10,u]) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 1 at h0
  change q 3 = u at h3
  by_cases hfour : L = 4
  · have hsym := ha.2.2.2.1 0 (by omega)
    rw [hfour] at hsym
    change q 0 = q 3 at hsym
    rw [h0,h3] at hsym
    omega
  · omega

theorem actual_one_zero_ten_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hu : 14 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,10,u]) : False := by
  have hLfive := one_zero_ten_large_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hK : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hzero := short_forward_nongrowing 1 [0,10,u] (by decide) (by decide)
    (one_zero_ten_large_growing_impossible u hu) q K ha (by change 4 ≤ K; omega) hip
  omega

theorem actual_two_one_one_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L) (hu : 9 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,1,1,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [2,1,1] at hp3
  have hip3 := (image_three q K L d (by omega) hcols).trans hp3
  have ho := short_forward_nongrowing 2 [1,1] (by decide) (by decide)
    two_one_one_growing_impossible q K ha (by change 3 ≤ K; omega) hip3
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hno := nongrowing_prefix q K 4 [2,1,1,u] ha (by omega) ho hip
  obtain ⟨v,hlo,_hhi,hsource⟩ := two_one_one_large_nongrowing_source u hu _ hno
  exact actual_one_zero_ten_large_impossible (t-1) K v e
    (by omega) (by omega) hlo he hsource

theorem actual_four_two_three_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L) (hu : u ≤ 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,2,3,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [4,2,3] at hp3
  have hip3 := (image_three q K L d (by omega) hcols).trans hp3
  have ho := short_forward_nongrowing 4 [2,3] (by decide) (by decide)
    (fun s h => first_growing_below 4 2 [3] s (by decide) h)
    q K ha (by change 3 ≤ K; omega) hip3
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hno := nongrowing_prefix q K 4 [4,2,3,u] ha (by omega) ho hip
  obtain ⟨v,hlo,_hhi,hsource⟩ := four_two_three_small_nongrowing_source u hu _ hno
  exact actual_two_one_one_large_impossible (t-1) K v e
    (by omega) (by omega) hlo he hsource

theorem actual_eight_four_six_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hu : 9 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,6,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [8,4,6] at hp3
  have hip3 := (image_three q K L d (by omega) hcols).trans hp3
  have ho := short_forward_nongrowing 8 [4,6] (by decide) (by decide)
    (fun s h => first_growing_below 8 4 [6] s (by decide) h)
    q K ha (by change 3 ≤ K; omega) hip3
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hno := nongrowing_prefix q K 4 [8,4,6,u] ha (by omega) ho hip
  obtain ⟨v,_hlo,hhi,hsource⟩ := eight_four_six_large_nongrowing_source u hu _ hno
  exact actual_four_two_three_small_impossible (t-1) K v e
    (by omega) (by omega) hhi he hsource

theorem actual_sixteen_eight_thirteen_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,8,13,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 16 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [16,8,13,u] ha (by omega) ho hip
  obtain ⟨v,hlo,_hhi,hsource⟩ := sixteen_eight_thirteen_nongrowing_source u _ hno
  exact actual_eight_four_six_large_impossible (t-1) K v e
    (by omega) (by omega) hlo he hsource

theorem actual_sixteen_eight_third_bit
    (t L y u : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 4 ≤ L) (hy : y < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,8,4+9*y,u]) :
    y = 0 := by
  by_cases hyzero : y = 0
  · exact hyzero
  · have hyone : y = 1 := by omega
    have hbad : wordPrefix (columnSum d L) 4 = [16,8,13,u] := by
      simpa only [hyone] using hp
    exact False.elim (actual_sixteen_eight_thirteen_impossible t L u d ht hL hd hbad)


def SevenFamilyHighMiddleBitGrowingTwoStepHistory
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
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H = K ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 0 ∧
          (a = 0 → LowCaseFourStepHistory
            (10+((u-6+9*c)/2-3+9*z-1)/2) (t-2) H f)

/-- The restriction concerns the same supplied e,K; f,H and the low-case
continuation are retained without replacement. -/
theorem refine_seven_family_high_middle_bit_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyLowCaseGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighMiddleBitGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,hbit,hmiddle,
    f,H,hf,hH,hfwidth,hfcols,hfo,hchain⟩ := history
  have hLfive := seven_family_width L u a b c (columnSum d L)
    hL hu ha hb hc (canonical_admissible _ _ _ hd) hp
  have hnew : a = 1 → b = 0 → x = 0 → y = 0 := by
    intro ha1 hb0 hx0
    rcases hshape with hcase | hcase | hcase
    · have ha0 := hcase.1
      omega
    · rcases hcase.2.2.2 with h9 | h14
      · have hsource := h9.2.1
        have hsource' : wordPrefix (columnSum e K) 4 =
            [16,8,4+9*y,7+9*z] := by
          simpa only [hx0,Nat.mul_zero,Nat.add_zero] using hsource
        exact actual_sixteen_eight_third_bit (t-1) K y (7+9*z) e
          (by omega) (by omega) hports.2.1 he hsource'
      · have hsource := h14.2.1
        have hsource' : wordPrefix (columnSum e K) 4 =
            [16,8,4+9*y,9+9*z] := by
          simpa only [hx0,Nat.mul_zero,Nat.add_zero] using hsource
        exact actual_sixteen_eight_third_bit (t-1) K y (9+9*z) e
          (by omega) (by omega) hports.2.1 he hsource'
    · have hb1 := hcase.2.1
      omega
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,hbit,hmiddle,hnew,
    f,H,hf,hH,hfwidth,hfcols,hfo,hchain⟩

theorem high_middle_bit_family_history_preserves_low_case
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighMiddleBitGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyLowCaseGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,hbit,hmiddle,_hnew,
    f,H,hf,hH,hfwidth,hfcols,hfo,hchain⟩ := history
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,hbit,hmiddle,
    f,H,hf,hH,hfwidth,hfcols,hfo,hchain⟩

theorem actual_seven_family_high_middle_bit_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighMiddleBitGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_middle_bit_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_low_case_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

def HighMiddleBitGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighMiddleBitGrowingTwoStepHistory u a b c (t-2) H f

/-- The same seven-family row at t-2 carries the high middle-bit implication. -/
theorem refine_six_eight_eight_high_middle_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 5 ≤ L)
    (history : LowCaseGrowingFirstSixEightEightHistory u t L d) :
    HighMiddleBitGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_middle_bit_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_middle_bit_six_eight_eight_history_preserves_low_case
    (u t L : Nat) (d : Nat → Nat)
    (history : HighMiddleBitGrowingFirstSixEightEightHistory u t L d) :
    LowCaseGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_middle_bit_family_history_preserves_low_case
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_middle_bit_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighMiddleBitGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_middle_bit_history t L u d ht hLfive
  exact actual_six_eight_eight_low_case_history t L u d (by omega) hL hu hd hp

def HighMiddleBitGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighMiddleBitGrowingFirstSixEightEightHistory u (t-4) N h

theorem refine_terminal_high_middle_bit_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 5 ≤ L)
    (history : LowCaseGrowingFirstTerminalEightStepHistory w t L d) :
    HighMiddleBitGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_middle_bit_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_middle_bit_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighMiddleBitGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_middle_bit_history w t L d ht hLfive
  exact actual_terminal_low_case_history t L w d (by omega) hL hw hd hp

def HighMiddleBitGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighMiddleBitGrowingFirstTerminalEightStepHistory w t L d

theorem refine_terminal_branch_high_middle_bit_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : LowCaseGrowingFirstTerminalBranchHistory v w c t L d) :
    HighMiddleBitGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_middle_bit_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_middle_bit_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighMiddleBitGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_middle_bit_history v w c t L d hw ht hL hd
  exact actual_both_ports_low_case_terminal_history v w c t L d
    hw (by omega) hL hd hs

def HighMiddleBitGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighMiddleBitGrowingFirstTerminalBranchHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_high_middle_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 13 ≤ t) (hL : 5 ≤ L)
    (history : LowCaseGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighMiddleBitGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_middle_bit_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_middle_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 13 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighMiddleBitGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_middle_bit_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_low_case_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

def HighMiddleBitGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighMiddleBitGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_high_middle_bit_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 14 ≤ t) (hL : 4 ≤ L)
    (history : LowCaseGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighMiddleBitGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_middle_bit_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def HighMiddleBitGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighMiddleBitGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_third_high_middle_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 21 ≤ t) (hL : 6 ≤ L)
    (history : LowCaseGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighMiddleBitGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_middle_bit_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_middle_bit_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 21 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighMiddleBitGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_middle_bit_history t L d r z ht hL
  exact actual_zero_ports_third_low_case_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_middle_bit_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 25 ≤ t) (hL : 7 ≤ L)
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
                HighMiddleBitGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_low_case_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_middle_bit_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms one_zero_ten_large_growing_impossible
#print axioms two_one_one_growing_impossible
#print axioms sixteen_eight_thirteen_nongrowing_source
#print axioms eight_four_six_large_nongrowing_source
#print axioms four_two_three_small_nongrowing_source
#print axioms two_one_one_large_nongrowing_source
#print axioms one_zero_ten_large_width
#print axioms actual_one_zero_ten_large_impossible
#print axioms actual_two_one_one_large_impossible
#print axioms actual_four_two_three_small_impossible
#print axioms actual_eight_four_six_large_impossible
#print axioms actual_sixteen_eight_thirteen_impossible
#print axioms actual_sixteen_eight_third_bit
#print axioms refine_seven_family_high_middle_bit_history
#print axioms high_middle_bit_family_history_preserves_low_case
#print axioms actual_seven_family_high_middle_bit_history
#print axioms refine_six_eight_eight_high_middle_bit_history
#print axioms high_middle_bit_six_eight_eight_history_preserves_low_case
#print axioms actual_six_eight_eight_high_middle_bit_history
#print axioms refine_terminal_high_middle_bit_history
#print axioms actual_terminal_high_middle_bit_history
#print axioms refine_terminal_branch_high_middle_bit_history
#print axioms actual_both_ports_high_middle_bit_terminal_history
#print axioms refine_nongrowing_branch_high_middle_bit_history
#print axioms actual_five_three_plus_high_middle_bit_history
#print axioms refine_next_high_middle_bit_history
#print axioms refine_third_high_middle_bit_history
#print axioms actual_zero_ports_third_high_middle_bit_history
#print axioms actual_nine_thirteen_bzero_third_high_middle_bit_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighMiddleBit
