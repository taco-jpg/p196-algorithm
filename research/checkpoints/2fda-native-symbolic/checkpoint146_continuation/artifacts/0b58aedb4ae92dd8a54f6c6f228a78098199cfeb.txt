import P196.Actual196AZeroElevenSevenExclusion

/-!
Refine the SAME retained source-nine a=1 history. Exact incoming rows and
all original z/r/n ports remain attached to their original canonical witnesses.
The surviving source-fourteen arm is unchanged. This new source is pending
independent review and strict Lean execution. Eleven private structural
utilities are exact attributed copies; their source pins are recorded separately.
-/
namespace Actual196AOneElevenSevenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch (forward_head_gt_ten_nongrowing)
open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroContinuation (growing_equal_balance)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory (growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort (FiveTwelveGrowingPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources
open Actual196AZeroElevenSevenExclusion
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingContinuation (FiveNineSourceNinePorts FiveNineSourceFourteenPorts)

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


/-- The third source entry is bounded uniformly for the new even-middle cases. -/
theorem seven_four_small_nongrowing_source
    (v : Nat) (hvlow : 2 ≤ v) (hvhigh : v ≤ 8)
    (s : List Nat) (h : NoOverflow [7,4,v] s 0 0) :
    s = [3,12,(v-1)/2] := by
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
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique v a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = (v-1)/2 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_seven_four_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hvlow : 2 ≤ v) (hvhigh : v ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,v]) : False := by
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
  have ho := short_forward_nongrowing 7 [4,v] (by decide) (by decide)
    (seven_four_growing_impossible v) q K hadm
    (by change 3 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [7,4,v] hadm hK ho hip
  have hsource := seven_four_small_nongrowing_source v hvlow hvhigh _ hno
  exact actual_three_twelve_small_impossible (t-1) K ((v-1)/2) e
    (by omega) (by omega) he hsource

theorem fourteen_eight_middle_nongrowing_source
    (b p z : Nat) (hb4 : 4 ≤ b) (hb8 : b ≤ 8)
    (hpbit : p < 2) (hzbit : z < 2)
    (s : List Nat) (h : NoOverflow [14,8+9*p,b+9*z] s 0 0) :
    s = [7,4+4*p,10*p+(b+9*z)/2] := by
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
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (b+9*z) a2 0 p z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10*p+(b+9*z)/2 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- The same actual predecessor excludes both first reverse-port values. -/
theorem actual_fourteen_eight_middle_impossible
    (t L b p z : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb4 : 4 ≤ b) (hb8 : b ≤ 8) (hpbit : p < 2) (hzbit : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,8+9*p,b+9*z]) : False := by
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
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 14 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [14,8+9*p,b+9*z] hadm (by omega) ho hip
  have hsource := fourteen_eight_middle_nongrowing_source b p z hb4 hb8 hpbit hzbit _ hno
  by_cases hpzero : p = 0
  · have hs : wordPrefix q 3 = [7,4,(b+9*z)/2] := by
      simpa only [hpzero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using hsource
    exact actual_seven_four_small_impossible (t-1) K ((b+9*z)/2) e
      (by omega) (by omega) (by omega) he hs
  · have hpone : p = 1 := by omega
    have hs : wordPrefix q 3 = [7,8,10+(b+9*z)/2] := by
      simpa only [hpone,Nat.mul_one] using hsource
    exact actual_seven_eight_large_impossible (t-1) K (10+(b+9*z)/2) e
      (by omega) (by omega) he hs


theorem five_thirteen_twelve_plus_growing_source
    (q : Nat → Nat) (K z r : Nat) (hadm : Admissible K q)
    (hK : 4 ≤ K) (hzbit : z < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,13,12+4*z,10*z+5*r]) :
    ∃ p u, p < 2 ∧ u < 2 ∧
      wordPrefix q 3 = [14,8+9*p,4+4*z+9*u] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 13 (12+4*z) (10*z+5*r)
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let u := DecimalDigits.carry q (K-2)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hubit : u < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [u]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change nextColumns q K 1 = 13 at he1
  change nextColumns q K 2 = 12+4*z at he2
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 8 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 8+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  have he2' : nextColumns q K 2 = 8+(4+4*z) := by omega
  obtain ⟨h2,_hc3⟩ := growing_actual_interior_balance q K 2 8 (4+4*z) p hadm
    (by decide) (by omega) ho (by omega) (by omega) hpbit h1 hc2 hupper2 he2'
  change q 2 = 4+4*z+9*u at h2
  refine ⟨p,u,hpbit,hubit,?_⟩
  rw [prefix_three,h0,h1,h2]

theorem five_thirteen_twelve_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2)
    (s : List Nat) (h : NoOverflow [5,13,12+4*z,10*z+5*r] s 0 0) :
    s = [2,16,15+2*z,9+5*z+3*r] := by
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
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (12+4*z) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 15+2*z := by omega
  have hz2' : z2 = 1 := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 9+5*z+3*r := by
    have hzc : z = 0 ∨ z = 1 := by omega
    have hrc : r = 0 ∨ r = 1 := by omega
    rcases hzc with rfl | rfl <;> rcases hrc with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- Every growing alternative leads to the same forbidden actual source. -/
theorem actual_five_thirteen_twelve_plus_nongrowing_predecessor
    (t L z r : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,12+4*z,10*z+5*r]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,16,15+2*z,9+5*z+3*r] := by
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
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · exact hz
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨p,u,hpbit,hubit,hsource⟩ :=
        five_thirteen_twelve_plus_growing_source q K z r hadm (by omega) hzbit hone hip
      exact False.elim (actual_fourteen_eight_middle_impossible
        (t-1) K (4+4*z) p u e hK (by omega) (by omega) hpbit hubit he hsource)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [5,13,12+4*z,10*z+5*r] hadm (by omega) ho hip
  have hsource := five_thirteen_twelve_plus_nongrowing_source z r hzbit hrbit _ hno
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource⟩


theorem one_eight_seven_large_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (tail0 : OverflowTail [8,7,v] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2,_horder⟩ := growing_equal_balance 7 z1 a2 z2 r2
    hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 0 z2 v a3 z3 hz2 hz3
    (by simpa only [Nat.zero_add] using hy3)
    (by simpa only [Nat.zero_add] using hv3)
  omega

theorem one_eight_eight_large_growing_impossible
    (v : Nat) (hvlarge : 12 ≤ v) (s : List Nat)
    (tail0 : OverflowTail [8,8,v] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 1 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 1 z2 v a3 z3 hz2 hz3 hy3 hv3
  omega

theorem actual_one_eight_seven_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hvlarge : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 7 v
    (by decide) (by decide) q K hadm (by omega) ho hip
  exact one_eight_seven_large_growing_impossible v hvlarge _ htail

theorem actual_one_eight_eight_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hvlarge : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,8,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 8 v
    (by decide) (by decide) q K hadm (by omega) ho hip
  exact one_eight_eight_large_growing_impossible v hvlarge _ htail


theorem two_sixteen_fifteen_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2) (s : List Nat)
    (h : NoOverflow [2,16,15+2*z,9+5*z+3*r] s 0 0) :
    ∃ v, s = [1,8,7+z,v] ∧
      ((z = 0 ∧ r = 0 ∧ (v = 9 ∨ v = 14)) ∨
       (z = 0 ∧ r = 1 ∧ v = 16) ∨
       (z = 1 ∧ v = 17+r)) := by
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
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (15+2*z) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7+z := by omega
  have hz2' : z2 = 1 := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hcases :
      (z = 0 ∧ r = 0 ∧ (a3 = 9 ∨ a3 = 14)) ∨
      (z = 0 ∧ r = 1 ∧ a3 = 16) ∨
      (z = 1 ∧ a3 = 17+r) := by
    have hzc : z = 0 ∨ z = 1 := by omega
    have hrc : r = 0 ∨ r = 1 := by omega
    rcases hzc with rfl | rfl <;> rcases hrc with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 <;> omega
  cases tail3
  refine ⟨a3,?_,hcases⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

def TwoSixteenFifteenRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [1,8,7,9]

/-- The fourth entry keeps all nongrowing alternatives before the impossible ones are removed. -/
theorem actual_two_sixteen_fifteen_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,16,15+2*z,9+5*z+3*r]) :
    TwoSixteenFifteenRestrictedHistory t L z r d := by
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
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 16 at h1
  have ho := ZeroGapBSecondActual.front_jump_no_overflow q K hadm (by omega) (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,16,15+2*z,9+5*z+3*r] hadm hK ho hip
  obtain ⟨v,hsource,hcases⟩ := two_sixteen_fifteen_plus_nongrowing_source z r hzbit hrbit _ hno
  rcases hcases with hzero | hone | htwo
  · obtain ⟨hz,hr,hv⟩ := hzero
    rcases hv with hv9 | hv14
    · have hs : wordPrefix q 4 = [1,8,7,9] := by
        simpa only [hz,Nat.add_zero,hv9] using hsource
      exact ⟨hz,hr,e,K,he,hKL,hwidth,hcols,ho,hs⟩
    · have hs : wordPrefix q 4 = [1,8,7,14] := by
        simpa only [hz,Nat.add_zero,hv14] using hsource
      exact False.elim (actual_one_eight_seven_large_impossible
        (t-1) K 14 e (by omega) (by decide) he hs)
  · obtain ⟨hz,_hr,hv16⟩ := hone
    have hs : wordPrefix q 4 = [1,8,7,16] := by
      simpa only [hz,Nat.add_zero,hv16] using hsource
    exact False.elim (actual_one_eight_seven_large_impossible
      (t-1) K 16 e (by omega) (by decide) he hs)
  · obtain ⟨hz,hv⟩ := htwo
    have hs : wordPrefix q 4 = [1,8,8,17+r] := by
      simpa only [hz,hv] using hsource
    exact False.elim (actual_one_eight_eight_large_impossible
      (t-1) K (17+r) e (by omega) (by omega) he hs)

def FiveThirteenTwelvePlusRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [2,16,15+2*z,9+5*z+3*r] ∧
      TwoSixteenFifteenRestrictedHistory (t-1) K z r e

theorem actual_five_thirteen_twelve_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,12+4*z,10*z+5*r]) :
    FiveThirteenTwelvePlusRestrictedHistory t L z r d := by
  obtain ⟨e,K,he,hKL,hwidth,hcols,ho,hsource⟩ :=
    actual_five_thirteen_twelve_plus_nongrowing_predecessor t L z r d hL hzbit hrbit hd hp
  have hmore := actual_two_sixteen_fifteen_plus_restricted_history
    (t-1) K z r e (by omega) hzbit hrbit he hsource
  exact ⟨hmore.1,hmore.2.1,e,K,he,hKL,hwidth,hcols,ho,hsource,hmore⟩


theorem eleven_seven_five_plus_nongrowing_source
    (z r : Nat) (hzbit : z < 2) (hrbit : r < 2)
    (s : List Nat) (h : NoOverflow [11,7,5+9*z,2+9*r] s 0 0) :
    s = [5,13,12+4*z,10*z+5*r] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (5+9*z) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 12+4*z := by omega
  have hz2' : z2 = z := by omega
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (2+9*r) a3 1 z z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 10*z+5*r := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def ElevenSevenFivePlusRestrictedHistory
    (t L z r : Nat) (d : Nat → Nat) : Prop :=
  z = 0 ∧ r = 0 ∧
    wordPrefix (columnSum d L) 4 = [11,7,5+9*z,2+9*r] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,13,12+4*z,10*z+5*r] ∧
      FiveThirteenTwelvePlusRestrictedHistory (t-1) K z r e

theorem actual_eleven_seven_five_plus_restricted_history
    (t L z r : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hzbit : z < 2) (hrbit : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,7,5+9*z,2+9*r]) :
    ElevenSevenFivePlusRestrictedHistory t L z r d := by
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
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0 = 11 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [11,7,5+9*z,2+9*r] hadm (by omega) ho hip
  have hsource := eleven_seven_five_plus_nongrowing_source z r hzbit hrbit _ hno
  have hmore := actual_five_thirteen_twelve_plus_restricted_history
    (t-1) K z r e (by omega) hzbit hrbit he hsource
  exact ⟨hmore.1,hmore.2.1,hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hmore⟩

/-- Keep every original port and width condition alongside the new same-witness chain. -/
def TwoNineOneRestrictedHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,12,7] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases 1 0 z r n (columnSum e K) ∧
        ((1 : Nat) = 0 → 8 ≤ K) ∧ (K = 7 → (1 : Nat) = 1 ∧ r = 0) ∧
        ElevenSevenFivePlusRestrictedHistory (t-1) K z r e

theorem refine_two_nine_one_same_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L 1 d) :
    TwoNineOneRestrictedHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter⟩ := history
  have hp1 : wordPrefix (columnSum d L) 4 = [2,9,12,7] := by
    simpa only [Nat.mul_one] using hp
  have hprefix4 : wordPrefix (columnSum e K) 4 = [11,7,5+9*z,2+9*r] := by
    rcases hcases with hzero | hone
    · have hbad : (1 : Nat) = 0 := hzero.1
      omega
    · simpa only [Nat.mul_zero,Nat.add_zero] using hone.2.1
  have hmore := actual_eleven_seven_five_plus_restricted_history
    (t-1) K z r e hK hports.2.1 hports.2.2.1 he hprefix4
  exact ⟨hp1,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter,hmore⟩

theorem two_nine_one_restricted_preserves_original_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineOneRestrictedHistory t L d) :
    TwoNineActualGrowingHistory t L 1 d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter,_hmore⟩ := history
  have hp1 : wordPrefix (columnSum d L) 4 = [2,9,10+2*1,2+5*1] := by
    simpa only [Nat.mul_one] using hp
  exact ⟨hp1,hL,e,K,he,hKL,hK,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hzeroWidth,hcenter⟩

theorem actual_two_nine_twelve_seven_restricted_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,12,7]) :
    TwoNineOneRestrictedHistory t L d := by
  have hp1 : wordPrefix (columnSum d L) 4 = [2,9,10+2*1,2+5*1] := by
    simpa only [Nat.mul_one] using hp
  exact refine_two_nine_one_same_history t L d
    (actual_two_nine_shape_growing_history t L 1 d hL (by decide) hd hp1)


/-- The original source-fourteen alternative is kept verbatim. -/
def FiveNineOneRefinedCases
    (t L d a b : Nat) (g : Nat → Nat) : Prop :=
  (1 ≤ d+b ∧ wordPrefix (columnSum g L) 4 = [2,9,10+2*a,2*b+5*a] ∧
    FiveNineSourceNinePorts (columnSum g L) L d a b ∧
    a = 1 ∧ TwoNineOneRestrictedHistory t L g) ∨
  (a = 1 ∧ b = 1 ∧ wordPrefix (columnSum g L) 4 = [2,14,11,17] ∧
    FiveNineSourceFourteenPorts (columnSum g L) L d)

theorem refine_five_nine_one_cases_preserving_other_arm
    (t L d a b : Nat) (g : Nat → Nat) (ha : a < 2)
    (history : FiveNineRetainedGrowingCases t L d a b g) :
    FiveNineOneRefinedCases t L d a b g := by
  rcases history with hNine | hFourteen
  · obtain ⟨hpos,hprefix,hports,hprevious⟩ := hNine
    have haone := two_nine_growing_history_first_bit_one t L a g ha hprevious
    have hone : TwoNineActualGrowingHistory t L 1 g := by
      simpa only [haone] using hprevious
    exact Or.inl ⟨hpos,hprefix,hports,haone,refine_two_nine_one_same_history t L g hone⟩
  · exact Or.inr hFourteen

theorem five_nine_one_refinement_preserves_original_cases
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineOneRefinedCases t L d a b g) :
    FiveNineRetainedGrowingCases t L d a b g := by
  rcases history with hNine | hFourteen
  · obtain ⟨hpos,hprefix,hports,haone,hmore⟩ := hNine
    have hprevious := two_nine_one_restricted_preserves_original_history t L g hmore
    have hsame : TwoNineActualGrowingHistory t L a g := by
      simpa only [haone] using hprevious
    exact Or.inl ⟨hpos,hprefix,hports,hsame⟩
  · exact Or.inr hFourteen

end Actual196AOneElevenSevenRestriction

#print axioms Actual196AOneElevenSevenRestriction.seven_four_small_nongrowing_source
#print axioms Actual196AOneElevenSevenRestriction.actual_seven_four_small_impossible
#print axioms Actual196AOneElevenSevenRestriction.fourteen_eight_middle_nongrowing_source
#print axioms Actual196AOneElevenSevenRestriction.actual_fourteen_eight_middle_impossible
#print axioms Actual196AOneElevenSevenRestriction.five_thirteen_twelve_plus_growing_source
#print axioms Actual196AOneElevenSevenRestriction.five_thirteen_twelve_plus_nongrowing_source
#print axioms Actual196AOneElevenSevenRestriction.actual_five_thirteen_twelve_plus_nongrowing_predecessor
#print axioms Actual196AOneElevenSevenRestriction.one_eight_seven_large_growing_impossible
#print axioms Actual196AOneElevenSevenRestriction.one_eight_eight_large_growing_impossible
#print axioms Actual196AOneElevenSevenRestriction.actual_one_eight_seven_large_impossible
#print axioms Actual196AOneElevenSevenRestriction.actual_one_eight_eight_large_impossible
#print axioms Actual196AOneElevenSevenRestriction.two_sixteen_fifteen_plus_nongrowing_source
#print axioms Actual196AOneElevenSevenRestriction.actual_two_sixteen_fifteen_plus_restricted_history
#print axioms Actual196AOneElevenSevenRestriction.actual_five_thirteen_twelve_plus_restricted_history
#print axioms Actual196AOneElevenSevenRestriction.eleven_seven_five_plus_nongrowing_source
#print axioms Actual196AOneElevenSevenRestriction.actual_eleven_seven_five_plus_restricted_history
#print axioms Actual196AOneElevenSevenRestriction.refine_two_nine_one_same_history
#print axioms Actual196AOneElevenSevenRestriction.two_nine_one_restricted_preserves_original_history
#print axioms Actual196AOneElevenSevenRestriction.actual_two_nine_twelve_seven_restricted_history
#print axioms Actual196AOneElevenSevenRestriction.refine_five_nine_one_cases_preserving_other_arm
#print axioms Actual196AOneElevenSevenRestriction.five_nine_one_refinement_preserves_original_cases
