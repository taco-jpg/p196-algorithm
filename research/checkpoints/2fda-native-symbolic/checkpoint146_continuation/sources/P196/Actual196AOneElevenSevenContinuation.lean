import P196.Actual196AOneElevenSevenRestriction

/-!
Continue the SAME surviving actual row [1,8,7,9]. Every predecessor is
obtained from its original canonical row and full next-column map.
The source-nine branch is considered independently of the retained source-fourteen
branch. No source is accepted by this text; strict Lean execution is pending.
Twelve private structural utilities below are exact attributed copies. Two
additional private frames are explicit adaptations of the existing actual carry APIs.
-/
namespace Actual196AOneElevenSevenContinuation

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
open Actual196AOneElevenSevenRestriction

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

/-- Structural adaptation of the existing actual growing four-column frame. -/
private theorem growing_prefix_frame
    (v : Nat) (p : List Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    q 0 = overflowFirst v ∧
      OverflowTail p (segment q 1 p.length) (overflowFirst v)
        (SevenColumn.carry (overflowFirst v) 0) 1 := by
  have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 p.length)
    (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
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
  have hzero : q 0 = overflowFirst v := heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 p.length = p at hrest
  rw [hrest,hzero] at htail
  exact ⟨hzero,htail⟩

/-- Equal-base adaptation retaining the two actual reverse carry indices. -/
private theorem growing_actual_equal_balance
    (q : Nat → Nat) (K i A p : Nat)
    (ha : Admissible K q) (hi : 0 < i) (hKi : i < K)
    (ho : DecimalDigits.carry q K = 1) (hp : p < 2)
    (hprev : q (i-1) = A+9*p)
    (hlow : DecimalDigits.carry q i = p)
    (hupper : DecimalDigits.carry q (K-i+1) = p)
    (hout : nextColumns q K i = A) :
    q i = 9*DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (i+1) = DecimalDigits.carry q (K-i) ∧
      DecimalDigits.carry q (K-i) ≤ p := by
  have hi0 : i-1+1 = i := by omega
  have hi1 : K-1-(i-1) = K-i := by omega
  have hi2 : K-(i-1) = K-i+1 := by omega
  have hdelay := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [hi0,hi1,hprev] at hdelay
  have hemit := folded_emission_overflow q K i hKi ho
  rw [hout,hlow,hdelay] at hemit
  change A = SevenColumn.lowDigit (q i) p +
    SevenColumn.lowDigit (A+9*p) (DecimalDigits.carry q (K-i)) at hemit
  have hprevious := (folded_carry_transition q K (i-1)
    (by omega) ha.2.2.2.1).2
  rw [hi1,hi2,hprev,hupper] at hprevious
  have hy : SevenColumn.carry (A+9*p) (DecimalDigits.carry q (K-i)) = p := by
    exact hprevious.symm
  have hreverse := (folded_carry_transition q K i hKi ha.2.2.2.1).2
  have hr : SevenColumn.carry (q i) (DecimalDigits.carry q (K-1-i)) =
      DecimalDigits.carry q (K-i) := by
    exact hreverse.symm
  have hbound := ha.2.2.1 i hKi
  have hzbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-i) (by omega)
  have hrbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-i) (by omega)
  obtain ⟨hsource,hnext,horder⟩ := growing_equal_balance A p (q i)
    (DecimalDigits.carry q (K-i)) (DecimalDigits.carry q (K-1-i))
    hp (by omega) (by omega) (by omega) hy hemit hr
  refine ⟨hsource,?_,horder⟩
  change SevenColumn.carry (q i) (DecimalDigits.carry q i) =
    DecimalDigits.carry q (K-i)
  rw [hlow]
  exact hnext

/-- The boundary output eighteen is handled directly, not by interior uniqueness. -/
theorem nongrowing_eighteen_upper_one_impossible
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 18 = SevenColumn.lowDigit a 0 + SevenColumn.lowDigit a z) : False := by
  have hlow := Nat.mod_add_div a 10
  have hhigh := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy hv
  omega

theorem eleven_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [11,18] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,_tail1⟩ := nongrowing_uncons tail0
  exact nongrowing_eighteen_upper_one_impossible a1 z1 ha1 hz1 hy1 hv1

theorem actual_eleven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [11,18]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 11 at h0
  have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
  have hno := nongrowing_prefix q K 2 [11,18] hadm (by omega) ho hip
  exact eleven_eighteen_nongrowing_impossible _ hno

theorem one_five_seventeen_growing_impossible
    (s : List Nat) (h : OverflowTail [5,17] s 10 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 4 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 4 z1 17 a2 z2 hz1 hz2 hy2 hv2
  omega

theorem actual_one_five_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,5,17]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [5,17] (by decide) (by decide)
    one_five_seventeen_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  omega

theorem two_eleven_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,11,14] s 0 0) :
    s = [1,5,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 11 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 14 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem two_eleven_fourteen_growing_second
    (s : List Nat) (h : OverflowTail [11,14] s 11 1 1) :
    s.headD 0 = 18 := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  have hsum := Nat.mod_add_div (a1+1) 10
  have hreverse := Nat.mod_add_div (a1+r1) 10
  have heq : a1 = 18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv1 hrev1
    omega
  rw [hs1]
  change a1 = 18
  exact heq

theorem actual_two_eleven_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,11,14]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 3 [2,11,14] hadm (by omega) ho hip
    have hs := two_eleven_fourteen_nongrowing_source _ hno
    exact actual_one_five_seventeen_impossible (t-1) K e (by omega) he hs
  · have hc := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨hfirst,htail⟩ := growing_prefix_frame 2 [11,14] q K hadm
      (by change 3 ≤ K; omega) ho1 hip
    have h0 : q 0 = 11 := by simpa [overflowFirst] using hfirst
    have htail' : OverflowTail [11,14] (segment q 1 2) 11 1 1 := by
      simpa [overflowFirst,SevenColumn.carry] using htail
    have h1 := two_eleven_fourteen_growing_second _ htail'
    change q 1 = 18 at h1
    have hs : wordPrefix q 2 = [11,18] := by rw [prefix_two,h0,h1]
    exact actual_eleven_eighteen_impossible (t-1) K e (by omega) he hs

theorem five_three_ten_growing_impossible
    (s : List Nat) (h : OverflowTail [3,10] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem five_three_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,3,10] s 0 0) :
    s = [2,11,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 10 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 14 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_five_three_ten_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,3,10]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [3,10] (by decide) (by decide)
    five_three_ten_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [5,3,10] hadm (by omega) ho hip
  have hs := five_three_ten_nongrowing_source _ hno
  exact actual_two_eleven_fourteen_impossible (t-1) K e (by omega) he hs

theorem five_eight_zero_growing_impossible
    (s : List Nat) (h : OverflowTail [8,0] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have hb := growing_output_bounds 3 z1 0 a2 z2 hz1 hz2 hy2 hv2
  omega

theorem five_eight_zero_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [5,8,0] s 0 0) : False := by
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 8 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have hz1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  have hlow := Nat.mod_add_div (a2+1) 10
  have hhigh := Nat.mod_add_div (a2+z2) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

theorem actual_five_eight_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,8,0]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [8,0] (by decide) (by decide)
    five_eight_zero_growing_impossible q K hadm
    (by change 3 ≤ K; omega) hip
  have hno := nongrowing_prefix q K 3 [5,8,0] hadm (by omega) ho hip
  exact five_eight_zero_nongrowing_impossible _ hno

/-- The third coefficient zero or nine retains the actual fourth reverse port. -/
theorem zero_nine_growing_terminal_source
    (u v a n : Nat) (hu : u < 2) (hv : v < 2)
    (ha : a < 19) (hn : n < 2)
    (hy : SevenColumn.carry (9*u) v = u)
    (he : 9 = SevenColumn.lowDigit a u + SevenColumn.lowDigit (9*u) v)
    (hr : SevenColumn.carry a n = v) :
    a = 9+9*v ∧ SevenColumn.carry a u = v ∧ u ≤ v := by
  have hlow := Nat.mod_add_div (a+u) 10
  have hhigh := Nat.mod_add_div (a+n) 10
  have hu' : u = 0 ∨ u = 1 := by omega
  have hv' : v = 0 ∨ v = 1 := by omega
  have hn' : n = 0 ∨ n = 1 := by omega
  refine ⟨?_,?_,?_⟩ <;>
    rcases hu' with rfl | rfl <;>
    rcases hv' with rfl | rfl <;>
    rcases hn' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- These are actual carry indices, not separately guessed port values. -/
def OneEightSevenNineGrowingPorts
    (q : Nat → Nat) (K p u v n : Nat) : Prop :=
  p < 2 ∧ u < 2 ∧ v < 2 ∧ n < 2 ∧
    (u ≤ p ∧ u ≤ v) ∧
    (p = DecimalDigits.carry q (K-1) ∧
      u = DecimalDigits.carry q (K-2) ∧
      v = DecimalDigits.carry q (K-3) ∧
      n = DecimalDigits.carry q (K-4)) ∧
    (DecimalDigits.carry q K = 1 ∧
      DecimalDigits.carry q 1 = 1 ∧
      DecimalDigits.carry q 2 = p ∧
      DecimalDigits.carry q 3 = u ∧
      DecimalDigits.carry q 4 = v) ∧
    (SevenColumn.carry 10 p = 1 ∧
      SevenColumn.carry (7+9*p) u = p ∧
      SevenColumn.carry (9*u) v = u ∧
      SevenColumn.carry (9+9*v) n = v) ∧
    wordPrefix q 4 = [10,7+9*p,9*u,9+9*v]

theorem one_eight_seven_nine_growing_source
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [1,8,7,9]) :
    ∃ p u v n, OneEightSevenNineGrowingPorts q K p u v n := by
  obtain ⟨hfirst,_htail⟩ := growing_prefix_frame 1 [8,7,9] q K ha
    (by change 4 ≤ K; exact hK) ho hp
  have h0 : q 0 = 10 := by simpa [overflowFirst] using hfirst
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let u := DecimalDigits.carry q (K-2)
  let v := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hubit : u < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [u]
    omega
  have hvbit : v < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [v]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 8 at he1
  change nextColumns q K 2 = 7 at he2
  change nextColumns q K 3 = 9 at he3
  have hi1 : K-1+1 = K := by omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 1 7 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 7+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  obtain ⟨h2,hc3,hup⟩ := growing_actual_equal_balance q K 2 7 p ha
    (by decide) (by omega) ho hpbit h1 hc2 hupper2 he2
  change q 2 = 9*u at h2
  change DecimalDigits.carry q 3 = u at hc3
  change u ≤ p at hup
  have hi12 : K-1-1 = K-2 := by omega
  have hrev2 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [hi12,h1] at hrev2
  have hr2 : SevenColumn.carry (7+9*p) u = p := by
    exact hrev2.symm
  have hi23 : K-1-2 = K-3 := by omega
  have hrev3 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi23,h2] at hrev3
  have hr3 : SevenColumn.carry (9*u) v = u := by
    exact hrev3.symm
  have hi34 : K-1-3 = K-4 := by omega
  have hrev4 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi34] at hrev4
  have hr4 : SevenColumn.carry (q 3) n = v := by
    exact hrev4.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi23,h2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at hemit
  change 9 = SevenColumn.lowDigit (q 3) u +
    SevenColumn.lowDigit (9*u) v at hemit
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  obtain ⟨h3,hlow4,huv⟩ := zero_nine_growing_terminal_source
    u v (q 3) n hubit hvbit hq3 hnbit hr3 hemit hr4
  have hc4 : DecimalDigits.carry q 4 = v := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = v
    rw [hc3]
    exact hlow4
  have hr1 : SevenColumn.carry 10 p = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hr4' : SevenColumn.carry (9+9*v) n = v := by
    rw [← h3]
    exact hr4
  have hprefix : wordPrefix q 4 = [10,7+9*p,9*u,9+9*v] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,u,v,n,hpbit,hubit,hvbit,hnbit,⟨hup,huv⟩,
    ⟨rfl,rfl,rfl,rfl⟩,⟨ho,hc1,hc2,hc3,hc4⟩,⟨hr1,hr2,hr3,hr4'⟩,hprefix⟩

def OneEightSevenNineActualGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ p u v n, OneEightSevenNineGrowingPorts (columnSum e K) K p u v n

theorem actual_one_eight_seven_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,9]) :
    OneEightSevenNineActualGrowingHistory t L d := by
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
  obtain ⟨p,u,v,n,hports⟩ := one_eight_seven_nine_growing_source q K hadm
    (by omega) ho hip
  exact ⟨e,K,he,hKL,by omega,hwidth,hcols,p,u,v,n,hports⟩

/-- No growing predecessor has the correlated source family of the SAME row. -/
theorem ten_seven_zero_family_growing_impossible
    (p u v : Nat) (hup : u ≤ p) (s : List Nat)
    (h : OverflowTail [7+9*p,9*u,9+9*v] s 9 0 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  have hz1' : z1 = 1 := by
    simp only [SevenColumn.carry] at hy1
    omega
  have hpzero : p = 0 := by
    rw [hz1'] at hv1
    simp only [SevenColumn.lowDigit,Nat.add_zero] at hv1
    omega
  have huzero : u = 0 := by omega
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  have hsum := Nat.mod_add_div a1 10
  have hreverse := Nat.mod_add_div (a1+r1) 10
  have h1 : a1 = 17 := by
    rw [hz1',hpzero] at hv1
    rw [hz1'] at hrev1
    simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
      Nat.mul_zero] at hv1 hrev1
    omega
  have hlow1 : SevenColumn.carry a1 0 = 1 := by rw [h1]; rfl
  rw [hlow1,h1,hz1',huzero] at tail1
  obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,_hy2,hv2,_tail2⟩ := overflow_uncons tail1
  simp only [SevenColumn.lowDigit,Nat.mul_zero] at hv2
  omega

/-- The boundary zero/nine/eighteen columns are handled without an interior inverse call. -/
theorem ten_seven_zero_family_nongrowing_source
    (p u v : Nat) (hp : p < 2) (hu : u < 2) (hv : v < 2)
    (hup : u ≤ p) (huv : u ≤ v) (s : List Nat)
    (h : NoOverflow [10,7+9*p,9*u,9+9*v] s 0 0) :
    (p = 0 ∧ u = 0 ∧ ∃ a, s = [5,3,10,a]) ∨
    (p = 1 ∧ u = 0 ∧ ∃ a, s = [5,8,0,a]) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (7+9*p) a1 0 0 z1
    (by omega) (by omega) (by omega) ha1 (by decide) hz1 hy1 hv1
  by_cases hpzero : p = 0
  · have huzero : u = 0 := by omega
    have h1 : a1 = 3 := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using heq1
    have hz1' : z1 = 1 := by simpa only [hpzero,Nat.mul_zero,Nat.add_zero] using hport1
    rw [hlow1,hz1',huzero] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    have hsum := Nat.mod_add_div a2 10
    have hreverse := Nat.mod_add_div (a2+z2) 10
    have h2 : a2 = 10 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
        Nat.mul_zero] at hy2 hv2
      omega
    obtain ⟨a3,_z3,_s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
    cases tail3
    left
    refine ⟨hpzero,huzero,a3,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2]
  · have hpone : p = 1 := by omega
    have h1 : a1 = 8 := by simpa only [hpone,Nat.mul_one] using heq1
    have hz1' : z1 = 0 := by simpa only [hpone,Nat.mul_one] using hport1
    rw [hlow1,hz1'] at tail1
    by_cases huzero : u = 0
    · rw [huzero] at tail1
      obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      have hsum := Nat.mod_add_div a2 10
      have hreverse := Nat.mod_add_div (a2+z2) 10
      have h2 : a2 = 0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
          Nat.mul_zero] at hy2 hv2
        omega
      obtain ⟨a3,_z3,_s4,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
      cases tail3
      right
      refine ⟨hpone,huzero,a3,?_⟩
      rw [hs0,hs1,hs2,hs3,h0,h1,h2]
    · have huone : u = 1 := by omega
      have hvone : v = 1 := by omega
      rw [huone,hvone] at tail1
      obtain ⟨a2,z2,_s3,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
      have hsum := Nat.mod_add_div a2 10
      have hreverse := Nat.mod_add_div (a2+z2) 10
      have h2 : a2 = 4 ∧ z2 = 1 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero,
          Nat.mul_one] at hy2 hv2
        constructor <;> omega
      have hlow2 : SevenColumn.carry a2 0 = 0 := by rw [h2.1]; rfl
      rw [hlow2,h2.2] at tail2
      obtain ⟨a3,z3,_s4,_hs3,ha3,hz3,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
      exact False.elim (nongrowing_eighteen_upper_one_impossible a3 z3 ha3 hz3 hy3 hv3)

theorem actual_ten_seven_zero_family_impossible
    (t L p u v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hpbit : p < 2) (hubit : u < 2) (hvbit : v < 2)
    (hup : u ≤ p) (huv : u ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,7+9*p,9*u,9+9*v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 4 [10,7+9*p,9*u,9+9*v]
      hadm (by omega) ho hip
    rcases ten_seven_zero_family_nongrowing_source p u v hpbit hubit hvbit
      hup huv _ hno with hleft | hright
    · obtain ⟨_hpzero,_huzero,a,hs⟩ := hleft
      have hthree := first_three_of_four q 5 3 10 a hs
      exact actual_five_three_ten_impossible (t-1) K e (by omega) he hthree
    · obtain ⟨_hpone,_huzero,a,hs⟩ := hright
      have hthree := first_three_of_four q 5 8 0 a hs
      exact actual_five_eight_zero_impossible (t-1) K e (by omega) he hthree
  · have hc := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_hfirst,htail⟩ := growing_prefix_frame 10 [7+9*p,9*u,9+9*v]
      q K hadm (by change 4 ≤ K; omega) ho1 hip
    have htail' : OverflowTail [7+9*p,9*u,9+9*v] (segment q 1 3) 9 0 1 := by
      simpa [overflowFirst,SevenColumn.carry] using htail
    exact ten_seven_zero_family_growing_impossible p u v hup _ htail'

theorem one_eight_seven_nine_width_six
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 4 ≤ L)
    (hp : wordPrefix q 4 = [1,8,7,9]) : 6 ≤ L := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 8 at h1
  change q 2 = 7 at h2
  change q 3 = 9 at h3
  by_contra hsmall
  have hcases : L = 4 ∨ L = 5 := by omega
  have hs := ha.2.2.2.1 1 (by omega)
  rcases hcases with hfour | hfive
  · have heq : q 1 = q 2 := by simpa only [hfour] using hs
    omega
  · have heq : q 1 = q 3 := by simpa only [hfive] using hs
    omega

/-- No added age premise is required; admissibility supplies the needed width. -/
theorem actual_one_eight_seven_nine_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,7,9]) : False := by
  have hLsix := one_eight_seven_nine_width_six (columnSum d L) L
    (canonical_admissible _ _ _ hd) hL hp
  obtain ⟨e,K,he,hKL,_hK,_hwidth,_hcols,p,u,v,_n,hports⟩ :=
    actual_one_eight_seven_nine_growing_history t L d (by omega) hd hp
  obtain ⟨hpbit,hubit,hvbit,_hnbit,⟨hup,huv⟩,_hindices,_hlower,
    _hreverse,hprefix⟩ := hports
  exact actual_ten_seven_zero_family_impossible (t-1) K p u v e
    (by omega) hpbit hubit hvbit hup huv he hprefix

/-- The SAME retained M witness contradicts the new local obstruction. -/
theorem two_sixteen_fifteen_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (history : TwoSixteenFifteenRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,e,K,he,hKL,_hwidth,_hcols,_ho,hprefix⟩ := history
  exact actual_one_eight_seven_nine_impossible (t-1) K e (by omega) he hprefix

theorem five_thirteen_twelve_plus_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (history : FiveThirteenTwelvePlusRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,e,K,_he,hKL,_hwidth,_hcols,_ho,_hprefix,hmore⟩ := history
  exact two_sixteen_fifteen_restricted_history_impossible (t-1) K z r e
    (by omega) hmore

theorem eleven_seven_five_plus_restricted_history_impossible
    (t L z r : Nat) (d : Nat → Nat)
    (history : ElevenSevenFivePlusRestrictedHistory t L z r d) : False := by
  obtain ⟨_hz,_hr,_hp,hL,e,K,_he,hKL,_hwidth,_hcols,_ho,_hprefix,hmore⟩ := history
  exact five_thirteen_twelve_plus_restricted_history_impossible (t-1) K z r e
    (by omega) hmore

theorem two_nine_one_restricted_history_impossible
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineOneRestrictedHistory t L d) : False := by
  obtain ⟨_hp,_hL,e,K,_he,_hKL,_hK,_hwidth,_hcols,_ho,z,r,_n,
    _hports,_hprefix,_hcases,_hzeroWidth,_hcenter,hmore⟩ := history
  exact eleven_seven_five_plus_restricted_history_impossible (t-1) K z r e hmore

theorem actual_two_nine_twelve_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,12,7]) : False := by
  exact two_nine_one_restricted_history_impossible t L d
    (actual_two_nine_twelve_seven_restricted_history t L d hL hd hp)

/-- This is exactly the old source-fourteen arm, including its actual ports. -/
def FiveNineSourceFourteenOnlyCases
    (_t L d a b : Nat) (g : Nat → Nat) : Prop :=
  a = 1 ∧ b = 1 ∧ wordPrefix (columnSum g L) 4 = [2,14,11,17] ∧
    FiveNineSourceFourteenPorts (columnSum g L) L d

theorem refine_five_nine_one_cases_to_source_fourteen
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineOneRefinedCases t L d a b g) :
    FiveNineSourceFourteenOnlyCases t L d a b g := by
  rcases history with hNine | hFourteen
  · obtain ⟨_hpos,_hprefix,_hports,_haone,hmore⟩ := hNine
    exact False.elim (two_nine_one_restricted_history_impossible t L g hmore)
  · exact hFourteen

theorem source_fourteen_only_preserves_refined_cases
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineSourceFourteenOnlyCases t L d a b g) :
    FiveNineOneRefinedCases t L d a b g := by
  exact Or.inr history

/-- Refine the supplied history without adding any time or width hypothesis. -/
theorem refine_five_nine_retained_cases_to_source_fourteen
    (t L d a b : Nat) (g : Nat → Nat) (ha : a < 2)
    (history : FiveNineRetainedGrowingCases t L d a b g) :
    FiveNineSourceFourteenOnlyCases t L d a b g := by
  exact refine_five_nine_one_cases_to_source_fourteen t L d a b g
    (refine_five_nine_one_cases_preserving_other_arm t L d a b g ha history)

theorem source_fourteen_only_preserves_original_retained_cases
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineSourceFourteenOnlyCases t L d a b g) :
    FiveNineRetainedGrowingCases t L d a b g := by
  exact five_nine_one_refinement_preserves_original_cases t L d a b g
    (source_fourteen_only_preserves_refined_cases t L d a b g history)

#print axioms nongrowing_eighteen_upper_one_impossible
#print axioms eleven_eighteen_nongrowing_impossible
#print axioms actual_eleven_eighteen_impossible
#print axioms one_five_seventeen_growing_impossible
#print axioms actual_one_five_seventeen_impossible
#print axioms two_eleven_fourteen_nongrowing_source
#print axioms two_eleven_fourteen_growing_second
#print axioms actual_two_eleven_fourteen_impossible
#print axioms five_three_ten_growing_impossible
#print axioms five_three_ten_nongrowing_source
#print axioms actual_five_three_ten_impossible
#print axioms five_eight_zero_growing_impossible
#print axioms five_eight_zero_nongrowing_impossible
#print axioms actual_five_eight_zero_impossible
#print axioms zero_nine_growing_terminal_source
#print axioms one_eight_seven_nine_growing_source
#print axioms actual_one_eight_seven_nine_growing_history
#print axioms ten_seven_zero_family_growing_impossible
#print axioms ten_seven_zero_family_nongrowing_source
#print axioms actual_ten_seven_zero_family_impossible
#print axioms one_eight_seven_nine_width_six
#print axioms actual_one_eight_seven_nine_impossible
#print axioms two_sixteen_fifteen_restricted_history_impossible
#print axioms five_thirteen_twelve_plus_restricted_history_impossible
#print axioms eleven_seven_five_plus_restricted_history_impossible
#print axioms two_nine_one_restricted_history_impossible
#print axioms actual_two_nine_twelve_seven_impossible
#print axioms refine_five_nine_one_cases_to_source_fourteen
#print axioms source_fourteen_only_preserves_refined_cases
#print axioms refine_five_nine_retained_cases_to_source_fourteen
#print axioms source_fourteen_only_preserves_original_retained_cases

end Actual196AOneElevenSevenContinuation
