import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingFirstPort

/-!
Continue the same surviving first-port-zero predecessor history.
The new two-row transport retains every earlier canonical row, pointwise map,
width equation, original terminal alternative and unrelated port.
All copied private utilities are attributed to complete exact defining sources.
No inverse search, finite census or proof execution is used by this author package.
This source remains pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort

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

theorem one_eight_small_growing_impossible
    (u : Nat) (hu : u ≤ 5) (s : List Nat)
    (h : OverflowTail [8,u] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨haeq,hlow⟩ := growing_source_balance 1 7 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,haeq] at hv2
  rw [haeq] at hy2
  have hbound := growing_output_bounds 7 z u b w hz hw hy2 hv2
  omega

theorem actual_one_eight_small_impossible
    (t L u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hu : u ≤ 5)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,8,u]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [8,u] (by decide) (by decide)
    (one_eight_small_growing_impossible u hu) q K ha
    (by change 3 ≤ K; omega) hip
  omega

theorem two_sixteen_four_plus_nongrowing_source
    (x : Nat) (hx : x < 2) (s : List Nat)
    (h : NoOverflow [2,16,4+3*x] s 0 0) : s = [1,8,2+x] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 8 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (4+3*x) a2 0 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2+x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem five_twelve_ten_plus_nongrowing_source
    (x : Nat) (hx : x < 2) (s : List Nat)
    (h : NoOverflow [5,12,10+5*x] s 0 0) : s = [2,16,4+3*x] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 16 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (10+5*x) a2 1 0 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 4+3*x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem eleven_five_two_plus_nongrowing_source
    (x : Nat) (hx : x < 2) (s : List Nat)
    (h : NoOverflow [11,5,2+9*x] s 0 0) : s = [5,12,10+5*x] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (2+9*x) a2 1 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10+5*x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_two_sixteen_four_plus_nongrowing_predecessor
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,16,4+3*x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [1,8,2+x] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun a : List Nat => a.getD 0 0) hip
  have h1 := congrArg (fun a : List Nat => a.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 16 at h1
  have ho := ZeroGapBSecondActual.front_jump_no_overflow q K ha (by omega) (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,16,4+3*x] ha hK ho hip
  have hsource := two_sixteen_four_plus_nongrowing_source x hx _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

theorem actual_two_sixteen_four_plus_impossible
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,16,4+3*x]) : False := by
  obtain ⟨e,K,he,hKeq,_hwidth,_hcols,_ho,hsource⟩ :=
    actual_two_sixteen_four_plus_nongrowing_predecessor t L x d hL hx hd hp
  exact actual_one_eight_small_impossible (t-1) K (2+x) e (by omega) (by omega) he hsource

theorem actual_five_twelve_ten_plus_growing_predecessor
    (t L x : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,12,10+5*x]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,hzero] using hwidth
      have hno := nongrowing_prefix q K 3 [5,12,10+5*x] ha hK hzero hip
      have hsource := five_twelve_ten_plus_nongrowing_source x hx _ hno
      exact False.elim (actual_two_sixteen_four_plus_impossible
        (t-1) K x e (by omega) hx he hsource)
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

def ElevenFiveNongrowingPorts (q : Nat → Nat) (K x k : Nat) : Prop :=
  k < 2 ∧ k = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (K-1) = 1 ∧ DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 1-x ∧ SevenColumn.carry (q 3) k = 1-x

theorem eleven_five_two_forward_nongrowing_ports
    (q : Nat → Nat) (K x u : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hx : x < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [11,5,2+9*x,u]) :
    ∃ k, ElevenFiveNongrowingPorts q K x k ∧
      wordPrefix q 3 = [5,12,10+5*x] ∧ q 3 < 19 ∧
      u = lowDigit (q 3) 1 + lowDigit (q 3) k := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (nextColumns q K) 3 = [11,5,2+9*x] at hp3
  have hno := nongrowing_prefix q K 3 [11,5,2+9*x] ha (by omega) ho hp3
  have hprefix := eleven_five_two_plus_nongrowing_source x hx _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 5 at h0
  change q 1 = 12 at h1
  change q 2 = 10+5*x at h2
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 11 at he0
  change nextColumns q K 1 = 5 at he1
  change nextColumns q K 2 = 2+9*x at he2
  change nextColumns q K 3 = u at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 1
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
    omega
  have hi1 : K-1-1 = K-2 := by omega
  have hi2 : K-1-2 = K-3 := by omega
  have hi3 : K-1-3 = K-4 := by omega
  have hr1bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hr2bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hr3bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  change nextColumns q K 0 =
    (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi1,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi2,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1-x := by
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with rfl | rfl <;> omega
  let k := DecimalDigits.carry q (K-4)
  have hk : k < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have ht := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi3,hr3] at ht
  have hy : SevenColumn.carry (q 3) k = 1-x := ht.symm
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hu : u = lowDigit (q 3) 1 + lowDigit (q 3) k := by
    change u = (q 3+1)%10 + (q 3+DecimalDigits.carry q (K-4))%10
    simpa only [hi3,he3,hc3] using em3
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  exact ⟨k,⟨hk,rfl,hc1,hc2,hc3,hr1,hr2,hr3,hy⟩,hprefix,hq3,hu⟩

theorem actual_eleven_five_two_nongrowing_predecessor
    (t L x u : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hx : x < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,5,2+9*x,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ k, ElevenFiveNongrowingPorts (columnSum e K) K x k ∧
        wordPrefix (columnSum e K) 3 = [5,12,10+5*x] ∧ columnSum e K 3 < 19 ∧
        u = lowDigit (columnSum e K 3) 1 + lowDigit (columnSum e K 3) k := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 11 at hhead
  have ho := eleven_image_nongrowing q K ha hhead
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨k,hports,hprefix,hq3,hem⟩ :=
    eleven_five_two_forward_nongrowing_ports q K x u ha (by omega) hx ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,k,hports,hprefix,hq3,hem⟩

private theorem nongrowing_nine_low_one_high_one
    (a k : Nat) (ha : a < 19) (hk : k < 2)
    (hy : SevenColumn.carry a k = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a k) :
    a = 14 ∧ k = 0 ∧ SevenColumn.carry a 1 = 1 := by
  have hkcase : k = 0 ∨ k = 1 := by omega
  rcases hkcase with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    refine ⟨?_,?_,?_⟩ <;> omega

def ElevenFiveRemainingNongrowingSources
    (v x y : Nat) (q : Nat → Nat) (k : Nat) : Prop :=
  (v = 9 ∧ wordPrefix q 4 = [5,12,10+5*x,10*(1-x)+3+4*y] ∧
    k = y ∧ DecimalDigits.carry q 4 = 1-x) ∨
  (v = 11 ∧ y = 0 ∧ x = 0 ∧ wordPrefix q 4 = [5,12,10,14] ∧
    k = 0 ∧ DecimalDigits.carry q 4 = 1) ∨
  (v = 11 ∧ y = 1 ∧ wordPrefix q 4 = [5,12,10+5*x,10*(1-x)+8] ∧
    k = 1 ∧ DecimalDigits.carry q 4 = 1-x) ∨
  (v = 12 ∧ x = 0 ∧ y = 1 ∧ wordPrefix q 4 = [5,12,10,14] ∧
    k = 0 ∧ DecimalDigits.carry q 4 = 1)

theorem eleven_five_remaining_nongrowing_sources
    (v x y n K k : Nat) (target q : Nat → Nat)
    (_hx : x < 2) (hybit : y < 2)
    (hsource : TwoSevenSevenGrowingSources v target 0 x y n)
    (hports : ElevenFiveNongrowingPorts q K x k)
    (hprefix : wordPrefix q 3 = [5,12,10+5*x])
    (ha : q 3 < 19)
    (hem : target 3 = lowDigit (q 3) 1 + lowDigit (q 3) k) :
    ElevenFiveRemainingNongrowingSources v x y q k := by
  obtain ⟨hk,_hkactual,_hc1,_hc2,hc3,_hr1,_hr2,_hr3,hreverse⟩ := hports
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 5 at h0
  change q 1 = 12 at h1
  change q 2 = 10+5*x at h2
  have hc4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = (q 3+1)/10
    rw [hc3]
  rcases hsource with ⟨hv,hp,_htlow⟩ | ⟨hv,hp,_htlow,hzero⟩ |
    ⟨hv,hxzero,hyone,_hnone,hp,_htlow⟩
  · have ht3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change target 3 = 7+9*y at ht3
    rw [ht3] at hem
    obtain ⟨heq,hport,hlow⟩ := nongrowing_inverse_unique (7+9*y) (q 3) 1 (1-x) k
      (by omega) (by omega) (by omega) ha (by decide) hk hreverse hem
    have h3 : q 3 = 10*(1-x)+3+4*y := by
      have hycase : y = 0 ∨ y = 1 := by omega
      rcases hycase with rfl | rfl <;> simpa using heq
    have hkyeq : k = y := by
      have hycase : y = 0 ∨ y = 1 := by omega
      rcases hycase with rfl | rfl <;> simpa using hport
    exact Or.inl ⟨hv,by rw [prefix_four,h0,h1,h2,h3],hkyeq,hc4.trans hlow⟩
  · have ht3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change target 3 = 9+9*y at ht3
    rw [ht3] at hem
    by_cases hyzero : y = 0
    · obtain ⟨hxzero,_hnzero⟩ := hzero hyzero
      have hyone' : SevenColumn.carry (q 3) k = 1 := by
        simpa only [hxzero,Nat.sub_zero] using hreverse
      have hem9 : 9 = lowDigit (q 3) 1 + lowDigit (q 3) k := by
        simpa only [hyzero,Nat.mul_zero,Nat.add_zero] using hem
      obtain ⟨h3,hkzero,hlow⟩ := nongrowing_nine_low_one_high_one (q 3) k ha hk hyone' hem9
      exact Or.inr (Or.inl ⟨hv,hyzero,hxzero,
        by rw [prefix_four,h0,h1,h2,h3,hxzero],hkzero,hc4.trans hlow⟩)
    · have hyone : y = 1 := by omega
      have hem18 : 18 = lowDigit (q 3) 1 + lowDigit (q 3) k := by
        simpa only [hyone] using hem
      obtain ⟨heq,hport,hlow⟩ := nongrowing_eighteen_source (q 3) 1 (1-x) k
        ha (by decide) hk hreverse hem18
      have h3 : q 3 = 10*(1-x)+8 := by simpa using heq
      have hkone : k = 1 := by simpa using hport
      exact Or.inr (Or.inr (Or.inl ⟨hv,hyone,
        by rw [prefix_four,h0,h1,h2,h3],hkone,hc4.trans hlow⟩))
  · have ht3 := congrArg (fun s : List Nat => s.getD 3 0) hp
    change target 3 = 9 at ht3
    rw [ht3] at hem
    have hyone' : SevenColumn.carry (q 3) k = 1 := by
      simpa only [hxzero,Nat.sub_zero] using hreverse
    obtain ⟨h3,hkzero,hlow⟩ := nongrowing_nine_low_one_high_one (q 3) k ha hk hyone' hem
    exact Or.inr (Or.inr (Or.inr ⟨hv,hxzero,hyone,
      by rw [prefix_four,h0,h1,h2,h3,hxzero],hkzero,hc4.trans hlow⟩))

def FiveTwelveGrowingPorts (q : Nat → Nat) (K p z r n : Nat) : Prop :=
  p < 2 ∧ z < 2 ∧ r < 2 ∧ n < 2 ∧
    p = DecimalDigits.carry q (K-1) ∧ z = DecimalDigits.carry q (K-2) ∧
    r = DecimalDigits.carry q (K-3) ∧ n = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = p ∧
    DecimalDigits.carry q 3 = z ∧
    SevenColumn.carry (q 2) r = z ∧ SevenColumn.carry (q 3) n = r

theorem five_twelve_forward_growing_ports
    (q : Nat → Nat) (K x v : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hx : x < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,12,10+5*x,v]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      wordPrefix q 3 = [14,7+9*p,3+5*x+9*z] ∧ q 3 < 19 ∧
      v = lowDigit (q 3) z + lowDigit (3+5*x+9*z) r ∧
      3+5*x ≤ v+1 ∧ v ≤ 3+5*x+10 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hi1 : K-1+1 = K := by omega
  rw [Nat.sub_self,hi1,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 5 at he0
  change nextColumns q K 1 = 12 at he1
  change nextColumns q K 2 = 10+5*x at he2
  change nextColumns q K 3 = v at he3
  have em0 := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using em0
  have houter : 5 = 1 + SevenColumn.lowDigit (q 0) 0 := he0.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hb := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z0,hz0,hy0⟩ := htail.outer_carry
  obtain ⟨_hbound,heq⟩ := overflowFirst_eq hq0 hz0 hy0 houter
  have h0 : q 0 = 14 := by
    change 14 = q 0 at heq
    exact heq.symm
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hz : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hr : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hn : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 7 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 7+9*p at h1
  change DecimalDigits.carry q 2 = p at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by rw [hi2]
  have he2' : nextColumns q K 2 = 7+(3+5*x) := by omega
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 7 (3+5*x) p ha
    (by decide) (by omega) ho (by omega) (by omega) hpbit h1 hc2 hupper2 he2'
  change q 2 = 3+5*x+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi3,h2] at hreverse2
  have hy : SevenColumn.carry (3+5*x+9*z) r = z := hreverse2.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi3,h2] at hdelay
  have em3 := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at em3
  change v = lowDigit (q 3) z + lowDigit (3+5*x+9*z) r at em3
  have hreverse3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi4] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  have hbound := growing_output_bounds (3+5*x) z v (q 3) r hz hr hy em3
  refine ⟨p,z,r,n,⟨hpbit,hz,hr,hn,rfl,rfl,rfl,rfl,hc1,hc2,hc3,?_,hterminal⟩,
    ?_,hq3,em3,hbound.1,hbound.2⟩
  · rw [h2]
    exact hy
  · rw [prefix_three,h0,h1,h2]

private theorem growing_three_thirteen_terminal
    (z a r n : Nat) (hz : z < 2) (ha : a < 19) (hr : r < 2) (hn : n < 2)
    (hy : SevenColumn.carry (3+9*z) r = z)
    (hv : 13 = lowDigit a z + lowDigit (3+9*z) r)
    (hreverse : SevenColumn.carry a n = r) :
    z = 0 ∧ r = 1 ∧ a = 9 ∧ n = 1 ∧ SevenColumn.carry a z = 0 := by
  have hprev := Nat.mod_add_div (3+9*z+r) 10
  have hsource := Nat.mod_add_div (a+z) 10
  have hrev := Nat.mod_add_div (a+n) 10
  have hrem : (a+z)%10 < 10 := Nat.mod_lt _ (by decide)
  simp only [SevenColumn.carry] at hy hreverse
  simp only [SevenColumn.lowDigit] at hv
  rw [hy] at hprev
  rw [hreverse] at hrev
  have hz0 : z = 0 := by omega
  have hr1 : r = 1 := by omega
  have ha9 : a = 9 := by omega
  have hn1 : n = 1 := by omega
  have hlow : SevenColumn.carry a z = 0 := by
    simp only [SevenColumn.carry]
    omega
  exact ⟨hz0,hr1,ha9,hn1,hlow⟩

def RemainingSecondPortSources
    (v x y : Nat) (d q : Nat → Nat) (k p z r n : Nat) : Prop :=
  (v = 9 ∧ x = 0 ∧ y = 0 ∧ k = 0 ∧
    wordPrefix d 4 = [5,12,10,13] ∧ DecimalDigits.carry d 4 = 1 ∧
    wordPrefix q 4 = [14,7+9*p,3,9] ∧
    z = 0 ∧ r = 1 ∧ n = 1 ∧ DecimalDigits.carry q 4 = 0) ∨
  (v = 9 ∧ x = 1 ∧ y = 1 ∧ k = 1 ∧
    wordPrefix d 4 = [5,12,15,7] ∧ DecimalDigits.carry d 4 = 0 ∧
    wordPrefix q 4 = [14,7+9*p,17,9] ∧
    z = 1 ∧ r = 0 ∧ n = 0 ∧ DecimalDigits.carry q 4 = 1) ∨
  (v = 11 ∧ x = 1 ∧ y = 1 ∧ k = 1 ∧
    wordPrefix d 4 = [5,12,15,8] ∧ DecimalDigits.carry d 4 = 0 ∧
    wordPrefix q 4 = [14,7+9*p,8+9*z,9*r] ∧
    r ≤ z ∧ (r = 1 → n = 1) ∧ DecimalDigits.carry q 4 = r)

theorem remaining_second_port_sources
    (v x y K k p z r n : Nat) (d q : Nat → Nat)
    (hx : x < 2) (hybit : y < 2)
    (hprevious : ElevenFiveRemainingNongrowingSources v x y d k)
    (hports : FiveTwelveGrowingPorts q K p z r n)
    (hprefix : wordPrefix q 3 = [14,7+9*p,3+5*x+9*z])
    (ha : q 3 < 19)
    (hem : d 3 = lowDigit (q 3) z + lowDigit (3+5*x+9*z) r) :
    RemainingSecondPortSources v x y d q k p z r n := by
  obtain ⟨_hp,hz,hr,hn,_hpa,_hza,_hra,_hna,_hc1,_hc2,hc3,hy,hreverse⟩ := hports
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 14 at h0
  change q 1 = 7+9*p at h1
  change q 2 = 3+5*x+9*z at h2
  rw [h2] at hy
  have hbound := growing_output_bounds (3+5*x) z (d 3) (q 3) r hz hr hy hem
  have hc4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) z := by
    change (q 3+DecimalDigits.carry q 3)/10 = (q 3+z)/10
    rw [hc3]
  rcases hprevious with ⟨hv,hd,hk,hdlow⟩ |
    ⟨_hv,_hyzero,hxzero,hd,_hk,_hdlow⟩ |
    ⟨hv,hyone,hd,hk,hdlow⟩ |
    ⟨_hv,hxzero,_hyone,hd,_hk,_hdlow⟩
  · have hd3 := congrArg (fun s : List Nat => s.getD 3 0) hd
    change d 3 = 10*(1-x)+3+4*y at hd3
    have hxy : x = y := by omega
    have hxcase : x = 0 ∨ x = 1 := by omega
    rcases hxcase with hxzero | hxone
    · have hyzero : y = 0 := by omega
      have hys : SevenColumn.carry (3+9*z) r = z := by
        simpa only [hxzero,Nat.mul_zero,Nat.add_zero] using hy
      have hems : 13 = lowDigit (q 3) z + lowDigit (3+9*z) r := by
        rw [hd3] at hem
        simpa only [hxzero,hyzero] using hem
      obtain ⟨hz0,hr1,h3,hn1,hlow⟩ :=
        growing_three_thirteen_terminal z (q 3) r n hz ha hr hn hys hems hreverse
      have hdp : wordPrefix d 4 = [5,12,10,13] := by
        simpa only [hxzero,hyzero] using hd
      have hdl : DecimalDigits.carry d 4 = 1 := by simpa only [hxzero] using hdlow
      have hqp : wordPrefix q 4 = [14,7+9*p,3,9] := by
        rw [prefix_four,h0,h1,h2,h3,hxzero,hz0]
      exact Or.inl ⟨hv,hxzero,hyzero,by omega,hdp,hdl,hqp,hz0,hr1,hn1,hc4.trans hlow⟩
    · have hyone : y = 1 := by omega
      have hys : SevenColumn.carry (8+9*z) r = z := by simpa only [hxone] using hy
      have hems : 8-1 = lowDigit (q 3) z + lowDigit (8+9*z) r := by
        rw [hd3] at hem
        simpa only [hxone,hyone] using hem
      obtain ⟨hz1,hr0,h3,hlow⟩ :=
        growing_minus_one_balance 8 z (q 3) r (by decide) hz ha hr hys hems
      have hn0 : n = 0 := by
        rw [h3,hr0] at hreverse
        simp only [SevenColumn.carry] at hreverse
        omega
      have hdp : wordPrefix d 4 = [5,12,15,7] := by simpa only [hxone,hyone] using hd
      have hdl : DecimalDigits.carry d 4 = 0 := by simpa only [hxone] using hdlow
      have hqp : wordPrefix q 4 = [14,7+9*p,17,9] := by
        rw [prefix_four,h0,h1,h2,h3,hxone,hz1]
      exact Or.inr (Or.inl ⟨hv,hxone,hyone,by omega,hdp,hdl,hqp,hz1,hr0,hn0,hc4.trans hlow⟩)
  · have hd3 := congrArg (fun s : List Nat => s.getD 3 0) hd
    change d 3 = 14 at hd3
    exfalso
    omega
  · have hd3 := congrArg (fun s : List Nat => s.getD 3 0) hd
    change d 3 = 10*(1-x)+8 at hd3
    have hxone : x = 1 := by omega
    have hys : SevenColumn.carry (8+9*z) r = z := by simpa only [hxone] using hy
    have hems : 8 = lowDigit (q 3) z + lowDigit (8+9*z) r := by
      rw [hd3] at hem
      simpa only [hxone] using hem
    obtain ⟨h3,hlow,horder⟩ := growing_equal_balance 8 z (q 3) r n hz ha hr hn hys hems hreverse
    have hnterm : r = 1 → n = 1 := by
      intro hrone
      rw [h3,hrone] at hreverse
      simp only [SevenColumn.carry] at hreverse
      omega
    have hdp : wordPrefix d 4 = [5,12,15,8] := by simpa only [hxone] using hd
    have hdl : DecimalDigits.carry d 4 = 0 := by simpa only [hxone] using hdlow
    have hqp : wordPrefix q 4 = [14,7+9*p,8+9*z,9*r] := by
      rw [prefix_four,h0,h1,h2,h3,hxone]
    exact Or.inr (Or.inr ⟨hv,hxone,hyone,hk,hdp,hdl,hqp,horder,hnterm,hc4.trans hlow⟩)
  · have hd3 := congrArg (fun s : List Nat => s.getD 3 0) hd
    change d 3 = 14 at hd3
    exfalso
    omega

theorem remaining_second_port_growing_width
    (v x y K k p z r n : Nat) (d q : Nat → Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hs : RemainingSecondPortSources v x y d q k p z r n) : 5 ≤ K := by
  by_cases hfour : K = 4
  · have hsym := ha.2.2.2.1 0 (by omega)
    have hsym' : q 0 = q 3 := by simpa only [hfour] using hsym
    rcases hs with ⟨_hv,_hx,_hy,_hk,_hd,_hl,hq,_hz,_hr,_hn,_hc⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hl,hq,_hz,_hr,_hn,_hc⟩ |
      ⟨_hv,_hx,_hy,_hk,_hd,_hl,hq,_horder,_hn,_hc⟩
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hq
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hq
      change q 0 = 14 at h0
      change q 3 = 9 at h3
      omega
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hq
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hq
      change q 0 = 14 at h0
      change q 3 = 9 at h3
      omega
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hq
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hq
      change q 0 = 14 at h0
      change q 3 = 9*r at h3
      omega
  · omega

theorem two_seven_remaining_zero_port_width
    (q : Nat → Nat) (L v x y n : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hsource : TwoSevenSevenGrowingSources v q 0 x y n) : 5 ≤ L := by
  by_cases hfour : L = 4
  · have hreflect := ha.2.2.2.1 0 (by omega)
    have heq : q 0 = q 3 := by simpa only [hfour] using hreflect
    rcases hsource with ⟨_hv,hp,_hlow⟩ | ⟨_hv,hp,_hlow,_hz⟩ |
      ⟨_hv,_hx,_hy,_hn,hp,_hlow⟩
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
      change q 0 = 11 at h0
      change q 3 = 7+9*y at h3
      omega
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
      change q 0 = 11 at h0
      change q 3 = 9+9*y at h3
      omega
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
      have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
      change q 0 = 11 at h0
      change q 3 = 9 at h3
      omega
  · omega

def ElevenFiveRemainingSecondHistory
    (t L v x y : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ 6 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    ∃ k, ElevenFiveNongrowingPorts (columnSum e K) K x k ∧
      ElevenFiveRemainingNongrowingSources v x y (columnSum e K) k ∧
      ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = K ∧ 5 ≤ H ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum f H) H = 1 ∧
        ∃ p z r n, FiveTwelveGrowingPorts (columnSum f H) H p z r n ∧
          RemainingSecondPortSources v x y (columnSum e K) (columnSum f H) k p z r n

theorem actual_eleven_five_remaining_second_history
    (t L v x y n : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hports : TwoSevenSevenGrowingPorts (columnSum d L) L 0 x y n)
    (hsource : TwoSevenSevenGrowingSources v (columnSum d L) 0 x y n) :
    ElevenFiveRemainingSecondHistory t L v x y d := by
  have hx : x < 2 := hports.2.1
  have hybit : y < 2 := hports.2.2.1
  have hLfive := two_seven_remaining_zero_port_width (columnSum d L) L v x y n
    (canonical_admissible _ _ _ hd) hL hsource
  have hp3 := two_seven_seven_growing_sources_prefix v (columnSum d L) 0 x y n hsource
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp3
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp3
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp3
  change columnSum d L 0 = 11 at h0
  change columnSum d L 1 = 5 at h1
  change columnSum d L 2 = 2+9*x at h2
  have hp4 : wordPrefix (columnSum d L) 4 = [11,5,2+9*x,columnSum d L 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨e,K,he,hKeq,hew,hec,heo,k,heports,heprefix,he3,heemit⟩ :=
    actual_eleven_five_two_nongrowing_predecessor t L x (columnSum d L 3) d hL hx hd hp4
  have hecases := eleven_five_remaining_nongrowing_sources v x y n K k
    (columnSum d L) (columnSum e K) hx hybit hsource heports heprefix he3 heemit
  obtain ⟨f,H,hfraw,hHeq,hfw,hfc,hfo⟩ :=
    actual_five_twelve_ten_plus_growing_predecessor (t-1) K x e (by omega) hx he heprefix
  have htime : (t-1)-1 = t-2 := by omega
  have hf : Canonical (orbit 196 (t-2)) f H := by simpa only [htime] using hfraw
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) heprefix
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) heprefix
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) heprefix
  change columnSum e K 0 = 5 at he0
  change columnSum e K 1 = 12 at he1
  change columnSum e K 2 = 10+5*x at he2
  have he4 : wordPrefix (columnSum e K) 4 = [5,12,10+5*x,columnSum e K 3] := by
    rw [prefix_four,he0,he1,he2]
  have hforward := (image_four (columnSum f H) H K e (by omega) hfc).trans he4
  obtain ⟨p,z,r,m,hfports,hfprefix,hf3,hfemit,_hlow,_hhigh⟩ :=
    five_twelve_forward_growing_ports (columnSum f H) H x (columnSum e K 3)
      (canonical_admissible _ _ _ hf) (by omega) hx hfo hforward
  have hfcases := remaining_second_port_sources v x y H k p z r m
    (columnSum e K) (columnSum f H) hx hybit hecases hfports hfprefix hf3 hfemit
  have hHfive := remaining_second_port_growing_width v x y H k p z r m
    (columnSum e K) (columnSum f H) (canonical_admissible _ _ _ hf) (by omega) hfcases
  exact ⟨e,K,he,hKeq,by omega,hew,hec,heo,k,heports,hecases,
    f,H,hf,hHeq,by omega,hfw,hfc,hfo,p,z,r,m,hfports,hfcases⟩

def HighTerminalNongrowingRemainingSecondPortHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                        RemainingSecondPortSources (columnSum a1 Q 3) c1 c2 (columnSum a3 S) (columnSum a4 T) j d0 d1 d2 d3

theorem refine_high_terminal_nongrowing_remaining_second_port_history
    (t L : Nat) (d : Nat → Nat) (_ht : 10 ≤ t)
    (history : HighTerminalNongrowingRemainingFirstPortHistory t L d) :
    HighTerminalNongrowingRemainingSecondPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0⟩ := history
  have hports0 : TwoSevenSevenGrowingPorts (columnSum a2 R) R 0 c1 c2 c3 := by
    simpa only [hc0] using ha2ports
  have hterminal0 : TwoSevenSevenGrowingSources (columnSum a1 Q 3)
      (columnSum a2 R) 0 c1 c2 c3 := by
    simpa only [hc0] using hterminal
  obtain ⟨a3,S,ha3raw,hS,hSsix,ha3w,ha3c,ha3o,j,ha3ports,ha3cases,
    a4,T,ha4raw,hT,hTfive,ha4w,ha4c,ha4o,d0,d1,d2,d3,ha4ports,ha4cases⟩ :=
    actual_eleven_five_remaining_second_history (t-8) R (columnSum a1 Q 3) c1 c2 c3 a2
      hRfour ha2 hports0 hterminal0
  have ht9 : (t-8)-1 = t-9 := by omega
  have ht10 : (t-8)-2 = t-10 := by omega
  have ha3 : Canonical (orbit 196 (t-9)) a3 S := by simpa only [ht9] using ha3raw
  have ha4 : Canonical (orbit 196 (t-10)) a4 T := by simpa only [ht10] using ha4raw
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

theorem high_terminal_nongrowing_remaining_second_port_preserves_remaining_first_port
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingSecondPortHistory t L d) :
    HighTerminalNongrowingRemainingFirstPortHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0,_newhistory⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal,hc0⟩

theorem actual_eight_four_nine_four_nongrowing_remaining_second_port_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingSecondPortHistory t L d := by
  exact refine_high_terminal_nongrowing_remaining_second_port_history t L d ht
    (actual_eight_four_nine_four_nongrowing_remaining_first_port_history t L d ht hL hd hp)

def SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingSecondPortHistory (t-2) H f)

def HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_seven_family_high_terminal_nongrowing_remaining_second_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingRemainingFirstPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingSecondPortHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_second_port_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_second_port_family_history_preserves_remaining_first_port
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingFirstPortGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingRemainingFirstPortHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_second_port_preserves_remaining_first_port (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_second_port_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_remaining_first_port_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_second_port_family_history_preserves_remaining_first_port u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_second_port_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingSecondPortGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_second_port_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_remaining_first_port_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_second_port_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_second_port_six_eight_eight_history_preserves_remaining_first_port
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingFirstPortGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_second_port_family_history_preserves_remaining_first_port
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_remaining_first_port_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_second_port_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_second_port_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_second_port_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_remaining_first_port_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_second_port_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_second_port_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_second_port_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_second_port_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_remaining_first_port_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_second_port_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_second_port_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_remaining_first_port_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_second_port_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_second_port_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingRemainingFirstPortGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_second_port_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_second_port_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_second_port_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_remaining_first_port_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_second_port_history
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
                HighTerminalNongrowingRemainingSecondPortGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_first_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_second_port_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms one_eight_small_growing_impossible
#print axioms actual_one_eight_small_impossible
#print axioms two_sixteen_four_plus_nongrowing_source
#print axioms five_twelve_ten_plus_nongrowing_source
#print axioms eleven_five_two_plus_nongrowing_source
#print axioms actual_two_sixteen_four_plus_nongrowing_predecessor
#print axioms actual_two_sixteen_four_plus_impossible
#print axioms actual_five_twelve_ten_plus_growing_predecessor
#print axioms eleven_five_two_forward_nongrowing_ports
#print axioms actual_eleven_five_two_nongrowing_predecessor
#print axioms eleven_five_remaining_nongrowing_sources
#print axioms five_twelve_forward_growing_ports
#print axioms remaining_second_port_sources
#print axioms remaining_second_port_growing_width
#print axioms two_seven_remaining_zero_port_width
#print axioms actual_eleven_five_remaining_second_history
#print axioms refine_high_terminal_nongrowing_remaining_second_port_history
#print axioms high_terminal_nongrowing_remaining_second_port_preserves_remaining_first_port
#print axioms actual_eight_four_nine_four_nongrowing_remaining_second_port_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_second_port_history
#print axioms high_terminal_nongrowing_remaining_second_port_family_history_preserves_remaining_first_port
#print axioms high_terminal_nongrowing_remaining_second_port_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_second_port_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history
#print axioms high_terminal_nongrowing_remaining_second_port_six_eight_eight_history_preserves_remaining_first_port
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_second_port_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_second_port_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_second_port_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_second_port_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_second_port_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_second_port_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_second_port_history
#print axioms refine_next_high_terminal_nongrowing_remaining_second_port_history
#print axioms refine_third_high_terminal_nongrowing_remaining_second_port_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_second_port_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_second_port_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort
