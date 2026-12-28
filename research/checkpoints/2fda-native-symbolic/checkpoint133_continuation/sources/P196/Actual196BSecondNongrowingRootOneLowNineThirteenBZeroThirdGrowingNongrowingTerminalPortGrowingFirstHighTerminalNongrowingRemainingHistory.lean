import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingFirstBit

/-!
Continue the surviving b=1 arm on the same actual [4,14,15,...] row.
The existing public four-fourteen mode restriction is reused. Two further
genuine predecessors retain their widths, all columns, and terminal reverse
ports. The emitted-nine ambiguity is kept until the same growing history
excludes its large alternative.
Eight private structural utilities are exact attributed copies.
This source remains pending independent review and strict Lean execution.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingHistory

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

/-- The same next reverse port fixes the shifted base at two. -/
theorem one_three_thirteen_growing_impossible
    (s : List Nat) (h : OverflowTail [3,13] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 1 2 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hreverse
  rw [hlow,heq] at tail
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hbound := growing_output_bounds 2 z 13 b w hz hw hy2 hv2
  omega

theorem actual_one_three_thirteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,3,13]) : False := by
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
  have hzero := short_forward_nongrowing 1 [3,13] (by decide) (by decide)
    one_three_thirteen_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

theorem two_seven_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,7,7] s 0 0) : s = [1,3,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 3 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 7 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- This selects the genuine predecessor once and excludes only its zero mode. -/
theorem actual_two_seven_seven_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,7,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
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
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,hzero] using hwidth
      have hno := nongrowing_prefix q K 3 [2,7,7] ha hK hzero hip
      have hsource := two_seven_seven_nongrowing_source _ hno
      exact False.elim (actual_one_three_thirteen_impossible
        (t-1) K e (by omega) (by omega) he hsource)
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

theorem four_fourteen_fifteen_nongrowing_prefix
    (s : List Nat) (h : NoOverflow [4,14,15] s 0 0) : s = [2,7,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Every reverse bit is an actual carry of this same source row. -/
def FourFourteenFifteenNongrowingPorts (q : Nat → Nat) (K p : Nat) : Prop :=
  p < 2 ∧ p = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧
    DecimalDigits.carry q (K-1) = 0 ∧ DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = 1 ∧ SevenColumn.carry (q 3) p = 1

theorem four_fourteen_fifteen_forward_nongrowing_ports
    (q : Nat → Nat) (K u : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [4,14,15,u]) :
    ∃ p, FourFourteenFifteenNongrowingPorts q K p ∧
      wordPrefix q 3 = [2,7,7] ∧ q 3 < 19 ∧
      u = lowDigit (q 3) 0 + lowDigit (q 3) p := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (nextColumns q K) 3 = [4,14,15] at hp3
  have hno := nongrowing_prefix q K 3 [4,14,15] ha (by omega) ho hp3
  have hprefix := four_fourteen_fifteen_nongrowing_prefix _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 2 at h0
  change q 1 = 7 at h1
  change q 2 = 7 at h2
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 4 at he0
  change nextColumns q K 1 = 14 at he1
  change nextColumns q K 2 = 15 at he2
  change nextColumns q K 3 = u at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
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
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by
    have hbit : DecimalDigits.carry q (K-1) = 0 ∨
        DecimalDigits.carry q (K-1) = 1 := by omega
    rcases hbit with hz | hone
    · exact hz
    · rw [hone] at em0
      omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi1,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 0 := by
    have hbit : DecimalDigits.carry q (K-2) = 0 ∨
        DecimalDigits.carry q (K-2) = 1 := by omega
    rcases hbit with hz | hone
    · exact hz
    · rw [hone] at em1
      omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi2,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1 := by
    have hbit : DecimalDigits.carry q (K-3) = 0 ∨
        DecimalDigits.carry q (K-3) = 1 := by omega
    rcases hbit with hz | hone
    · rw [hz] at em2
      omega
    · exact hone
  let p := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have ht := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi3,hr3] at ht
  have hy : SevenColumn.carry (q 3) p = 1 := ht.symm
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hu : u = lowDigit (q 3) 0 + lowDigit (q 3) p := by
    change u = (q 3+0)%10 + (q 3+DecimalDigits.carry q (K-4))%10
    simpa only [hi3,he3,hc3] using em3
  have hq3 : q 3 < 19 := by
    have hbound := ha.2.2.1 3 (by omega)
    omega
  exact ⟨p,⟨hpbit,rfl,hc1,hc2,hc3,hr1,hr2,hr3,hy⟩,hprefix,hq3,hu⟩

/-- Reuse the existing four-fourteen mode theorem on the genuine predecessor. -/
theorem actual_four_fourteen_fifteen_nongrowing_predecessor
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,15,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ p, FourFourteenFifteenNongrowingPorts (columnSum e K) K p ∧
        wordPrefix (columnSum e K) 3 = [2,7,7] ∧ columnSum e K 3 < 19 ∧
        u = lowDigit (columnSum e K 3) 0 + lowDigit (columnSum e K 3) p := by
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
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 4 at h0
  change nextColumns q K 1 = 14 at h1
  have ho := forward_four_fourteen_nongrowing q K ha (by omega) h0 h1
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨p,hports,hprefix,hq3,hemitted⟩ :=
    four_fourteen_fifteen_forward_nongrowing_ports q K u ha hK ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,p,hports,hprefix,hq3,hemitted⟩

/-- The four bits are identified with four actual reverse carries. -/
def TwoSevenSevenGrowingPorts (q : Nat → Nat) (K s x y n : Nat) : Prop :=
  s < 2 ∧ x < 2 ∧ y < 2 ∧ n < 2 ∧
    s = DecimalDigits.carry q (K-1) ∧ x = DecimalDigits.carry q (K-2) ∧
    y = DecimalDigits.carry q (K-3) ∧ n = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 1 ∧ DecimalDigits.carry q 2 = s ∧
    DecimalDigits.carry q 3 = x ∧
    SevenColumn.carry (q 2) y = x ∧ SevenColumn.carry (q 3) n = y

/-- The upper output bound is derived from the same third and fourth constructors. -/
theorem two_seven_seven_forward_growing_ports
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,7,7,v]) :
    ∃ s x y n, TwoSevenSevenGrowingPorts q K s x y n ∧
      wordPrefix q 3 = [11,5+9*s,2+9*x] ∧ q 3 < 19 ∧
      v = lowDigit (q 3) x + lowDigit (2+9*x) y ∧ v ≤ 12 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hi1 : K-1+1 = K := by omega
  rw [Nat.sub_self,hi1,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have he0 := congrArg (fun a : List Nat => a.getD 0 0) hp
  have he1 := congrArg (fun a : List Nat => a.getD 1 0) hp
  have he2 := congrArg (fun a : List Nat => a.getD 2 0) hp
  have he3 := congrArg (fun a : List Nat => a.getD 3 0) hp
  change nextColumns q K 0 = 2 at he0
  change nextColumns q K 1 = 7 at he1
  change nextColumns q K 2 = 7 at he2
  change nextColumns q K 3 = v at he3
  have em0 := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using em0
  have houter : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := he0.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hb := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z0,hz0,hy0⟩ := htail.outer_carry
  obtain ⟨_hbound,heq⟩ := overflowFirst_eq hq0 hz0 hy0 houter
  have h0 : q 0 = 11 := by
    change 11 = q 0 at heq
    exact heq.symm
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let s := DecimalDigits.carry q (K-1)
  let x := DecimalDigits.carry q (K-2)
  let y := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hs : s < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [s]
    omega
  have hx : x < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [x]
    omega
  have hybit : y < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [y]
    omega
  have hn : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have hupper1 : DecimalDigits.carry q (K-1+1) = 1 := by
    rw [hi1]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 2 5 1 ha
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 hupper1 he1
  change q 1 = 5+9*s at h1
  change DecimalDigits.carry q 2 = s at hc2
  have hi2 : K-2+1 = K-1 := by omega
  have hupper2 : DecimalDigits.carry q (K-2+1) = s := by
    rw [hi2]
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 5 2 s ha
    (by decide) (by omega) ho (by decide) (by decide) hs h1 hc2 hupper2 he2
  change q 2 = 2+9*x at h2
  change DecimalDigits.carry q 3 = x at hc3
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hi3,h2] at hreverse2
  have hy : SevenColumn.carry (2+9*x) y = x := hreverse2.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [hi3,h2] at hdelay
  have em3 := folded_emission_overflow q K 3 (by omega) ho
  rw [he3,hc3,hdelay] at em3
  change v = lowDigit (q 3) x + lowDigit (2+9*x) y at em3
  have hreverse3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi4] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = y := hreverse3.symm
  have hq3 : q 3 < 19 := by
    have hb := ha.2.2.1 3 (by omega)
    omega
  have hbound := (growing_output_bounds 2 x v (q 3) y hx hybit hy em3).2
  refine ⟨s,x,y,n,⟨hs,hx,hybit,hn,rfl,rfl,rfl,rfl,hc1,hc2,hc3,?_,hterminal⟩,
    ?_,hq3,em3,hbound⟩
  · rw [h2]
    exact hy
  · rw [prefix_three,h0,h1,h2]

/-- Both source-nine and source-eighteen cases keep their actual terminal port. -/
def TwoSevenSevenGrowingSources
    (v : Nat) (q : Nat → Nat) (s x y n : Nat) : Prop :=
  (v = 9 ∧ wordPrefix q 4 = [11,5+9*s,2+9*x,7+9*y] ∧
    DecimalDigits.carry q 4 = y) ∨
  (v = 11 ∧ wordPrefix q 4 = [11,5+9*s,2+9*x,9+9*y] ∧
    DecimalDigits.carry q 4 = y ∧ (y = 0 → x = 0 ∧ n = 0)) ∨
  (v = 12 ∧ x = 0 ∧ y = 1 ∧ n = 1 ∧
    wordPrefix q 4 = [11,5+9*s,2,9] ∧ DecimalDigits.carry q 4 = 0)

theorem two_seven_seven_growing_terminal_sources
    (q : Nat → Nat) (K v s x y n : Nat)
    (hports : TwoSevenSevenGrowingPorts q K s x y n)
    (hprefix : wordPrefix q 3 = [11,5+9*s,2+9*x])
    (ha : q 3 < 19)
    (hv : v = lowDigit (q 3) x + lowDigit (2+9*x) y)
    (hcase : v = 9 ∨ v = 11 ∨ v = 12) :
    TwoSevenSevenGrowingSources v q s x y n := by
  obtain ⟨_hs,hx,hybit,hn,_hsactual,_hxactual,_hyactual,_hnactual,
    _hc1,_hc2,hc3,hy,hreverse⟩ := hports
  have h0 := congrArg (fun a : List Nat => a.getD 0 0) hprefix
  have h1 := congrArg (fun a : List Nat => a.getD 1 0) hprefix
  have h2 := congrArg (fun a : List Nat => a.getD 2 0) hprefix
  change q 0 = 11 at h0
  change q 1 = 5+9*s at h1
  change q 2 = 2+9*x at h2
  rw [h2] at hy
  have hc4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) x := by
    change (q 3+DecimalDigits.carry q 3)/10 = (q 3+x)/10
    rw [hc3]
  rcases hcase with hv9 | hv11 | hv12
  · have hem : 9 = lowDigit (q 3) x + lowDigit (2+9*x) y := by
      simpa only [hv9] using hv
    obtain ⟨h3,hlow⟩ := growing_source_balance 2 7 x (q 3) y n
      (by decide) (by decide) hx ha hybit hn hy hem hreverse
    exact Or.inl ⟨hv9,by rw [prefix_four,h0,h1,h2,h3],hc4.trans hlow⟩
  · have hem : 11 = lowDigit (q 3) x + lowDigit (2+9*x) y := by
      simpa only [hv11] using hv
    obtain ⟨h3,hlow,hterminal⟩ := growing_plus_nine_balance 2 x (q 3) y n
      hx ha hybit hn hy hem hreverse
    exact Or.inr (Or.inl ⟨hv11,by rw [prefix_four,h0,h1,h2,h3],
      hc4.trans hlow,hterminal⟩)
  · have hem : 12 = lowDigit (q 3) x + lowDigit (2+9*x) y := by
      simpa only [hv12] using hv
    have hprev := Nat.mod_add_div (2+9*x+y) 10
    have hsource := Nat.mod_add_div (q 3+x) 10
    have hrev := Nat.mod_add_div (q 3+n) 10
    have hrem : (q 3+x)%10 < 10 := Nat.mod_lt _ (by decide)
    simp only [SevenColumn.carry] at hy hreverse
    simp only [SevenColumn.lowDigit] at hem
    rw [hy] at hprev
    rw [hreverse] at hrev
    have hxzero : x = 0 := by omega
    have hyone : y = 1 := by omega
    have h3 : q 3 = 9 := by omega
    have hnone : n = 1 := by omega
    have hlow : SevenColumn.carry (q 3) x = 0 := by
      simp only [SevenColumn.carry]
      omega
    exact Or.inr (Or.inr ⟨hv12,hxzero,hyone,hnone,
      by rw [prefix_four,h0,h1,h2,h3,hxzero],hc4.trans hlow⟩)

/-- Couple both new rows to the old r,z choices without dropping the old history. -/
def FourFourteenFifteenNongrowingSources
    (r z : Nat) (a q : Nat → Nat) (p : Nat) : Prop :=
  (r = 0 ∧
    ((wordPrefix a 4 = [4,14,15,4] ∧ wordPrefix q 4 = [2,7,7,12] ∧
        p = 0 ∧ DecimalDigits.carry q 4 = 1) ∨
      (wordPrefix a 4 = [4,14,15,9] ∧ wordPrefix q 4 = [2,7,7,9] ∧
        p = 1 ∧ DecimalDigits.carry q 4 = 0))) ∨
  (r = 1 ∧ z = 0 ∧ wordPrefix a 4 = [4,14,15,3] ∧
    wordPrefix q 4 = [2,7,7,11] ∧ p = 1 ∧ DecimalDigits.carry q 4 = 1)

theorem four_fourteen_fifteen_remaining_sources
    (r z oldp K p : Nat) (a q : Nat → Nat)
    (hz : z < 2)
    (hsource : NineNineElevenNongrowingSources r z a 1 oldp)
    (hports : FourFourteenFifteenNongrowingPorts q K p)
    (hprefix : wordPrefix q 3 = [2,7,7]) (ha : q 3 < 19)
    (hem : a 3 = lowDigit (q 3) 0 + lowDigit (q 3) p)
    (hbound : q 3 ≤ 12) :
    FourFourteenFifteenNongrowingSources r z a q p := by
  obtain ⟨hp,_hpactual,_hc1,_hc2,hc3,_hr1,_hr2,_hr3,hy⟩ := hports
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  change q 0 = 2 at h0
  change q 1 = 7 at h1
  change q 2 = 7 at h2
  have hc4 : DecimalDigits.carry q 4 = SevenColumn.carry (q 3) 0 := by
    change (q 3+DecimalDigits.carry q 3)/10 = (q 3+0)/10
    rw [hc3]
  rcases hsource with hs | hs
  · obtain ⟨hr,_holdp,hcase⟩ := hs
    rcases hcase with hbad | hgood
    · obtain ⟨hfalse,_hrest⟩ := hbad
      omega
    · obtain ⟨_hbone,hchoice⟩ := hgood
      rcases hchoice with ⟨hA,_holdcarry⟩ | ⟨hA,_holdcarry⟩
      · have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hA
        change a 3 = 4 at hlast
        have hv : 4 = lowDigit (q 3) 0 + lowDigit (q 3) p := by
          simpa only [hlast] using hem
        obtain ⟨heq,hpzero,hlow⟩ := nongrowing_inverse_unique 4 (q 3) 0 1 p
          (by decide) (by decide) (by decide) ha (by decide) hp hy hv
        have h3 : q 3 = 12 := by simpa using heq
        have hp0 : p = 0 := by simpa using hpzero
        exact Or.inl ⟨hr,Or.inl ⟨hA,by rw [prefix_four,h0,h1,h2,h3],
          hp0,hc4.trans hlow⟩⟩
      · have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hA
        change a 3 = 9 at hlast
        have hv : 9 = lowDigit (q 3) 0 + lowDigit (q 3) p := by
          simpa only [hlast] using hem
        rcases nine_zero_one_sources (q 3) p ha hp hy hv with hnine | hlarge
        · obtain ⟨h3,hp1,hlow⟩ := hnine
          exact Or.inl ⟨hr,Or.inr ⟨hA,by rw [prefix_four,h0,h1,h2,h3],
            hp1,hc4.trans hlow⟩⟩
        · omega
  · obtain ⟨hr,hA,_holdcarry⟩ := hs
    have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hA
    change a 3 = 3+5*z at hlast
    have hzcase : z = 0 ∨ z = 1 := by omega
    rcases hzcase with hz0 | hz1
    · have hv : 3 = lowDigit (q 3) 0 + lowDigit (q 3) p := by
        simpa only [hlast,hz0] using hem
      obtain ⟨heq,hpone,hlow⟩ := nongrowing_inverse_unique 3 (q 3) 0 1 p
        (by decide) (by decide) (by decide) ha (by decide) hp hy hv
      have h3 : q 3 = 11 := by simpa using heq
      have hp1 : p = 1 := by simpa using hpone
      exact Or.inr ⟨hr,hz0,by simpa only [hz0] using hA,
        by rw [prefix_four,h0,h1,h2,h3],hp1,hc4.trans hlow⟩
    · have hv : 8 = lowDigit (q 3) 0 + lowDigit (q 3) p := by
        simpa only [hlast,hz1] using hem
      obtain ⟨heq,_hpzero,_hlow⟩ := nongrowing_inverse_unique 8 (q 3) 0 1 p
        (by decide) (by decide) (by decide) ha (by decide) hp hy hv
      have h3 : q 3 = 14 := by simpa using heq
      omega

theorem four_fourteen_fifteen_sources_fourth_cases
    (r z p : Nat) (a q : Nat → Nat)
    (hs : FourFourteenFifteenNongrowingSources r z a q p) :
    q 3 = 9 ∨ q 3 = 11 ∨ q 3 = 12 := by
  rcases hs with ⟨_hr,hbranch⟩ | ⟨_hr,_hz,_hA,hB,_hp,_hc⟩
  · rcases hbranch with ⟨_hA,hB,_hp,_hc⟩ | ⟨_hA,hB,_hp,_hc⟩
    · have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hB
      change q 3 = 12 at hlast
      exact Or.inr (Or.inr hlast)
    · have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hB
      change q 3 = 9 at hlast
      exact Or.inl hlast
  · have hlast := congrArg (fun xs : List Nat => xs.getD 3 0) hB
    change q 3 = 11 at hlast
    exact Or.inr (Or.inl hlast)

/-- Extend the supplied b=1 row by its same nongrowing and then growing predecessors. -/
theorem actual_nine_nine_eleven_bone_remaining_history
    (t L r z oldp : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hsource : NineNineElevenNongrowingSources r z (columnSum d L) 1 oldp) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ∃ p, FourFourteenFifteenNongrowingPorts (columnSum e K) K p ∧
        ∃ f H, Canonical (orbit 196 (t-2)) f H ∧ H+1 = K ∧ 4 ≤ H ∧
          nextWidth (columnSum f H) H = K ∧
          (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
          DecimalDigits.carry (columnSum f H) H = 1 ∧
          ∃ s x y n, TwoSevenSevenGrowingPorts (columnSum f H) H s x y n ∧
            FourFourteenFifteenNongrowingSources r z (columnSum d L) (columnSum e K) p ∧
            TwoSevenSevenGrowingSources (columnSum e K 3) (columnSum f H) s x y n := by
  have hp3 : wordPrefix (columnSum d L) 3 = [4,14,15] := by
    rcases hsource with hs | hs
    · obtain ⟨_hr,_holdp,hcase⟩ := hs
      rcases hcase with hbad | hgood
      · obtain ⟨hfalse,_hrest⟩ := hbad
        omega
      · obtain ⟨_hbone,hchoice⟩ := hgood
        rcases hchoice with ⟨hA,_hc⟩ | ⟨hA,_hc⟩
        all_goals exact congrArg (List.take 3) hA
    · obtain ⟨_hr,hA,_hc⟩ := hs
      exact congrArg (List.take 3) hA
  let u := columnSum d L 3
  have hA4 : wordPrefix (columnSum d L) 4 = [4,14,15,u] := by
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp3
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp3
    have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp3
    change columnSum d L 0 = 4 at h0
    change columnSum d L 1 = 14 at h1
    change columnSum d L 2 = 15 at h2
    rw [prefix_four,h0,h1,h2]
  obtain ⟨e,K,he,hKeq,hew,hec,heo,p,hports,hB3,hq3,hem⟩ :=
    actual_four_fourteen_fifteen_nongrowing_predecessor t L u d
      (by omega) hL hd hA4
  obtain ⟨f,H,hf,hHeq,hfw,hfc,hfo⟩ :=
    actual_two_seven_seven_growing_predecessor (t-1) K e
      (by omega) (by omega) he hB3
  have htime : t-1-1 = t-2 := by omega
  rw [htime] at hf
  have hHfour : 4 ≤ H := by omega
  have hB4 : wordPrefix (columnSum e K) 4 = [2,7,7,columnSum e K 3] := by
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hB3
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hB3
    have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hB3
    change columnSum e K 0 = 2 at h0
    change columnSum e K 1 = 7 at h1
    change columnSum e K 2 = 7 at h2
    rw [prefix_four,h0,h1,h2]
  have hip := (image_four (columnSum f H) H K e (by omega) hfc).trans hB4
  obtain ⟨s,x,y,n,hfports,hC3,hqC3,hCem,hbound⟩ :=
    two_seven_seven_forward_growing_ports (columnSum f H) H (columnSum e K 3)
      (canonical_admissible _ _ _ hf) hHfour hfo hip
  have hcases := four_fourteen_fifteen_remaining_sources r z oldp K p
    (columnSum d L) (columnSum e K) hz hsource hports hB3 hq3 hem hbound
  have hlastcases := four_fourteen_fifteen_sources_fourth_cases r z p
    (columnSum d L) (columnSum e K) hcases
  have hCsources := two_seven_seven_growing_terminal_sources
    (columnSum f H) H (columnSum e K 3) s x y n hfports hC3 hqC3 hCem hlastcases
  exact ⟨e,K,he,hKeq,hew,hec,heo,p,hports,
    f,H,hf,hHeq,hHfour,hfw,hfc,hfo,s,x,y,n,hfports,hcases,hCsources⟩

def HighTerminalNongrowingRemainingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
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
                                (columnSum a2 R) c0 c1 c2 c3

/-- Both appended rows are predecessors of the same retained a,P witness. -/
theorem refine_high_terminal_nongrowing_remaining_history
    (t L : Nat) (d : Nat → Nat) (ht : 10 ≤ t)
    (history : HighTerminalNongrowingFirstBitHistory t L d) :
    HighTerminalNongrowingRemainingHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone⟩ := history
  have hsourceone : NineNineElevenNongrowingSources r z (columnSum a P) 1 p := by
    simpa only [hbone] using hanewsource
  obtain ⟨a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal⟩ :=
    actual_nine_nine_eleven_bone_remaining_history (t-6) P r z p a
      (by omega) hPfive hvports.1 ha hsourceone
  have ht7 : t-6-1 = t-7 := by omega
  have ht8 : t-6-2 = t-8 := by omega
  rw [ht7] at ha1
  rw [ht8] at ha2
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,
    a1,Q,ha1,hQ,ha1w,ha1c,ha1o,k,ha1ports,
    a2,R,ha2,hR,hRfour,ha2w,ha2c,ha2o,c0,c1,c2,c3,ha2ports,hcases,hterminal⟩

theorem high_terminal_nongrowing_remaining_preserves_first_bit
    (t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingHistory t L d) :
    HighTerminalNongrowingFirstBitHistory t L d := by
  obtain ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone,_hnew⟩ := history
  exact ⟨hp,e,K,he,hK,hew,hec,heo,hep,
    f,H,hf,hH,hfw,hfc,hfo,hfp,
    g,J,hg,hJ,hgw,hgc,hgo,hgp,
    h,M,hh,hM,hMsix,hhw,hhc,hho,r,s,hports,hsource,
    v,N,hv,hN,hNfive,hvw,hvc,hvo,z,w,hvports,hvsource,
    a,P,ha,hP,hPfive,haw,hac,hao,b,p,hanewports,hanewsource,hbone⟩

theorem actual_eight_four_nine_four_nongrowing_remaining_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 10 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [8,4,9,4]) :
    HighTerminalNongrowingRemainingHistory t L d := by
  apply refine_high_terminal_nongrowing_remaining_history t L d ht
  exact actual_eight_four_nine_four_nongrowing_first_bit_history t L d ht hL hd hp

def SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory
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
          (b = 1 → HighTerminalNongrowingRemainingHistory (t-2) H f)

def HighTerminalNongrowingRemainingGrowingFirstSixEightEightHistory (u t L : Nat) (d : Nat → Nat) : Prop :=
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
          SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory u a b c (t-2) H f

def HighTerminalNongrowingRemainingGrowingFirstTerminalEightStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
              HighTerminalNongrowingRemainingGrowingFirstSixEightEightHistory u (t-4) N h

def HighTerminalNongrowingRemainingGrowingFirstTerminalBranchHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ HighTerminalNongrowingRemainingGrowingFirstTerminalEightStepHistory w t L d

def HighTerminalNongrowingRemainingGrowingFirstTerminalNongrowingHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ HighTerminalNongrowingRemainingGrowingFirstTerminalBranchHistory v w c (t-1) K e))

def HighTerminalNongrowingRemainingGrowingFirstTerminalNextHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      HighTerminalNongrowingRemainingGrowingFirstTerminalNongrowingHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

def HighTerminalNongrowingRemainingGrowingFirstTerminalOriginalBranchHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      HighTerminalNongrowingRemainingGrowingFirstTerminalNextHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

/-- Retain the same f,H and all earlier fields, refining only its existing b=1 history. -/
theorem refine_seven_family_high_terminal_nongrowing_remaining_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (_hL : 4 ≤ L) (_hu : u = 9 ∨ u = 14)
    (_ha : a < 2) (_hb : b < 2) (_hc : c < 2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2])
    (history : SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩ := history
  have hnext : b = 1 → HighTerminalNongrowingRemainingHistory (t-2) H f := by
    intro hbone
    exact refine_high_terminal_nongrowing_remaining_history (t-2) H f (by omega) (hprevious hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩

theorem high_terminal_nongrowing_remaining_family_history_preserves_first_bit
    (u a b c t L : Nat) (d : Nat → Nat)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory u a b c t L d) :
    SevenFamilyHighTerminalNongrowingFirstBitGrowingTwoStepHistory u a b c t L d := by
  obtain ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hnext⟩ := history
  have hprevious : b = 1 → HighTerminalNongrowingFirstBitHistory (t-2) H f := by
    intro hbone
    exact high_terminal_nongrowing_remaining_preserves_first_bit (t-2) H f (hnext hbone)
  exact ⟨hrestr,e,K,he,hwidth,hcols,ho,hK,x,y,z,r,hports,hzero,hsecond,hshape,
    hbit,hmiddle,hhigh,hterminal,haone,f,H,hf,hH,hfwidth,hfcols,hfo,hchain,hprevious⟩

theorem high_terminal_nongrowing_remaining_family_bone_width
    (u a b c t L : Nat) (d : Nat → Nat)
    (hb : b = 1)
    (history : SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory u a b c t L d) :
    8 ≤ L := by
  exact high_terminal_nongrowing_first_bit_family_bone_width u a b c t L d hb
    (high_terminal_nongrowing_remaining_family_history_preserves_first_bit u a b c t L d history)

theorem actual_seven_family_high_terminal_nongrowing_remaining_history
    (t L u a b c : Nat) (d : Nat → Nat)
    (ht : 12 ≤ t) (hL : 4 ≤ L)
    (hu : u = 9 ∨ u = 14) (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [7,11+4*a,10*a+2+5*b,10*(1-b)+(u-6+9*c-a)/2]) :
    SevenFamilyHighTerminalNongrowingRemainingGrowingTwoStepHistory u a b c t L d := by
  apply refine_seven_family_high_terminal_nongrowing_remaining_history t L u a b c d ht hL hu ha hb hc hd hp
  exact actual_seven_family_high_terminal_nongrowing_first_bit_history t L u a b c d
    (by omega) hL hu ha hb hc hd hp

theorem refine_six_eight_eight_high_terminal_nongrowing_remaining_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingRemainingGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hnext := refine_seven_family_high_terminal_nongrowing_remaining_history (t-2) H u a b c f
    (by omega) (by omega) hu hports.1 hports.2.1 hports.2.2.1 hf hF hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hnext⟩

theorem high_terminal_nongrowing_remaining_six_eight_eight_history_preserves_first_bit
    (u t L : Nat) (d : Nat → Nat)
    (history : HighTerminalNongrowingRemainingGrowingFirstSixEightEightHistory u t L d) :
    HighTerminalNongrowingFirstBitGrowingFirstSixEightEightHistory u t L d := by
  obtain ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprevious⟩ := history
  have hprior := high_terminal_nongrowing_remaining_family_history_preserves_first_bit
    u a b c (t-2) H f hprevious
  exact ⟨hu,e,K,he,hwidth,hcols,ho,hK,a,b,c,r,hports,hE,
    f,H,hf,hH,hfwidth,hfcols,hfo,hF,hprior⟩

theorem actual_six_eight_eight_high_terminal_nongrowing_remaining_history
    (t L u : Nat) (d : Nat → Nat)
    (ht : 14 ≤ t) (hL : 4 ≤ L) (hu : u = 9 ∨ u = 14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,8,8,u]) :
    HighTerminalNongrowingRemainingGrowingFirstSixEightEightHistory u t L d := by
  have hLfive := six_eight_eight_width u L (columnSum d L)
    hu hL (canonical_admissible _ _ _ hd) hp
  apply refine_six_eight_eight_high_terminal_nongrowing_remaining_history t L u d ht hLfive
  exact actual_six_eight_eight_high_terminal_nongrowing_first_bit_history t L u d (by omega) hL hu hd hp

theorem refine_terminal_high_terminal_nongrowing_remaining_history
    (w t L : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstTerminalEightStepHistory w t L d) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalEightStepHistory w t L d := by
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hprevious⟩ := history
  have hNfive := six_eight_eight_width u N (columnSum h N)
    hu (by omega) (canonical_admissible _ _ _ hh) hU
  have hearlier := refine_six_eight_eight_high_terminal_nongrowing_remaining_history (t-4) N u h
    (by omega) hNfive hprevious
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4,hpone,
    h,N,hh,hNeq,hhwidth,hhcols,hho,u,hu,hU,hh3,hhrev3,hhrev4,hcases,hearlier⟩

theorem actual_terminal_high_terminal_nongrowing_remaining_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 18 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalEightStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_terminal_high_terminal_nongrowing_remaining_history w t L d ht hLfive
  exact actual_terminal_high_terminal_nongrowing_first_bit_history t L w d (by omega) hL hw hd hp

theorem refine_terminal_branch_high_terminal_nongrowing_remaining_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstTerminalBranchHistory v w c t L d) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalBranchHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal,hprevious⟩ := history
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  have hnew := refine_terminal_high_terminal_nongrowing_remaining_history w t L d ht hLfive hprevious
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩

theorem actual_both_ports_high_terminal_nongrowing_remaining_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 18 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalBranchHistory v w c t L d := by
  apply refine_terminal_branch_high_terminal_nongrowing_remaining_history v w c t L d hw ht hL hd
  exact actual_both_ports_high_terminal_nongrowing_first_bit_terminal_history v w c t L d
    hw (by omega) hL hd hs

theorem refine_nongrowing_branch_high_terminal_nongrowing_remaining_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 5 ≤ L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstTerminalNongrowingHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hprevious⟩ := hG
    have hnew := refine_terminal_branch_high_terminal_nongrowing_remaining_history v w c (t-1) K e
      hw (by omega) (by omega) he hprevious
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_high_terminal_nongrowing_remaining_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 19 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalNongrowingHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_high_terminal_nongrowing_remaining_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_high_terminal_nongrowing_first_bit_history a b c v w t L d
    ha hb hc hv hw (by omega) hL hd hp

theorem refine_next_high_terminal_nongrowing_remaining_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 20 ≤ t) (hL : 4 ≤ L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstTerminalNextHistory a b c v w t L d) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalNextHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_high_terminal_nongrowing_remaining_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

theorem refine_third_high_terminal_nongrowing_remaining_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L)
    (history : HighTerminalNongrowingFirstBitGrowingFirstTerminalOriginalBranchHistory t L d r z) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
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
    have hnext := refine_next_high_terminal_nongrowing_remaining_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_high_terminal_nongrowing_remaining_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 27 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    HighTerminalNongrowingRemainingGrowingFirstTerminalOriginalBranchHistory t L d r z := by
  apply refine_third_high_terminal_nongrowing_remaining_history t L d r z ht hL
  exact actual_zero_ports_third_high_terminal_nongrowing_first_bit_history t L d r z
    (by omega) hL hr hz hd hp

theorem actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_history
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
                HighTerminalNongrowingRemainingGrowingFirstTerminalOriginalBranchHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_high_terminal_nongrowing_first_bit_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_high_terminal_nongrowing_remaining_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩

#print axioms one_three_thirteen_growing_impossible
#print axioms actual_one_three_thirteen_impossible
#print axioms two_seven_seven_nongrowing_source
#print axioms actual_two_seven_seven_growing_predecessor
#print axioms four_fourteen_fifteen_nongrowing_prefix
#print axioms four_fourteen_fifteen_forward_nongrowing_ports
#print axioms actual_four_fourteen_fifteen_nongrowing_predecessor
#print axioms two_seven_seven_forward_growing_ports
#print axioms two_seven_seven_growing_terminal_sources
#print axioms four_fourteen_fifteen_remaining_sources
#print axioms four_fourteen_fifteen_sources_fourth_cases
#print axioms actual_nine_nine_eleven_bone_remaining_history
#print axioms refine_high_terminal_nongrowing_remaining_history
#print axioms high_terminal_nongrowing_remaining_preserves_first_bit
#print axioms actual_eight_four_nine_four_nongrowing_remaining_history
#print axioms refine_seven_family_high_terminal_nongrowing_remaining_history
#print axioms high_terminal_nongrowing_remaining_family_history_preserves_first_bit
#print axioms high_terminal_nongrowing_remaining_family_bone_width
#print axioms actual_seven_family_high_terminal_nongrowing_remaining_history
#print axioms refine_six_eight_eight_high_terminal_nongrowing_remaining_history
#print axioms high_terminal_nongrowing_remaining_six_eight_eight_history_preserves_first_bit
#print axioms actual_six_eight_eight_high_terminal_nongrowing_remaining_history
#print axioms refine_terminal_high_terminal_nongrowing_remaining_history
#print axioms actual_terminal_high_terminal_nongrowing_remaining_history
#print axioms refine_terminal_branch_high_terminal_nongrowing_remaining_history
#print axioms actual_both_ports_high_terminal_nongrowing_remaining_terminal_history
#print axioms refine_nongrowing_branch_high_terminal_nongrowing_remaining_history
#print axioms actual_five_three_plus_high_terminal_nongrowing_remaining_history
#print axioms refine_next_high_terminal_nongrowing_remaining_history
#print axioms refine_third_high_terminal_nongrowing_remaining_history
#print axioms actual_zero_ports_third_high_terminal_nongrowing_remaining_history
#print axioms actual_nine_thirteen_bzero_third_high_terminal_nongrowing_remaining_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingHistory
