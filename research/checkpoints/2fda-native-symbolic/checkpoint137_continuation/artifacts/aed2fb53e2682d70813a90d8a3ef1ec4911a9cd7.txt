import P196.Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort

/-!
The surviving terminal arm has three further genuine predecessors.
All constructor and ancestry utilities below are attributed exact local copies
from TerminalPort source121ab26f, retaining its FirstPort/SecondPort provenance.
The accepted one-fifteen obstruction is reused; no earlier obstruction is reproved.
Every actual-history refinement keeps the original rows, pointwise column maps,
mode alternatives, binary parameters, and final terminal reverse port.
This source is independent-review and strict-compilation pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowNineThirteenTransport
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowing
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingFirstPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingSecondPort
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPort

open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNext (NextGrowingSources)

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

private theorem seven_one_growing_impossible
    (b u : Nat) (s : List Nat)
    (h : OverflowTail [1,b,u] s 16 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hbound := growing_output_bounds 7 1 1 a z (by decide) hz hy hv
  omega

private theorem three_ten_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,10] s 0 0) :
    s = [1,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,_hport1,_hlow1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 15 := by simpa using heq1
  cases tail1
  rw [hs0,hs1,heq0',heq1']

/-- The surviving terminal coefficient gives one exact nongrowing source. -/
theorem fourteen_three_three_large_nongrowing_source
    (w : Nat) (hw : w ≤ 1) (s : List Nat)
    (h : NoOverflow [14,3,3,12+w] s 0 0) :
    s = [7,1,11,15+w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 7 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 11 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (12+w) a3 1 1 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 15+w := by
    have hw' : w = 0 ∨ w = 1 := by omega
    rcases hw' with rfl | rfl <;> simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- Both surviving values of w lead to the same next four-column source. -/
theorem seven_one_eleven_large_nongrowing_source
    (w : Nat) (hw : w ≤ 1) (s : List Nat)
    (h : NoOverflow [7,1,11,15+w] s 0 0) :
    s = [3,10,15,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 15 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (15+w) a3 1 0 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 7 := by
    have hw' : w = 0 ∨ w = 1 := by omega
    rcases hw' with rfl | rfl <;> simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,heq0',heq1',heq2',heq3']

/-- The lower-boundary final output forces the terminal source nine. -/
theorem three_ten_fifteen_seven_growing_source
    (s : List Nat) (h : OverflowTail [10,15,7] s 12 1 1) :
    ∃ p, p < 2 ∧ s = [7+9*p,17,9] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hreverse1⟩ := tail1.outer_carry
  have hout1 : 3+7 = lowDigit a1 1 + lowDigit (3+9*1) z1 := hv1
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hout1 hreverse1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hreverse2⟩ := tail2.outer_carry
  have hout2 : 7+8 = lowDigit a2 z1 + lowDigit (7+9*z1) z2 := hv2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 8 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hout2 hreverse2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hout3 : 8-1 = lowDigit a3 z2 + lowDigit (8+9*z2) z3 := hv3
  obtain ⟨hz2one,_hz3zero,heq3,_hlow3⟩ :=
    growing_minus_one_balance 8 z2 a3 z3
      (by decide) hz2 ha3 hz3 hy3 hout3
  have heq2' : a2 = 17 := by simpa only [hz2one] using heq2
  cases tail3
  refine ⟨z1,hz1,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2',heq3]

/-- The four-column actual frame; adapted only in length from the inherited five-column utility. -/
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

/-- A growing source on this output retains the one unresolved binary port. -/
theorem three_ten_fifteen_seven_forward_source
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [3,10,15,7]) :
    ∃ p, p < 2 ∧ wordPrefix q 4 = [12,7+9*p,17,9] := by
  obtain ⟨hzero,htail⟩ := growing_four_frame
    3 10 15 7 (by decide) (by decide) q K ha hK ho hp
  obtain ⟨p,hpbit,hs⟩ := three_ten_fifteen_seven_growing_source _ htail
  change [q 1,q 2,q 3] = [7+9*p,17,9] at hs
  refine ⟨p,hpbit,?_⟩
  rw [prefix_four,hzero]
  exact congrArg (List.cons 12) hs

/-- The terminal-nine reverse ports are the actual carries of the supplied row. -/
theorem three_ten_fifteen_seven_actual_ports
    (q : Nat → Nat) (K p : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hpbit : p < 2)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [3,10,15,7])
    (hs : wordPrefix q 4 = [12,7+9*p,17,9]) :
    DecimalDigits.carry q 3 = 1 ∧ DecimalDigits.carry q 4 = 1 ∧
      DecimalDigits.carry q (K-3) = 0 ∧ DecimalDigits.carry q (K-4) = 0 := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 0 = 12 at h0
  change q 1 = 7+9*p at h1
  change q 2 = 17 at h2
  change q 3 = 9 at h3
  have hlow3 : DecimalDigits.carry q 3 = 1 := by
    have hp' : p = 0 ∨ p = 1 := by omega
    rcases hp' with rfl | rfl <;> simp only [DecimalDigits.carry,h0,h1,h2] <;> decide
  have hlow4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3 + DecimalDigits.carry q 3) / 10 = 1
    rw [h3,hlow3]
  have houtput3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 3 = 7 at houtput3
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  have hidx : K-1-2 = K-3 := by omega
  change extended q K (K-3) = (q 2 + DecimalDigits.carry q (K-1-2)) % 10 at hdelay
  rw [hidx,h2] at hdelay
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [houtput3,h3,hlow3,hdelay] at hemit
  have hb3 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have hhigh3 : DecimalDigits.carry q (K-3) = 0 := by omega
  have hreverse := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  have hidx4 : K-1-3 = K-4 := by omega
  rw [hhigh3,h3,hidx4] at hreverse
  have hb4 := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have hhigh4 : DecimalDigits.carry q (K-4) = 0 := by omega
  exact ⟨hlow3,hlow4,hhigh3,hhigh4⟩


/-- Reflection supplies the fifth position before any growing predecessor is used. -/
theorem fourteen_terminal_width
    (w L : Nat) (q : Nat → Nat)
    (hw : w ≤ 1) (hL : 4 ≤ L) (ha : Admissible L q)
    (hp : wordPrefix q 4 = [14,3,3,12+w]) : 5 ≤ L := by
  have h0 := congrArg (fun s : List Nat => s.headD 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = 14 at h0
  change q 3 = 12+w at h3
  have hne : L ≠ 4 := by
    intro hfour
    have hsym := ha.2.2.2.1 0 (by omega)
    have hsym' : q 0 = q 3 := by simpa only [hfour] using hsym
    rw [h0,h3] at hsym'
    omega
  omega

/-- The first earlier row is the supplied canonical predecessor, with all columns retained. -/
theorem actual_fourteen_terminal_predecessor
    (t L w : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [7,1,11,15+w] := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_four q K L d hL hcols).trans hp
  have hhead := congrArg (fun s : List Nat => s.headD 0) hip
  change nextColumns q K 0 = 14 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [14,3,3,12+w] ha (by omega) ho hip
  have hsource := fourteen_three_three_large_nongrowing_source w hw _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The second earlier row is forced nongrowing without changing its witness. -/
theorem actual_seven_one_eleven_large_predecessor
    (t L w : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,1,11,15+w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [3,10,15,7] := by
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
  have ho := short_forward_nongrowing 7 [1,11,15+w] (by decide) (by decide)
    (seven_one_growing_impossible 11 (15+w)) q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [7,1,11,15+w] ha hK ho hip
  have hsource := seven_one_eleven_large_nongrowing_source w hw _ hno
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hsource⟩

/-- The third earlier row grows; the existing one-fifteen theorem eliminates only the other mode. -/
theorem actual_three_ten_fifteen_seven_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,10,15,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p, p < 2 ∧ wordPrefix (columnSum e K) 4 = [12,7+9*p,17,9] ∧
        DecimalDigits.carry (columnSum e K) 3 = 1 ∧
        DecimalDigits.carry (columnSum e K) 4 = 1 ∧
        DecimalDigits.carry (columnSum e K) (K-3) = 0 ∧
        DecimalDigits.carry (columnSum e K) (K-4) = 0 := by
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
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hip2 := congrArg (List.take 2) hip
      change wordPrefix (nextColumns q K) 2 = [3,10] at hip2
      have hno := nongrowing_prefix q K 2 [3,10] ha (by omega) hzero hip2
      have hs := three_ten_nongrowing_source _ hno
      have hs0 := congrArg (fun s : List Nat => s.headD 0) hs
      have hs1 := congrArg (fun s : List Nat => s.getD 1 0) hs
      change columnSum e K 0 = 1 at hs0
      change columnSum e K 1 = 15 at hs1
      exact False.elim (actual_one_fifteen_impossible
        (t-1) K e (by omega) (by omega) he hs0 hs1)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  obtain ⟨p,hpbit,hsource⟩ := three_ten_fifteen_seven_forward_source q K ha hK ho hip
  obtain ⟨hl3,hl4,hr3,hr4⟩ :=
    three_ten_fifteen_seven_actual_ports q K p ha hK hpbit ho hip hsource
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,p,hpbit,hsource,hl3,hl4,hr3,hr4⟩

/-- Three more actual rows, including every map and the terminal-nine carries. -/
def TerminalThreeStepHistory (w t L : Nat) (d : Nat → Nat) : Prop :=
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
          DecimalDigits.carry (columnSum g J) (J-4) = 0

theorem actual_terminal_three_step_history
    (t L w : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L) (hw : w ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,3,3,12+w]) :
    TerminalThreeStepHistory w t L d := by
  have hLfive := fourteen_terminal_width w L (columnSum d L)
    hw hL (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,he,hKeq,hewidth,hecols,heo,hE⟩ :=
    actual_fourteen_terminal_predecessor t L w d (by omega) hL hw hd hp
  obtain ⟨f,H,hf,hHeq,hfwidth,hfcols,hfo,hF⟩ :=
    actual_seven_one_eleven_large_predecessor (t-1) K w e
      (by omega) (by omega) hw he hE
  have htime2 : t-1-1 = t-2 := by omega
  rw [htime2] at hf
  obtain ⟨g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4⟩ :=
    actual_three_ten_fifteen_seven_predecessor (t-2) H f
      (by omega) (by omega) hf hF
  have htime3 : t-2-1 = t-3 := by omega
  rw [htime3] at hg
  exact ⟨e,K,he,hKeq,hewidth,hecols,heo,hE,
    f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
    g,J,hg,hJeq,hgwidth,hgcols,hgo,p,hpbit,hG,hl3,hl4,hr3,hr4⟩

/-- The supplied terminal reverse port is retained beside the new actual ancestry. -/
def ContinuedTerminalBranchGrowingHistory
    (v w c t L : Nat) (d : Nat → Nat) : Prop :=
  c = 1 ∧ v = 0 ∧
    ∃ r, wordPrefix (columnSum d L) 4 = [14,3,3,12+w] ∧
      BranchGrowingFourth 0 w 1 0 (12+w) 1 r ∧ TerminalThreeStepHistory w t L d

theorem actual_both_ports_continued_terminal_history
    (v w c t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hs : BothPortsBranchGrowingSources v w c (wordPrefix (columnSum d L) 4)) :
    ContinuedTerminalBranchGrowingHistory v w c t L d := by
  obtain ⟨hc,hv,r,hp,hterminal⟩ :=
    actual_both_ports_terminal_sources v w c t L d hw ht hL hd hs
  have hnew := actual_terminal_three_step_history t L w d ht hL hw hd hp
  exact ⟨hc,hv,r,hp,hterminal,hnew⟩


/-- The nongrowing and growing alternatives are unchanged except for the selected actual source arm. -/
def ContinuedTerminalNongrowingBranchHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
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
      a = 1 ∧ b = 1 ∧ ContinuedTerminalBranchGrowingHistory v w c (t-1) K e))

theorem refine_nongrowing_branch_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 5 ≤ L)
    (history : BothPortsNongrowingBranchHistory a b c v w t L d) :
    ContinuedTerminalNongrowingBranchHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · exact Or.inl hN
  · obtain ⟨ho,hK,ha,hb,hsource⟩ := hG
    have hnew := actual_both_ports_continued_terminal_history v w c (t-1) K e
      hw (by omega) (by omega) he hsource
    exact Or.inr ⟨ho,hK,ha,hb,hnew⟩

theorem actual_five_three_plus_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 5 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 =
      [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
        10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2]) :
    ContinuedTerminalNongrowingBranchHistory a b c v w t L d := by
  have hLfive := five_three_plus_width a b c v w L (columnSum d L)
    ha hb hc hv hw hL (canonical_admissible _ _ _ hd) hp
  apply refine_nongrowing_branch_terminal_history a b c v w t L d hw ht hLfive
  exact actual_five_three_plus_second_port_history a b c v w t L d
    ha hb hc hv hw ht hL hd hp

def ContinuedTerminalRefinedNextPredecessorHistory (a b c v w t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
      wordPrefix (columnSum e K) 4 =
        [5,3+5*a,10*(1-a)+(3+v+9*b)/2,
          10*((3+v+9*b)%2)+(3+a+2*v+w+9*c)/2] ∧
      ContinuedTerminalNongrowingBranchHistory a b c v w (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
      a = 0 ∧ b = 1 ∧ NextGrowingSources v w c (wordPrefix (columnSum e K) 4)))

theorem refine_next_terminal_history
    (a b c v w t L : Nat) (d : Nat → Nat)
    (ha : a < 2) (hb : b < 2) (hc : c < 2)
    (hv : v ≤ 1) (hw : w ≤ 1) (ht : 6 ≤ t) (hL : 4 ≤ L)
    (history : BothPortsRefinedNextPredecessorHistory a b c v w t L d) :
    ContinuedTerminalRefinedNextPredecessorHistory a b c v w t L d := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ := history
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hN | hG
  · obtain ⟨ho,hK,hsource,hprevious⟩ := hN
    have hKfive := five_three_plus_width a b c v w K (columnSum e K)
      ha hb hc hv hw (by omega) (canonical_admissible _ _ _ he) hsource
    have hnext := refine_nongrowing_branch_terminal_history a b c v w (t-1) K e
      hw (by omega) hKfive hprevious
    exact Or.inl ⟨ho,hK,hsource,hnext⟩
  · exact Or.inr hG

def ContinuedTerminalZeroPortThirdGrowingNongrowingHistory (t L : Nat) (d : Nat → Nat) (r z : Nat) : Prop :=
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
                      ContinuedTerminalRefinedNextPredecessorHistory a b c v w (t-7) R l) ∨
         (DecimalDigits.carry (columnSum g J) J = 0 ∧ J = H ∧
          wordPrefix (columnSum g J) 5 = [1,5,7,5+r,10+(5+5*r+3*z)/2] ∧
          r = 0 ∧ z = 0))

theorem refine_third_growing_terminal_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 13 ≤ t) (hL : 6 ≤ L)
    (history : BothPortsZeroPortThirdGrowingNongrowingHistory t L d r z) :
    ContinuedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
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
    have hnext := refine_next_terminal_history a b c v w (t-7) R l
      ha hb hc (by omega) (by omega) (by omega) hR hprevious
    exact Or.inl ⟨hgo,hJeq,v,w,k,hv,hw,hk,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,hHprefix,hbound,
      i,P,hi,hPeq,hiwidth,hicols,hio,hI,
      j,Q,hj,hQeq,hjwidth,hjcols,hjo,hT,
      l,R,hl,hReq,hlwidth,hlcols,hlo,a,b,c,ha,hb,hc,hU,hnext⟩
  · exact Or.inr hN

theorem actual_zero_ports_third_growing_terminal_history
    (t L : Nat) (d : Nat → Nat) (r z : Nat)
    (ht : 13 ≤ t) (hL : 6 ≤ L) (hr : r ≤ 1) (hz : z ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,3,0,8+9*r,5+9*z]) :
    ContinuedTerminalZeroPortThirdGrowingNongrowingHistory t L d r z := by
  apply refine_third_growing_terminal_history t L d r z ht hL
  exact actual_zero_ports_third_growing_second_port_history t L d r z
    ht hL hr hz hd hp


theorem actual_nine_thirteen_bzero_third_growing_terminal_history
    (t L : Nat) (d : Nat → Nat)
    (ht : 17 ≤ t) (hL : 7 ≤ L)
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
                ContinuedTerminalZeroPortThirdGrowingNongrowingHistory (t-4) N h r z))) := by
  obtain ⟨e,K,he,hwidth,hcols,hchoice⟩ :=
    actual_nine_thirteen_bzero_third_growing_second_port_history t L d
      (by omega) hL hd hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  rcases hchoice with hG | hN
  · exact Or.inl hG
  · obtain ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,htail⟩ := hN
    have hrefined := refine_third_growing_terminal_history (t-4) N h r z
      (by omega) (by omega) htail
    exact Or.inr ⟨heo,hKeq,hE,f,H,hf,hHeq,hfwidth,hfcols,hfo,hF,
      g,J,hg,hJeq,hgwidth,hgcols,hgo,hGprefix,
      h,N,hh,hNeq,hhwidth,hhcols,hho,r,z,hr,hz,hV,hrefined⟩
#print axioms fourteen_three_three_large_nongrowing_source
#print axioms seven_one_eleven_large_nongrowing_source
#print axioms three_ten_fifteen_seven_growing_source
#print axioms three_ten_fifteen_seven_forward_source
#print axioms three_ten_fifteen_seven_actual_ports
#print axioms fourteen_terminal_width
#print axioms actual_fourteen_terminal_predecessor
#print axioms actual_seven_one_eleven_large_predecessor
#print axioms actual_three_ten_fifteen_seven_predecessor
#print axioms actual_terminal_three_step_history
#print axioms actual_both_ports_continued_terminal_history
#print axioms refine_nongrowing_branch_terminal_history
#print axioms actual_five_three_plus_terminal_history
#print axioms refine_next_terminal_history
#print axioms refine_third_growing_terminal_history
#print axioms actual_zero_ports_third_growing_terminal_history
#print axioms actual_nine_thirteen_bzero_third_growing_terminal_history

end Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortContinuation
