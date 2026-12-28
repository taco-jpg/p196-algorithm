import P196.Actual196AZeroElevenSevenHistory

/-!
Refine the SAME retained [5,13,15,14] row from the source-nine a=0 arm.
Its nongrowing alternative would give the SAME rows [2,16,17,6] and
[1,8,8,13]; the last row contradicts its genuine growing carry equations.
The retained growing source is [14,8+9*p,7+9*z,7+9*r], with all four actual
reverse-carry bits, the lower fourth carry, and every forward column retained.
The canonical-width adapter removes added age assumptions. The other a arm
and all imported original 31/L7 histories remain unchanged.
Seven private structural utilities are exact attributed copies from R22.
This source remains pending independent review and strict Lean execution.
-/
namespace Actual196AZeroElevenSevenGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortAlternatingHistory (growing_actual_interior_balance)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingSecondPort (FiveTwelveGrowingPorts)
open Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources (TwoNineActualGrowingHistory TwoNineGrowingSourceCases)
open Actual196AZeroElevenSevenHistory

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

/-- Both interior balances use the following constructor's SAME reverse port. -/
theorem one_eight_eight_thirteen_growing_impossible
    (s : List Nat) (tail0 : OverflowTail [8,8,13] s 10 1 1) : False := by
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
  have hbound := growing_output_bounds 1 z2 13 a3 z3 hz2 hz3 hy3 hv3
  omega

/-- Width identifies positive actual age on this supplied canonical row. -/
theorem actual_one_eight_eight_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,8,8,13]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 8 8 13
    (by decide) (by decide) q K ha (by omega) ho hip
  exact one_eight_eight_thirteen_growing_impossible _ htail

theorem two_sixteen_seventeen_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,16,17,6] s 0 0) :
    s = [1,8,8,13] := by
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
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 6 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 13 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- The front jump forces zero carry before the SAME canonical source is used. -/
theorem actual_two_sixteen_seventeen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,16,17,6]) : False := by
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
  have hzero := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hone := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 2 at hzero
  change nextColumns q K 1 = 16 at hone
  have ho := ZeroGapBSecondActual.front_jump_no_overflow q K ha (by omega) (by omega)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,16,17,6] ha hK ho hip
  have hsource := two_sixteen_seventeen_six_nongrowing_source _ hno
  exact actual_one_eight_eight_thirteen_impossible (t-1) K e (by omega) he hsource

theorem five_thirteen_fifteen_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,13,15,14] s 0 0) :
    s = [2,16,17,6] := by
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
  have hc1 : SevenColumn.carry a1 0 = 1 := by simpa using hlow1
  rw [hc1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  have hz2' : z2 = 0 := by simpa using hport2
  have hc2 : SevenColumn.carry a2 1 = 1 := by simpa using hlow2
  rw [hc2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 14 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 6 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- Exclude only the nongrowing mode of the SAME genuine predecessor. -/
theorem actual_five_thirteen_fifteen_fourteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,15,14]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 7 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hz : DecimalDigits.carry q K = 0
    · have hKL : K = L := by simpa [nextWidth,hz] using hwidth
      have hno := nongrowing_prefix q K 4 [5,13,15,14] ha (by omega) hz hip
      have hsource := five_thirteen_fifteen_fourteen_nongrowing_source _ hno
      exact False.elim (actual_two_sixteen_seventeen_six_impossible
        (t-1) K e (by omega) he hsource)
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩

theorem five_thirteen_fifteen_fourteen_growing_source
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,13,15,14]) :
    ∃ p z r n, FiveTwelveGrowingPorts q K p z r n ∧
      DecimalDigits.carry q 4 = r ∧
      wordPrefix q 4 = [14,8+9*p,7+9*z,7+9*r] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 13 15 14
    (by decide) (by decide) q K hadm hK ho hp
  change q 0 = 14 at h0
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  let r := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
    dsimp [z]
    omega
  have hrbit : r < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
    dsimp [r]
    omega
  have hnbit : n < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 1 = 13 at he1
  change nextColumns q K 2 = 15 at he2
  change nextColumns q K 3 = 14 at he3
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
  have hupper2 : DecimalDigits.carry q (K-2+1) = p := by
    rw [hi2]
  obtain ⟨h2,hc3⟩ := growing_actual_interior_balance q K 2 8 7 p hadm
    (by decide) (by omega) ho (by decide) (by decide) hpbit
    h1 hc2 hupper2 he2
  change q 2 = 7+9*z at h2
  change DecimalDigits.carry q 3 = z at hc3
  have hi3 : K-3+1 = K-2 := by omega
  have hupper3 : DecimalDigits.carry q (K-3+1) = z := by
    rw [hi3]
  obtain ⟨h3,hc4⟩ := growing_actual_interior_balance q K 3 7 7 z hadm
    (by decide) (by omega) ho (by decide) (by decide) hzbit
    h2 hc3 hupper3 he3
  change q 3 = 7+9*r at h3
  change DecimalDigits.carry q 4 = r at hc4
  have hi23 : K-1-2 = K-3 := by omega
  have hi34 : K-1-3 = K-4 := by omega
  have hreverse2 := (folded_carry_transition q K 2 (by omega) hadm.2.2.2.1).2
  rw [hi23] at hreverse2
  have hport2 : SevenColumn.carry (q 2) r = z := hreverse2.symm
  have hreverse3 := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [hi34] at hreverse3
  have hterminal : SevenColumn.carry (q 3) n = r := hreverse3.symm
  have hports : FiveTwelveGrowingPorts q K p z r n :=
    ⟨hpbit,hzbit,hrbit,hnbit,rfl,rfl,rfl,rfl,hc1,hc2,hc3,hport2,hterminal⟩
  have hsource : wordPrefix q 4 = [14,8+9*p,7+9*z,7+9*r] := by
    rw [prefix_four,h0,h1,h2,h3]
  exact ⟨p,z,r,n,hports,hc4,hsource⟩

theorem five_thirteen_fifteen_growing_source_center
    (K p z r n : Nat) (e : Nat → Nat)
    (hports : FiveTwelveGrowingPorts (columnSum e K) K p z r n)
    (hsource : wordPrefix (columnSum e K) 4 = [14,8+9*p,7+9*z,7+9*r])
    (hK : K = 7) : r = 1 ∧ n = z := by
  obtain ⟨_hp,_hz,hr,_hn,_hpeq,_hzeq,_hreq,hneq,_hc1,_hc2,hc3,_hport2,_hterminal⟩ := hports
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change columnSum e K 3 = 7+9*r at h3
  have hcenter : columnSum e K 3 = 2*e 3 := by
    simpa only [hK] using (FoldedDecimal.odd_center_input e 3)
  have hidxn : K-4 = 3 := by omega
  rw [hidxn,hc3] at hneq
  exact ⟨by omega,hneq⟩

def FiveThirteenFifteenFourteenGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [5,13,15,14] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ p z r n, FiveTwelveGrowingPorts (columnSum e K) K p z r n ∧
        DecimalDigits.carry (columnSum e K) 4 = r ∧
        wordPrefix (columnSum e K) 4 = [14,8+9*p,7+9*z,7+9*r] ∧
        (K = 7 → r = 1 ∧ n = z)

theorem actual_five_thirteen_fifteen_fourteen_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,13,15,14]) :
    FiveThirteenFifteenFourteenGrowingHistory t L d := by
  obtain ⟨e,K,he,hKL,hK,hwidth,hcols,ho⟩ :=
    actual_five_thirteen_fifteen_fourteen_growing_predecessor t L d hL hd hp
  have hip := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨p,z,r,n,hports,hc4,hsource⟩ :=
    five_thirteen_fifteen_fourteen_growing_source (columnSum e K) K
      (canonical_admissible _ _ _ he) (by omega) ho hip
  refine ⟨hp,hL,e,K,he,hKL,hK,hwidth,hcols,ho,p,z,r,n,hports,hc4,hsource,?_⟩
  intro hK7
  exact five_thirteen_fifteen_growing_source_center K p z r n e hports hsource hK7

def ElevenSevenTwelveNineGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [11,7,12,9] ∧ 8 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,13,15,14] ∧
      FiveThirteenFifteenFourteenGrowingHistory (t-1) K e

theorem refine_eleven_seven_twelve_nine_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenSevenTwelveNineNongrowingHistory t L d) :
    ElevenSevenTwelveNineGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource⟩ := history
  have hnew := actual_five_thirteen_fifteen_fourteen_growing_history
    (t-1) K e (by omega) he hsource
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,hnew⟩

theorem eleven_seven_twelve_nine_growing_preserves_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenSevenTwelveNineGrowingHistory t L d) :
    ElevenSevenTwelveNineNongrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource,_hnew⟩ := history
  exact ⟨hp,hL,e,K,he,hKL,hwidth,hcols,ho,hsource⟩

theorem actual_eleven_seven_twelve_nine_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [11,7,12,9]) :
    ElevenSevenTwelveNineGrowingHistory t L d := by
  have hprior := actual_eleven_seven_twelve_nine_nongrowing_history t L d hL hd hp
  exact refine_eleven_seven_twelve_nine_growing_history t L d hprior

def TwoNineZeroGrowingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [2,9,10,2] ∧ 9 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 8 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ z r n, FiveTwelveGrowingPorts (columnSum e K) K 0 z r n ∧
        wordPrefix (columnSum e K) 2 = [11,7] ∧
        TwoNineGrowingSourceCases 0 0 z r n (columnSum e K) ∧
        ElevenSevenTwelveNineGrowingHistory (t-1) K e

theorem refine_two_nine_zero_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroNongrowingHistory t L d) :
    TwoNineZeroGrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hmore⟩ := history
  have hnew := refine_eleven_seven_twelve_nine_growing_history (t-1) K e hmore
  exact ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,hports,hprefix2,hcases,hnew⟩

theorem two_nine_zero_growing_preserves_nongrowing_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroGrowingHistory t L d) :
    TwoNineZeroNongrowingHistory t L d := by
  obtain ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,
    hports,hprefix2,hcases,hmore⟩ := history
  have hprior := eleven_seven_twelve_nine_growing_preserves_nongrowing_history
    (t-1) K e hmore
  exact ⟨hp,hL,e,K,he,hKL,hK8,hwidth,hcols,ho,z,r,n,hports,hprefix2,hcases,hprior⟩

theorem refine_two_nine_zero_same_growing_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L 0 d) :
    TwoNineZeroGrowingHistory t L d := by
  exact refine_two_nine_zero_growing_history t L d
    (refine_two_nine_zero_nongrowing_history t L d history)

theorem two_nine_zero_growing_preserves_original_history
    (t L : Nat) (d : Nat → Nat)
    (history : TwoNineZeroGrowingHistory t L d) :
    TwoNineActualGrowingHistory t L 0 d := by
  exact two_nine_zero_nongrowing_preserves_growing_history t L d
    (two_nine_zero_growing_preserves_nongrowing_history t L d history)

theorem actual_two_nine_zero_growing_history
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,9,10,2]) :
    TwoNineZeroGrowingHistory t L d := by
  exact refine_two_nine_zero_growing_history t L d
    (actual_two_nine_zero_nongrowing_history t L d hL hd hp)

/-- The a=1 arm is retained unchanged; a=0 refines the supplied SAME history. -/
def TwoNineBothRetainedHistory
    (t L a : Nat) (d : Nat → Nat) : Prop :=
  TwoNineActualGrowingHistory t L a d ∧
    (a = 0 → TwoNineZeroGrowingHistory t L d)

theorem refine_two_nine_history_preserving_other_arm
    (t L a : Nat) (d : Nat → Nat)
    (history : TwoNineActualGrowingHistory t L a d) :
    TwoNineBothRetainedHistory t L a d := by
  refine ⟨history,?_⟩
  intro ha
  subst a
  exact refine_two_nine_zero_same_growing_history t L d history

theorem two_nine_both_retained_preserves_history
    (t L a : Nat) (d : Nat → Nat)
    (history : TwoNineBothRetainedHistory t L a d) :
    TwoNineActualGrowingHistory t L a d := history.1

/-- The source-fourteen alternative is retained in full, without a new guard. -/
def FiveNineAZeroRefinedCases
    (t L d a b : Nat) (g : Nat → Nat) : Prop :=
  (1 ≤ d+b ∧ wordPrefix (columnSum g L) 4 = [2,9,10+2*a,2*b+5*a] ∧
    Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingContinuation.FiveNineSourceNinePorts (columnSum g L) L d a b ∧
    TwoNineBothRetainedHistory t L a g) ∨
  (a = 1 ∧ b = 1 ∧ wordPrefix (columnSum g L) 4 = [2,14,11,17] ∧
    Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingContinuation.FiveNineSourceFourteenPorts (columnSum g L) L d)

theorem refine_five_nine_cases_preserving_both_arms
    (t L d a b : Nat) (g : Nat → Nat)
    (history : Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.FiveNineRetainedGrowingCases t L d a b g) :
    FiveNineAZeroRefinedCases t L d a b g := by
  rcases history with hsourceNine | hsourceFourteen
  · obtain ⟨hpos,hprefix,hports,hmore⟩ := hsourceNine
    exact Or.inl ⟨hpos,hprefix,hports,
      refine_two_nine_history_preserving_other_arm t L a g hmore⟩
  · exact Or.inr hsourceFourteen

theorem five_nine_azero_refinement_preserves_both_arms
    (t L d a b : Nat) (g : Nat → Nat)
    (history : FiveNineAZeroRefinedCases t L d a b g) :
    Actual196BSecondNongrowingRootOneLowNineThirteenBZeroThirdGrowingNongrowingTerminalPortGrowingFirstHighTerminalNongrowingRemainingGrowingZeroSmallAncestryNongrowingGrowingSources.FiveNineRetainedGrowingCases t L d a b g := by
  rcases history with hsourceNine | hsourceFourteen
  · obtain ⟨hpos,hprefix,hports,hmore⟩ := hsourceNine
    exact Or.inl ⟨hpos,hprefix,hports,hmore.1⟩
  · exact Or.inr hsourceFourteen

#print axioms one_eight_eight_thirteen_growing_impossible
#print axioms actual_one_eight_eight_thirteen_impossible
#print axioms two_sixteen_seventeen_six_nongrowing_source
#print axioms actual_two_sixteen_seventeen_six_impossible
#print axioms five_thirteen_fifteen_fourteen_nongrowing_source
#print axioms actual_five_thirteen_fifteen_fourteen_growing_predecessor
#print axioms five_thirteen_fifteen_fourteen_growing_source
#print axioms five_thirteen_fifteen_growing_source_center
#print axioms actual_five_thirteen_fifteen_fourteen_growing_history
#print axioms refine_eleven_seven_twelve_nine_growing_history
#print axioms eleven_seven_twelve_nine_growing_preserves_nongrowing_history
#print axioms actual_eleven_seven_twelve_nine_growing_history
#print axioms refine_two_nine_zero_growing_history
#print axioms two_nine_zero_growing_preserves_nongrowing_history
#print axioms refine_two_nine_zero_same_growing_history
#print axioms two_nine_zero_growing_preserves_original_history
#print axioms actual_two_nine_zero_growing_history
#print axioms refine_two_nine_history_preserving_other_arm
#print axioms two_nine_both_retained_preserves_history
#print axioms refine_five_nine_cases_preserving_both_arms
#print axioms five_nine_azero_refinement_preserves_both_arms

end Actual196AZeroElevenSevenGrowingHistory
