import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
Actual two-column guards for the growing side of the retained six-thirteen arm.
All earlier words come from the supplied actual canonical predecessor.
Existing predecessor, balance and one-large results are reused directly.
No inverse enumeration, numerical trajectory or global closure is asserted.
-/
namespace Actual196SixThirteenNineSevenModeGuards

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_nongrowing_two_relation
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=p)
    (hmode : ∀ q K, Admissible K q → 2≤K →
      wordPrefix (nextColumns q K) 2=p → DecimalDigits.carry q K=0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      NoOverflow p (wordPrefix (columnSum e K) 2) 0 0 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 2≤K := by omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hn := hmode q K ha hK hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  exact ⟨e,K,he,hKL,hcols,nongrowing_prefix q K 2 p ha hK hn hip⟩

private theorem three_sixteen_growing_false
    (s : List Nat) (h : OverflowTail [16] s 12 1 1) : False := by
  obtain ⟨a,z,_rest,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 3 1 16 a z (by decide) hz hy he
  omega

private theorem seven_eighteen_growing_false
    (s : List Nat) (h : OverflowTail [18] s 16 1 1) : False := by
  obtain ⟨a,z,_rest,_hs,_ha,hz,hy,he,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 18 a z (by decide) hz hy he
  omega

private theorem eighteen_mixed_ports_false
    (a z : Nat) (ha : a<19) (hz : z<2)
    (hc : SevenColumn.carry a z=1)
    (he : 18=SevenColumn.lowDigit a 0+SevenColumn.lowDigit a z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hc he
  omega

theorem actual_three_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[3,16]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [16] (by decide) (by decide)
      three_sixteen_growing_false q K ha (by change 2≤K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hcols,hno⟩ :=
    actual_nongrowing_two_relation t L d [3,16] hL hd hp hmode
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 3 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha01 : a0=1 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,_hport1,_hlow1⟩ :=
    nongrowing_inverse_unique 16 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha118 : a1=18 := by simpa using hsecond
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs0
  change columnSum e K 0=a0 at h0
  rw [ha01] at h0
  rw [hs1] at hs0
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs0
  change columnSum e K 1=a1 at h1
  rw [ha118] at h1
  have htime := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e htime (by omega) he h0 (by omega)

theorem actual_seven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,18]) : False := by
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 7 [18] (by decide) (by decide)
      seven_eighteen_growing_false q K ha (by change 2≤K; exact hK) hip
  obtain ⟨_e,_K,_he,_hKL,_hcols,hno⟩ :=
    actual_nongrowing_two_relation t L d [7,18] hL hd hp hmode
  obtain ⟨a0,z0,_s1,_hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  obtain ⟨_hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 7 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,_hs1,ha1,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  exact eighteen_mixed_ports_false a1 z1 ha1 hz1 hy1 he1

theorem actual_fifteen_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[15,16]) : False := by
  have hmode : ∀ q K, Admissible K q → 2≤K →
      wordPrefix (nextColumns q K) 2=[15,16] → DecimalDigits.carry q K=0 := by
    intro q K ha _hK hip
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
    change nextColumns q K 0=15 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hcols,hno⟩ :=
    actual_nongrowing_two_relation t L d [15,16] hL hd hp hmode
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  obtain ⟨hfirst,hport0,hlow0⟩ :=
    nongrowing_inverse_unique 15 a0 0 0 z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
  have ha07 : a0=7 := by simpa using hfirst
  have hz01 : z0=1 := by simpa using hport0
  rw [hlow0,hz01] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hsecond,_hport1,_hlow1⟩ :=
    nongrowing_inverse_unique 16 a1 0 1 z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
  have ha118 : a1=18 := by simpa using hsecond
  rw [hs1,ha07,ha118] at hs0
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs0
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs0
  change columnSum e K 0=7 at h0
  change columnSum e K 1=18 at h1
  have hsource : wordPrefix (columnSum e K) 2=[7,18] := by
    rw [prefix_two,h0,h1]
  exact actual_seven_eighteen_impossible (t-1) K e (by omega) he hsource

theorem actual_seven_thirteen_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,13]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hn : DecimalDigits.carry q K≠0 := by
    intro ho
    have hKL : K=L := by simpa only [nextWidth,ho,if_true] using hw
    have hno := nongrowing_prefix q K 2 [7,13] ha (by omega) ho hip
    obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    obtain ⟨hfirst,hport0,hlow0⟩ :=
      nongrowing_inverse_unique 7 a0 0 0 z0
        (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 he0
    have ha03 : a0=3 := by simpa using hfirst
    have hz01 : z0=1 := by simpa using hport0
    rw [hlow0,hz01] at tail0
    obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
    obtain ⟨hsecond,_hport1,_hlow1⟩ :=
      nongrowing_inverse_unique 13 a1 0 1 z1
        (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 he1
    have ha116 : a1=16 := by simpa using hsecond
    rw [hs1,ha03,ha116] at hs0
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs0
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs0
    change q 0=3 at h0
    change q 1=16 at h1
    have hsource : wordPrefix q 2=[3,16] := by rw [prefix_two,h0,h1]
    exact actual_three_sixteen_impossible (t-1) K e (by omega) he hsource
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have hg : DecimalDigits.carry q K=1 := by omega
  have hKL : K+1=L := by simpa only [nextWidth,hn,if_false] using hw
  exact ⟨e,K,he,hKL,hg,hcols⟩

#print axioms actual_three_sixteen_impossible
#print axioms actual_seven_eighteen_impossible
#print axioms actual_fifteen_sixteen_impossible
#print axioms actual_seven_thirteen_growing_predecessor
end Actual196SixThirteenNineSevenModeGuards
