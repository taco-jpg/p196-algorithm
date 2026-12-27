import P196.Actual196BSecondNongrowingRootOneLowSuffixFiveNine
import P196.Actual196BSecondNongrowingRootOneLowSeventhFifteenExclusion

/-!
Five-column suffix obstructions for the nonzero branch.
The actual prefix [12,6,15,9,6] is reduced to the shared
[5,9,8,4,11] obstruction or to a local incompatible prefix.
The fifth column is retained throughout every genuine predecessor step.
-/
namespace Actual196BSecondNongrowingRootOneLowSuffixTwelve

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowSuffixFiveNine
open Actual196BSecondNongrowingRootOneLowSeventhFifteenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Attributed unchanged constructor utilities from LowSixthTen and
the five-column projection utility from LowFourStepMode. -/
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

private theorem nine_zero_one_sources (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
    (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  by_cases hsmall : a < 10
  · left
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_five
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 5 = wordPrefix (columnSum d L) 5 := by
  rw [prefix_five,prefix_five,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega),hcols 4 (by omega)]

private theorem nongrowing_five
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have h := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at h
  rw [hp] at h
  exact h

private theorem asymmetric_five_width
    (q : Nat → Nat) (L a b c d e : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hne : a ≠ e)
    (hp : wordPrefix q 5 = [a,b,c,d,e]) : 6 ≤ L := by
  by_cases heq : L = 5
  · have hsym := ha.2.2.2.1 0 ha.1
    rw [heq] at hsym
    change q 0 = q 4 at hsym
    have h0 := congrArg (fun w : List Nat => w.headD 0) hp
    have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
    change q 0 = a at h0
    change q 4 = e at h4
    omega
  · omega

private theorem actual_five_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_five (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem five_forward_nongrowing
    (v a b c d start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s start x 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

private theorem eighteen_zero_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem nine_one_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a z) :
    a = 14 ∧ z = 0 ∧ SevenColumn.carry a 1 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem one_ten_growing_ports (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 10 z = 1)
    (hv : 10 = lowDigit a 1 + lowDigit 10 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = 18 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hz' with rfl | rfl <;> rcases hr' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_⟩ <;> omega

private theorem nine_zero_tail_source (v a z r : Nat)
    (hv10 : 10 ≤ v) (hv18 : v ≤ 18)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 0)
    (hv : v = lowDigit a 1 + lowDigit 9 z)
    (hreverse : SevenColumn.carry a r = z) :
    a = v-10 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem six_three_growing_impossible
    (u v w : Nat) (s : List Nat) (h : OverflowTail [3,u,v,w] s 15 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 6 1 3 a z (by decide) hz hy hv
  omega

private theorem three_one_growing_impossible
    (u v w : Nat) (s : List Nat) (h : OverflowTail [1,u,v,w] s 12 1 1) : False := by
  obtain ⟨a,z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 3 1 1 a z (by decide) hz hy hv
  omega

private theorem ten_eighteen_growing_impossible
    (u v w : Nat) (s : List Nat) (h : OverflowTail [18,u,v,w] s 9 0 1) : False := by
  obtain ⟨_a,_z,_r,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

private theorem six_three_forward_nongrowing
    (u v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [6,3,u,v,w]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 6 3 u v w 15 1 (by decide) (by decide)
    (six_three_growing_impossible u v w) q K ha hK hp

private theorem three_one_forward_nongrowing
    (u v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [3,1,u,v,w]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 3 1 u v w 12 1 (by decide) (by decide)
    (three_one_growing_impossible u v w) q K ha hK hp

private theorem ten_eighteen_forward_nongrowing
    (u v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [10,18,u,v,w]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 10 18 u v w 9 0 (by decide) (by decide)
    (ten_eighteen_growing_impossible u v w) q K ha hK hp

/-- The five-column zero-balance ending is locally impossible in both modes. -/
theorem one_ten_sixteen_seven_seventeen_impossible
    (s : List Nat) (h : LongCompatible [1,10,16,7,17] s) : False := by
  cases h with
  | noOverflow hpositive hno =>
      cases hno with
      | cons _ha _hz hy hv _tail =>
          simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
          omega
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [10,16,7,17] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hport1,hlow1⟩ := one_ten_growing_ports a1 z1 r1
        ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1,hport1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 9 7 1 a2 z2 r2
        (by decide) (by decide) (by decide) ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
      obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
      obtain ⟨heq3,hlow3⟩ := growing_zero_balance 7 z2 a3 z3 r3
        hz2 ha3 hz3 hr3 hy3 hv3 hrev3
      rw [hlow3,heq3] at tail3
      obtain ⟨a4,z4,_s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
      have hb := growing_output_bounds 0 z3 17 a4 z4 hz3 hz4 hy4 hv4
      omega

/-- A five-column growing source fixes every coefficient. -/
theorem one_ten_sixteen_six_thirteen_growing_sources
    (s : List Nat) (h : OverflowTail [10,16,6,13] s 10 1 1) :
    s = [18,16,9,3] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hport1,hlow1⟩ := one_ten_growing_ports a1 z1 r1
    ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 9 7 1 a2 z2 r2
    (by decide) (by decide) (by decide) ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hp2,hport3,heq3,hlow3⟩ := growing_minus_one_balance 7 z2 a3 z3
    (by decide) hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hport3] at tail3
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  obtain ⟨heq4,_hport4,_hlow4⟩ := nine_zero_tail_source 13 a4 z4 r4
    (by decide) (by decide) ha4 hz4 hr4 hy4 hv4 hrev4
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,hp2,heq3,heq4]

/-- Exact nongrowing source with all five coefficients retained. -/
theorem six_three_seven_nine_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,3,7,9,13] s 0 0) :
    s = [3,1,13,14,6] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 7 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 13 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nine_one_one_ports a3 z3 ha3 hz3 hy3 hv3
  have heq3' : a3 = 14 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 13 a4 1 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 6 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- Exact nongrowing source with all five coefficients retained. -/
theorem six_three_seven_fourteen_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,3,7,14,12] s 0 0) :
    s = [3,1,13,16,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 6 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 1 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 7 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 13 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 14 a3 1 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 16 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 12 a4 1 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 15 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- Exact nongrowing source with all five coefficients retained. -/
theorem three_one_thirteen_fourteen_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,1,13,14,6] s 0 0) :
    s = [1,10,16,6,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 16 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 14 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 6 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 6 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 13 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- Exact nongrowing source with all five coefficients retained. -/
theorem three_one_thirteen_sixteen_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,1,13,16,15] s 0 0) :
    s = [1,10,16,7,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 10 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 16 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 16 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 7 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 15 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 17 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- Exact nongrowing source with all five coefficients retained. -/
theorem ten_eighteen_sixteen_nine_three_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,18,16,9,3] s 0 0) :
    s = [5,9,8,4,11] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 5 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := eighteen_zero_ports a1 z1 ha1 hz1 hy1 hv1
  have heq1' : a1 = 9 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 16 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 8 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nine_zero_ports a3 z3 ha3 hz3 hy3 hv3
  have heq3' : a3 = 4 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 3 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 11 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

/-- Keep both boundary-nine alternatives until actual ancestry excludes them. -/
theorem twelve_six_fifteen_nine_six_nongrowing_sources
    (s : List Nat) (h : NoOverflow [12,6,15,9,6] s 0 0) :
    s = [6,3,7,9,13] ∨ s = [6,3,7,14,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 12 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 6 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 6 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 3 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 7 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases nine_zero_one_sources a3 z3 ha3 hz3 hy3 hv3 with
    ⟨heq3,hport3,hlow3⟩ | ⟨heq3,hport3,hlow3⟩
  · rw [hlow3,hport3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 6 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 13 := by simpa using heq4
    cases tail4
    left
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3,heq4']
  · rw [hlow3,hport3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 6 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 12 := by simpa using heq4
    cases tail4
    right
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3,heq4']

/-- The complete growing forward source, including its fifth coefficient. -/
theorem one_ten_sixteen_six_thirteen_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [1,10,16,6,13]) :
    wordPrefix q 5 = [10,18,16,9,3] := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 1 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 1 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 10 := by
    change 10 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [10,16,6,13] at hrest
  rw [hrest,hzero] at htail
  have hsource := one_ten_sixteen_six_thirteen_growing_sources _ htail
  change q 0 :: segment q 1 4 = [10,18,16,9,3]
  rw [hzero,hsource]

/-- Exclude the actual prefix at the stated ancestry depth. -/
theorem actual_ten_eighteen_sixteen_nine_three_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,18,16,9,3]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 10 18 16 9 3
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := ten_eighteen_forward_nongrowing 16 9 3 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [10,18,16,9,3] ha hK ho hip
  have hsource := ten_eighteen_sixteen_nine_three_nongrowing_source _ hno
  exact actual_five_nine_eight_four_eleven_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- The SAME genuine growing predecessor enters the shared lower obstruction. -/
theorem actual_one_ten_sixteen_six_thirteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,10,16,6,13]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 1 10 16 6 13
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d (by omega) (by omega) hd hhead
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_five (columnSum e K) K L d hL hcols).trans hp
  have hsource := one_ten_sixteen_six_thirteen_forward_shape (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega) ho hip
  exact actual_ten_eighteen_sixteen_nine_three_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- Exclude the actual prefix at the stated ancestry depth. -/
theorem actual_three_one_thirteen_fourteen_six_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,1,13,14,6]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 3 1 13 14 6
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := three_one_forward_nongrowing 13 14 6 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [3,1,13,14,6] ha hK ho hip
  have hsource := three_one_thirteen_fourteen_six_nongrowing_source _ hno
  exact actual_one_ten_sixteen_six_thirteen_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- Exclude the actual prefix at the stated ancestry depth. -/
theorem actual_three_one_thirteen_sixteen_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,1,13,16,15]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 3 1 13 16 15
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := three_one_forward_nongrowing 13 16 15 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [3,1,13,16,15] ha hK ho hip
  have hsource := three_one_thirteen_sixteen_fifteen_nongrowing_source _ hno
  exact actual_five_impossible [1,10,16,7,17]
    one_ten_sixteen_seven_seventeen_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- Exclude the actual prefix at the stated ancestry depth. -/
theorem actual_six_three_seven_nine_thirteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 7 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [6,3,7,9,13]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 6 3 7 9 13
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := six_three_forward_nongrowing 7 9 13 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [6,3,7,9,13] ha hK ho hip
  have hsource := six_three_seven_nine_thirteen_nongrowing_source _ hno
  exact actual_three_one_thirteen_fourteen_six_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- Exclude the actual prefix at the stated ancestry depth. -/
theorem actual_six_three_seven_fourteen_twelve_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [6,3,7,14,12]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 6 3 7 14 12
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := six_three_forward_nongrowing 7 14 12 q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [6,3,7,14,12] ha hK ho hip
  have hsource := six_three_seven_fourteen_twelve_nongrowing_source _ hno
  exact actual_three_one_thirteen_sixteen_fifteen_impossible
    (t-1) K e (by omega) (by omega) he hsource

/-- Both actual ancestry alternatives terminate in a proved local obstruction. -/
theorem actual_twelve_six_fifteen_nine_six_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 8 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [12,6,15,9,6]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 12 6 15 9 6
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_five q K L d hL hcols).trans hp
  have hhead := congrArg (fun w : List Nat => w.headD 0) hip
  change nextColumns q K 0 = 12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [12,6,15,9,6] ha hK ho hip
  rcases twelve_six_fifteen_nine_six_nongrowing_sources _ hno with hleft | hright
  · exact actual_six_three_seven_nine_thirteen_impossible
      (t-1) K e (by omega) (by omega) he hleft
  · exact actual_six_three_seven_fourteen_twelve_impossible
      (t-1) K e (by omega) (by omega) he hright

#print axioms one_ten_sixteen_seven_seventeen_impossible
#print axioms one_ten_sixteen_six_thirteen_growing_sources
#print axioms six_three_seven_nine_thirteen_nongrowing_source
#print axioms six_three_seven_fourteen_twelve_nongrowing_source
#print axioms three_one_thirteen_fourteen_six_nongrowing_source
#print axioms three_one_thirteen_sixteen_fifteen_nongrowing_source
#print axioms ten_eighteen_sixteen_nine_three_nongrowing_source
#print axioms twelve_six_fifteen_nine_six_nongrowing_sources
#print axioms one_ten_sixteen_six_thirteen_forward_shape
#print axioms actual_ten_eighteen_sixteen_nine_three_impossible
#print axioms actual_one_ten_sixteen_six_thirteen_impossible
#print axioms actual_three_one_thirteen_fourteen_six_impossible
#print axioms actual_three_one_thirteen_sixteen_fifteen_impossible
#print axioms actual_six_three_seven_nine_thirteen_impossible
#print axioms actual_six_three_seven_fourteen_twelve_impossible
#print axioms actual_twelve_six_fifteen_nine_six_impossible

end Actual196BSecondNongrowingRootOneLowSuffixTwelve
