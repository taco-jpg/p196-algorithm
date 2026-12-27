import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

/-!
The actual five-column prefix [5,9,8,4,11] is impossible from time three.
Both nongrowing nine-boundary alternatives are retained and excluded using
genuine earlier canonical rows. The growing branch uses the reverse carry
of the same tail at its zero-balance step. No suffix is prescribed.

This is a symbolic source candidate. Strict compilation remains pending.
No inverse evaluator or finite predecessor census is used.
-/
namespace Actual196BSecondNongrowingRootOneLowSuffixFiveNine

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- The constructor projections are attributed unchanged copies of the
private utilities in the reviewed LowSixthTen source. The physical prefix
utilities below use the same argument at length five. -/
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

/- The outgoing-zero nine boundary has only the small source. -/
private theorem nine_zero_zero_source (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    a = 4 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/- Attributed unchanged nine-boundary helper from LowSixthTen.
The two alternatives must remain separate. -/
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

/-- No positive compatible source emits [1,4,17,0,7]. -/
theorem one_four_seventeen_zero_seven_impossible
    (s : List Nat) (h : LongCompatible [1,4,17,0,7] s) : False := by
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
      change OverflowTail [4,17,0,7] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 3 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
      have hb := growing_output_bounds 3 z1 17 a2 z2 hz1 hz2 hy2 hv2
      omega

/-- The zero-balance step below [1,7,6,15,17] uses the same tail's reverse carry. -/
theorem one_seven_six_fifteen_seventeen_impossible
    (s : List Nat) (h : LongCompatible [1,7,6,15,17] s) : False := by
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
      change OverflowTail [7,6,15,17] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 6 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_zero_balance 6 z1 a2 z2 r2
        hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hb := growing_output_bounds 0 z2 15 a3 z3 hz2 hz3 hy3 hv3
      omega

private theorem two_nine_fourteen_one_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,9,14,1,15] s 0 0) :
    s = [1,4,17,0,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nine_zero_zero_source a1 z1 ha1 hz1 hy1 hv1
  have heq1' : a1 = 4 := by simpa using heq1
  have hport1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 14 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 17 := by simpa using heq2
  have hport2' : z2 = 0 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 1 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 0 := by simpa using heq3
  have hport3' : z3 = 0 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 15 a4 0 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 7 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

private theorem two_fourteen_thirteen_eleven_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,14,13,11,15] s 0 0) :
    s = [1,7,6,15,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have heq1' : a1 = 7 := by simpa using heq1
  have hport1' : z1 = 0 := by simpa using hport1
  rw [hlow1,hport1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 13 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have heq2' : a2 = 6 := by simpa using heq2
  have hport2' : z2 = 1 := by simpa using hport2
  rw [hlow2,hport2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 11 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have heq3' : a3 = 15 := by simpa using heq3
  have hport3' : z3 = 1 := by simpa using hport3
  rw [hlow3,hport3'] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 15 a4 1 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have heq4' : a4 = 17 := by simpa using heq4
  cases tail4
  rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1',heq2',heq3',heq4']

private theorem five_nine_eight_four_eleven_nongrowing_sources
    (s : List Nat) (h : NoOverflow [5,9,8,4,11] s 0 0) :
    s = [2,9,14,1,15] ∨ s = [2,14,13,11,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 2 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 14 := by simpa using heq2
    have hport2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 4 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 1 := by simpa using heq3
    have hport3' : z3 = 1 := by simpa using hport3
    rw [hlow3,hport3'] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 11 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 15 := by simpa using heq4
    cases tail4
    left
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2',heq3',heq4']
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 8 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 13 := by simpa using heq2
    have hport2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,hport3,hlow3⟩ := nongrowing_inverse_unique 4 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 11 := by simpa using heq3
    have hport3' : z3 = 1 := by simpa using hport3
    rw [hlow3,hport3'] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨heq4,_hport4,_hlow4⟩ := nongrowing_inverse_unique 11 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have heq4' : a4 = 15 := by simpa using heq4
    cases tail4
    right
    rw [hs0,hs1,hs2,hs3,hs4,heq0',heq1,heq2',heq3',heq4']

private theorem two_nine_fourteen_one_fifteen_growing_impossible
    (s : List Nat) (h : OverflowTail [9,14,1,15] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 7 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 7 7 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 7 z2 1 a3 z3 hz2 hz3 hy3 hv3
  omega

private theorem two_fourteen_thirteen_eleven_fifteen_growing_impossible
    (s : List Nat) (h : OverflowTail [14,13,11,15] s 11 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 14 a1 z1 (by decide) hz1 hy1 hv1
  omega

private theorem five_nine_eight_four_eleven_growing_impossible
    (s : List Nat) (h : OverflowTail [9,8,4,11] s 14 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 5 4 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 4 4 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_zero_balance 4 z2 a3 z3 r3
    hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,_s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  have hb := growing_output_bounds 0 z3 11 a4 z4 hz3 hz4 hy4 hv4
  omega

/-- Every compatible predecessor retains exactly the necessary nongrowing source prefix. -/
theorem two_nine_fourteen_one_fifteen_compatible_sources
    (s : List Nat) (h : LongCompatible [2,9,14,1,15] s) :
    s = [1,4,17,0,7] := by
  cases h with
  | noOverflow _hpositive hno =>
      exact two_nine_fourteen_one_fifteen_nongrowing_source _ hno
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [9,14,1,15] _ 11 1 1 at tail0
      exact False.elim (two_nine_fourteen_one_fifteen_growing_impossible _ tail0)

/-- Every compatible predecessor retains exactly the necessary nongrowing source prefix. -/
theorem two_fourteen_thirteen_eleven_fifteen_compatible_sources
    (s : List Nat) (h : LongCompatible [2,14,13,11,15] s) :
    s = [1,7,6,15,17] := by
  cases h with
  | noOverflow _hpositive hno =>
      exact two_fourteen_thirteen_eleven_fifteen_nongrowing_source _ hno
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [14,13,11,15] _ 11 1 1 at tail0
      exact False.elim (two_fourteen_thirteen_eleven_fifteen_growing_impossible _ tail0)

/-- Every compatible predecessor retains exactly the necessary nongrowing source prefix. -/
theorem five_nine_eight_four_eleven_compatible_sources
    (s : List Nat) (h : LongCompatible [5,9,8,4,11] s) :
    s = [2,9,14,1,15] ∨ s = [2,14,13,11,15] := by
  cases h with
  | noOverflow _hpositive hno =>
      exact five_nine_eight_four_eleven_nongrowing_sources _ hno
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [9,8,4,11] _ 14 1 1 at tail0
      exact False.elim (five_nine_eight_four_eleven_growing_impossible _ tail0)

/-- Two genuine earlier rows exclude the first retained nine-boundary branch. -/
theorem actual_two_nine_fourteen_one_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,9,14,1,15]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 2 9 14 1 15
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_five (columnSum e K) K L d hL hcols,hp] at h
  have hs := two_nine_fourteen_one_fifteen_compatible_sources _ h
  have hK6 := asymmetric_five_width (columnSum e K) K 1 4 17 0 7
    (canonical_admissible _ _ _ he) hK (by decide) hs
  exact actual_five_impossible [1,4,17,0,7]
    one_four_seventeen_zero_seven_impossible
    (t-1) K e (by omega) hK6 he hs

/-- The second nine-boundary branch is excluded on the same actual predecessor. -/
theorem actual_two_fourteen_thirteen_eleven_fifteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,14,13,11,15]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 2 14 13 11 15
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_five (columnSum e K) K L d hL hcols,hp] at h
  have hs := two_fourteen_thirteen_eleven_fifteen_compatible_sources _ h
  have hK6 := asymmetric_five_width (columnSum e K) K 1 7 6 15 17
    (canonical_admissible _ _ _ he) hK (by decide) hs
  exact actual_five_impossible [1,7,6,15,17]
    one_seven_six_fifteen_seventeen_impossible
    (t-1) K e (by omega) hK6 he hs

/-- From time three, no actual canonical row has prefix [5,9,8,4,11]. -/
theorem actual_five_nine_eight_four_eleven_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,9,8,4,11]) : False := by
  have hL6 := asymmetric_five_width (columnSum d L) L 5 9 8 4 11
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_five (columnSum e K) K L d hL hcols,hp] at h
  rcases five_nine_eight_four_eleven_compatible_sources _ h with hleft | hright
  · exact actual_two_nine_fourteen_one_fifteen_impossible
      (t-1) K e (by omega) hK he hleft
  · exact actual_two_fourteen_thirteen_eleven_fifteen_impossible
      (t-1) K e (by omega) hK he hright

#print axioms one_four_seventeen_zero_seven_impossible
#print axioms one_seven_six_fifteen_seventeen_impossible
#print axioms two_nine_fourteen_one_fifteen_compatible_sources
#print axioms two_fourteen_thirteen_eleven_fifteen_compatible_sources
#print axioms five_nine_eight_four_eleven_compatible_sources
#print axioms actual_two_nine_fourteen_one_fifteen_impossible
#print axioms actual_two_fourteen_thirteen_eleven_fifteen_impossible
#print axioms actual_five_nine_eight_four_eleven_impossible

end Actual196BSecondNongrowingRootOneLowSuffixFiveNine
