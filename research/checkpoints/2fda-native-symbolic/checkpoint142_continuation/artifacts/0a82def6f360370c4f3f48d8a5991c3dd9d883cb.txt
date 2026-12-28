import P196.Actual196BSecondNongrowingRootOneLowFifthNonzeroBranch
import P196.Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion

/-!
The actual prefix [3,9,12,4] is impossible.
It rules out the nongrowing branch below [7,9,4,10], forcing the SAME
genuine predecessor to grow. The surviving growing prefix retains all
three binary ports. No later coefficient or inverse search is introduced.
-/
namespace Actual196BSecondNongrowingRootOneLowSixthTen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Attributed unchanged copies of ZeroBranch's private constructor and projection utilities. -/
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

private theorem nongrowing_four
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = p) :
    NoOverflow p (wordPrefix q 4) 0 0 := by
  have h := actual_noOverflow q K 0 4 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 4) (wordPrefix q 4) 0 0 at h
  rw [hp] at h
  exact h

private theorem actual_four_impossible
    (p : List Nat) (hdead : ∀ s, LongCompatible p s → False)
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = p) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have h := actual_longCompatible (columnSum e K) K 4
    (canonical_admissible _ _ _ he) (by decide) hK
  rw [image_four (columnSum e K) K L d (by omega) hcols,hp] at h
  exact hdead _ h

private theorem asymmetric_four_width
    (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) (hne : a ≠ d)
    (hp : wordPrefix q 4 = [a,b,c,d]) : 5 ≤ L := by
  by_cases heq : L = 4
  · have hsym := ha.2.2.2.1 0 ha.1
    rw [heq] at hsym
    change q 0 = q 3 at hsym
    have h0 := congrArg (fun w : List Nat => w.headD 0) hp
    have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
    change q 0 = a at h0
    change q 3 = d at h3
    omega
  · omega

/-- Below the emitted prefix [1,9,16], every compatible fourth column is at least seven. -/
theorem one_nine_sixteen_small_impossible
    (v : Nat) (hvsmall : v < 7) (s : List Nat)
    (h : LongCompatible [1,9,16,v] s) : False := by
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
      change OverflowTail [9,16,v] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 8 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 8 8 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
      have hb := growing_output_bounds 8 z2 v a3 z3 hz2 hz3 hy3 hv3
      omega

/-- A second column fourteen is already incompatible with the leading one. -/
theorem one_fourteen_four_impossible
    (v w : Nat) (s : List Nat) (h : LongCompatible [1,14,v,w] s) : False := by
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
      change OverflowTail [14,v,w] _ 10 1 1 at tail0
      obtain ⟨a1,z1,_s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ := overflow_uncons tail0
      have hb := growing_output_bounds 1 1 14 a1 z1 (by decide) hz1 hy1 hv1
      omega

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

/-- Both nine-boundary alternatives are retained before actual ancestry is used. -/
theorem three_nine_twelve_four_nongrowing_sources
    (s : List Nat) (h : NoOverflow [3,9,12,4] s 0 0) :
    s = [1,9,16,1] ∨ s = [1,14,15,11] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 1 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 16 := by simpa using heq2
    have hport2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 4 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 1 := by simpa using heq3
    cases tail3
    left
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 15 := by simpa using heq2
    have hport2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 4 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 11 := by simpa using heq3
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']

private theorem three_nine_twelve_four_growing_impossible
    (s : List Nat) (h : OverflowTail [9,12,4] s 12 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 6 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  have hb := growing_output_bounds 6 z2 4 a3 z3 hz2 hz3 hy3 hv3
  omega

/-- A forward source of [3,9,12,4] cannot grow. -/
theorem three_nine_twelve_four_forward_nongrowing
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [3,9,12,4]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = 3 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : 3 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = 12 := by
      change 12 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3 = [9,12,4] at hrest
    rw [hrest,hzero] at htail
    exact False.elim (three_nine_twelve_four_growing_impossible _ htail)

/-- Both incoming modes are impossible after two genuine actual history steps. -/
theorem actual_three_nine_twelve_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,9,12,4]) : False := by
  have hL5 := asymmetric_four_width (columnSum d L) L 3 9 12 4
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have hip := (image_four q K L d hL hcols).trans hp
  have ho := three_nine_twelve_four_forward_nongrowing q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_four q K [3,9,12,4] ha hK ho hip
  rcases three_nine_twelve_four_nongrowing_sources _ hno with hleft | hright
  · exact actual_four_impossible [1,9,16,1]
      (one_nine_sixteen_small_impossible 1 (by decide))
      (t-1) K e (by omega) (by omega) he hleft
  · exact actual_four_impossible [1,14,15,11]
      (one_fourteen_four_impossible 15 11)
      (t-1) K e (by omega) (by omega) he hright

/-- The supplied nongrowing source has only the two necessary prefixes. -/
theorem seven_nine_four_ten_nongrowing_sources
    (s : List Nat) (h : NoOverflow [7,9,4,10] s 0 0) :
    s = [3,9,12,4] ∨ s = [3,14,11,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have heq0' : a0 = 3 := by simpa using heq0
  have hport0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hport0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 12 := by simpa using heq2
    have hport2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 10 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 4 := by simpa using heq3
    cases tail3
    left
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 11 := by simpa using heq2
    have hport2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 10 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 14 := by simpa using heq3
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']

/-- Actual ancestry forces growth below [7,9,4,10]. -/
theorem actual_seven_nine_four_ten_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,9,4,10]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hip := (image_four q K L d hL hcols).trans hp
    have hno := nongrowing_four q K [7,9,4,10] ha (by omega) ho hip
    rcases seven_nine_four_ten_nongrowing_sources _ hno with hleft | hright
    · exact False.elim (actual_three_nine_twelve_four_impossible
        (t-1) K e (by omega) (by omega) he hleft)
    · have hprefix2 := congrArg (fun w : List Nat => w.take 2) hright
      change wordPrefix q 2 = [3,14] at hprefix2
      exact False.elim (actual_three_fourteen_impossible
        (t-1) K e (by omega) (by omega) he hprefix2)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

/-- Every growing source retains three binary ports. -/
theorem seven_nine_four_ten_growing_sources
    (s : List Nat) (h : OverflowTail [9,4,10] s 16 1 1) :
    ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
      s = [2+9*c1,2+9*c2,8+9*c3] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 7 2 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 2 2 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,_hlow3⟩ := growing_source_balance 2 8 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  cases tail3
  refine ⟨z1,z2,z3,by omega,by omega,by omega,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2,heq3]

/-- The exact four-column prefix follows for the supplied growing forward source. -/
theorem seven_nine_four_ten_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [7,9,4,10]) :
    ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
      wordPrefix q 4 = [16,2+9*c1,2+9*c2,8+9*c3] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 7 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 7 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 16 := by
    change 16 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [9,4,10] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨c1,c2,c3,hc1,hc2,hc3,hsource⟩ :=
    seven_nine_four_ten_growing_sources _ htail
  refine ⟨c1,c2,c3,hc1,hc2,hc3,?_⟩
  change q 0 :: segment q 1 3 = [16,2+9*c1,2+9*c2,8+9*c3]
  rw [hzero,hsource]

/-- Preserve the genuine predecessor, its width, all columns and all surviving ports. -/
theorem actual_seven_nine_four_ten_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,9,4,10]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ c1 c2 c3, c1 ≤ 1 ∧ c2 ≤ 1 ∧ c3 ≤ 1 ∧
        wordPrefix (columnSum e K) 4 = [16,2+9*c1,2+9*c2,8+9*c3] := by
  have hL5 := asymmetric_four_width (columnSum d L) L 7 9 4 10
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_seven_nine_four_ten_growing_predecessor t L d ht hL hd hp
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four (columnSum e K) K L d hL hcols).trans hp
  have hshape := seven_nine_four_ten_forward_shape (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega) ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hshape⟩

#print axioms one_nine_sixteen_small_impossible
#print axioms one_fourteen_four_impossible
#print axioms three_nine_twelve_four_nongrowing_sources
#print axioms three_nine_twelve_four_forward_nongrowing
#print axioms actual_three_nine_twelve_four_impossible
#print axioms seven_nine_four_ten_nongrowing_sources
#print axioms actual_seven_nine_four_ten_growing_predecessor
#print axioms seven_nine_four_ten_forward_shape
#print axioms actual_seven_nine_four_ten_transport

end Actual196BSecondNongrowingRootOneLowSixthTen
