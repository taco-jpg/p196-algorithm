import P196.Actual196BSecondNongrowingRootOneLowSixthTen

/-!
The other nonzero fifth-row port leads to [7,9,4,12].
Keep both possible modes of its SAME genuine predecessor. Its nongrowing
branch has prefix [3,9,12,5], whose predecessor is forced to grow.
Both growing shapes retain their surviving binary parameter.
No inverse query, missing suffix assumption, or orbit membership claim
for a merely admissible word is introduced.
-/
namespace Actual196BSecondNongrowingRootOneLowSixthTwelve

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFifthDoubleZeroExclusion
open Actual196BSecondNongrowingRootOneLowSixthTen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/- Attributed unchanged copies of LowSixthTen's private constructor,
projection, width and boundary utilities. -/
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

theorem three_nine_twelve_five_nongrowing_sources
    (s : List Nat) (h : NoOverflow [3,9,12,5] s 0 0) :
    s = [1,9,16,2] ∨ s = [1,14,15,12] := by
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
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 5 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 2 := by simpa using heq3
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
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 5 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 12 := by simpa using heq3
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']

/-- Actual ancestry excludes both nongrowing sources of [3,9,12,5]. -/
theorem actual_three_nine_twelve_five_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,9,12,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have hL5 := asymmetric_four_width (columnSum d L) L 3 9 12 5
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hip := (image_four q K L d hL hcols).trans hp
    have hno := nongrowing_four q K [3,9,12,5] ha (by omega) ho hip
    rcases three_nine_twelve_five_nongrowing_sources _ hno with hleft | hright
    · exact False.elim (actual_four_impossible [1,9,16,2]
        (one_nine_sixteen_small_impossible 2 (by decide))
        (t-1) K e (by omega) (by omega) he hleft)
    · exact False.elim (actual_four_impossible [1,14,15,12]
        (one_fourteen_four_impossible 15 12)
        (t-1) K e (by omega) (by omega) he hright)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega

/-- The lower emission boundary fixes the last two source columns. -/
theorem three_nine_twelve_five_growing_sources
    (s : List Nat) (h : OverflowTail [9,12,5] s 12 1 1) :
    ∃ b, b ≤ 1 ∧ s = [6+9*b,15,9] := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 3 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 6 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hp2,_hp3,heq3,_hlow3⟩ := growing_minus_one_balance 6 z2 a3 z3
    (by decide) hz2 ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨z1,by omega,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2,hp2,heq3]

/-- The exact source prefix applies to the supplied growing forward source. -/
theorem three_nine_twelve_five_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [3,9,12,5]) :
    ∃ b, b ≤ 1 ∧ wordPrefix q 4 = [12,6+9*b,15,9] := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 3 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 3 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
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
  change segment (nextColumns q K) 1 3 = [9,12,5] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨b,hb,hsource⟩ := three_nine_twelve_five_growing_sources _ htail
  refine ⟨b,hb,?_⟩
  change q 0 :: segment q 1 3 = [12,6+9*b,15,9]
  rw [hzero,hsource]

/-- Preserve the same predecessor, full width and all forward columns. -/
theorem actual_three_nine_twelve_five_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,9,12,5]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1 = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ b, b ≤ 1 ∧ wordPrefix (columnSum e K) 4 = [12,6+9*b,15,9] := by
  have hL5 := asymmetric_four_width (columnSum d L) L 3 9 12 5
    (canonical_admissible _ _ _ hd) hL (by decide) hp
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_nine_twelve_five_growing_predecessor t L d ht hL hd hp
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four (columnSum e K) K L d hL hcols).trans hp
  have hshape := three_nine_twelve_five_forward_shape (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega) ho hip
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho,hshape⟩

/-- At the upper emission boundary, both ports and the next source are fixed. -/
theorem growing_plus_ten_balance (A p a z : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+10 = lowDigit a p + lowDigit (A+9*p) z) :
    p = 0 ∧ z = 1 ∧ a = 9 ∧ SevenColumn.carry a p = 0 := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hp' with rfl | rfl <;> rcases hz' with rfl | rfl
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    refine ⟨?_,?_,?_,?_⟩ <;> omega

theorem seven_nine_four_twelve_nongrowing_sources
    (s : List Nat) (h : NoOverflow [7,9,4,12] s 0 0) :
    s = [3,9,12,5] ∨ s = [3,14,11,15] := by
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
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 12 a3 1 0 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 5 := by simpa using heq3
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
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 12 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have heq3' : a3 = 15 := by simpa using heq3
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,heq0',heq1,heq2',heq3']

/-- The upper emission boundary fixes the final two source columns. -/
theorem seven_nine_four_twelve_growing_sources
    (s : List Nat) (h : OverflowTail [9,4,12] s 16 1 1) :
    ∃ b, b ≤ 1 ∧ s = [2+9*b,2,9] := by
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
  obtain ⟨hp2,_hp3,heq3,_hlow3⟩ := growing_plus_ten_balance 2 z2 a3 z3
    hz2 ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨z1,by omega,?_⟩
  rw [hs1,hs2,hs3,heq1,heq2,hp2,heq3]

/-- The exact source prefix applies to the supplied growing forward source. -/
theorem seven_nine_four_twelve_forward_shape
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [7,9,4,12]) :
    ∃ b, b ≤ 1 ∧ wordPrefix q 4 = [16,2+9*b,2,9] := by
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
  change segment (nextColumns q K) 1 3 = [9,4,12] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨b,hb,hsource⟩ := seven_nine_four_twelve_growing_sources _ htail
  refine ⟨b,hb,?_⟩
  change q 0 :: segment q 1 3 = [16,2+9*b,2,9]
  rw [hzero,hsource]

/-- Both incoming modes keep the same actual predecessor and full column map. -/
theorem actual_seven_nine_four_twelve_transport
    (t L : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,9,4,12]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      ((DecimalDigits.carry (columnSum e K) K = 1 ∧ K+1 = L ∧
          ∃ b, b ≤ 1 ∧ wordPrefix (columnSum e K) 4 = [16,2+9*b,2,9]) ∨
        (DecimalDigits.carry (columnSum e K) K = 0 ∧ K = L ∧
          wordPrefix (columnSum e K) 4 = [3,9,12,5] ∧
          ∃ f M, Canonical (orbit 196 (t-2)) f M ∧
            M+1 = K ∧ nextWidth (columnSum f M) M = K ∧
            (∀ i, i < K → nextColumns (columnSum f M) M i = columnSum e K i) ∧
            DecimalDigits.carry (columnSum f M) M = 1 ∧
            ∃ b, b ≤ 1 ∧ wordPrefix (columnSum f M) 4 = [12,6+9*b,15,9])) := by
  have hL5 := asymmetric_four_width (columnSum d L) L 7 9 4 12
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
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_four q K [7,9,4,12] ha hK ho hip
    rcases seven_nine_four_twelve_nongrowing_sources _ hno with hleft | hright
    · right
      refine ⟨ho,hKeq,hleft,?_⟩
      obtain ⟨f,M,hf,hM,hfwidth,hfcols,hfo,hfp⟩ :=
        actual_three_nine_twelve_five_transport (t-1) K e
          (by omega) hK he hleft
      have ht2 : t-1-1 = t-2 := by omega
      rw [ht2] at hf
      exact ⟨f,M,hf,hM,hfwidth,hfcols,hfo,hfp⟩
    · have hprefix2 := congrArg (fun w : List Nat => w.take 2) hright
      change wordPrefix q 2 = [3,14] at hprefix2
      exact False.elim (actual_three_fourteen_impossible
        (t-1) K e (by omega) (by omega) he hprefix2)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hKeq : K+1 = L := by simpa [nextWidth,ho1] using hwidth
    have hshape := seven_nine_four_twelve_forward_shape q K ha hK ho1 hip
    exact Or.inl ⟨ho1,hKeq,hshape⟩

#print axioms three_nine_twelve_five_nongrowing_sources
#print axioms actual_three_nine_twelve_five_growing_predecessor
#print axioms three_nine_twelve_five_forward_shape
#print axioms actual_three_nine_twelve_five_transport
#print axioms growing_plus_ten_balance
#print axioms seven_nine_four_twelve_nongrowing_sources
#print axioms seven_nine_four_twelve_forward_shape
#print axioms actual_seven_nine_four_twelve_transport

end Actual196BSecondNongrowingRootOneLowSixthTwelve
