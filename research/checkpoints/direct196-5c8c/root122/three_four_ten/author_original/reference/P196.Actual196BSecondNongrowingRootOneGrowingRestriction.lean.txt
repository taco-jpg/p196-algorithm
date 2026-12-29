import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
A uniform mode restriction for the saved growing bit family.
Every genuine growing predecessor must use one of two complete target words.
The nongrowing alternative is retained on the same canonical predecessor.

The proof uses adjacent carry-port bounds and exact source balancing.
It does not enumerate inverse queries or claim a closed family, cycle,
whole-root exclusion, or actual reachability. Strict compilation is pending.
-/
namespace Actual196BSecondNongrowingRootOneGrowingRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail =>
      exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

/-- Bounds on an emitted coefficient, retaining the current shifted carry. -/
theorem growing_output_bounds (A p v a z : Nat)
    (hp : p < 2) (hz : z < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : v = lowDigit a p + lowDigit (A+9*p) z) :
    A ≤ v+1 ∧ v ≤ A+10 := by
  simp only [SevenColumn.carry, SevenColumn.lowDigit] at *
  constructor <;> omega

/-- An interior target difference forces equal outgoing ports and its source. -/
theorem growing_source_balance (A B p a z r : Nat)
    (hB : 1 ≤ B) (hB8 : B ≤ 8)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A+B = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : carry a r = z) :
    a = B+9*z ∧ carry a p = z := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry, SevenColumn.lowDigit] at * <;>
    constructor <;> omega

/-- All growing alternatives retain the eight forced target bits. -/
theorem family_growing_bits
    (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) (s : List Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1)
    (tail0 : OverflowTail
      [14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10] s 18 1 1) :
    b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧
      b6 = 0 ∧ b7 = 0 ∧ b8 = 1 ∧ b9 = 0 := by
  obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  have bounds2 := growing_output_bounds 5 z1 (1+9*b2) a2 z2
    hz1 hz2 hy2 hv2
  have hb2 : b2 = 1 := by omega
  rw [hb2] at hv2
  change 5+5 = lowDigit a2 z1 + lowDigit (5+9*z1) z2 at hv2
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 5 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  have bounds3 := growing_output_bounds 5 z2 (2+9*b3) a3 z3
    hz2 hz3 hy3 hv3
  have hb3 : b3 = 1 := by omega
  rw [hb3] at hv3
  change 5+6 = lowDigit a3 z2 + lowDigit (5+9*z2) z3 at hv3
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  obtain ⟨heq3,hlow3⟩ := growing_source_balance 5 6 z2 a3 z3 r3
    (by decide) (by decide) hz2 ha3 hz3 hr3 hy3 hv3 hrev3
  rw [hlow3,heq3] at tail3
  obtain ⟨a4,z4,s4,_hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  have bounds4 := growing_output_bounds 6 z3 (4+9*b4) a4 z4
    hz3 hz4 hy4 hv4
  have hb4 : b4 = 1 := by omega
  rw [hb4] at hv4
  change 6+7 = lowDigit a4 z3 + lowDigit (6+9*z3) z4 at hv4
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  obtain ⟨heq4,hlow4⟩ := growing_source_balance 6 7 z3 a4 z4 r4
    (by decide) (by decide) hz3 ha4 hz4 hr4 hy4 hv4 hrev4
  rw [hlow4,heq4] at tail4
  obtain ⟨a5,z5,s5,_hs5,ha5,hz5,hy5,hv5,tail5⟩ := overflow_uncons tail4
  have bounds5 := growing_output_bounds 7 z4 (2+9*b5) a5 z5
    hz4 hz5 hy5 hv5
  have hb5 : b5 = 1 := by omega
  rw [hb5] at hv5
  change 7+4 = lowDigit a5 z4 + lowDigit (7+9*z4) z5 at hv5
  obtain ⟨r5,hr5,hrev5⟩ := tail5.outer_carry
  obtain ⟨heq5,hlow5⟩ := growing_source_balance 7 4 z4 a5 z5 r5
    (by decide) (by decide) hz4 ha5 hz5 hr5 hy5 hv5 hrev5
  rw [hlow5,heq5] at tail5
  obtain ⟨a6,z6,s6,_hs6,ha6,hz6,hy6,hv6,tail6⟩ := overflow_uncons tail5
  have bounds6 := growing_output_bounds 4 z5 (8+9*b6) a6 z6
    hz5 hz6 hy6 hv6
  have hb6 : b6 = 0 := by omega
  rw [hb6] at hv6
  change 4+4 = lowDigit a6 z5 + lowDigit (4+9*z5) z6 at hv6
  obtain ⟨r6,hr6,hrev6⟩ := tail6.outer_carry
  obtain ⟨heq6,hlow6⟩ := growing_source_balance 4 4 z5 a6 z6 r6
    (by decide) (by decide) hz5 ha6 hz6 hr6 hy6 hv6 hrev6
  rw [hlow6,heq6] at tail6
  obtain ⟨a7,z7,s7,_hs7,ha7,hz7,hy7,hv7,tail7⟩ := overflow_uncons tail6
  have bounds7 := growing_output_bounds 4 z6 (8+9*b7) a7 z7
    hz6 hz7 hy7 hv7
  have hb7 : b7 = 0 := by omega
  rw [hb7] at hv7
  change 4+4 = lowDigit a7 z6 + lowDigit (4+9*z6) z7 at hv7
  obtain ⟨r7,hr7,hrev7⟩ := tail7.outer_carry
  obtain ⟨heq7,hlow7⟩ := growing_source_balance 4 4 z6 a7 z7 r7
    (by decide) (by decide) hz6 ha7 hz7 hr7 hy7 hv7 hrev7
  rw [hlow7,heq7] at tail7
  obtain ⟨a8,z8,s8,_hs8,ha8,hz8,hy8,hv8,tail8⟩ := overflow_uncons tail7
  have bounds8 := growing_output_bounds 4 z7 (1+9*b8) a8 z8
    hz7 hz8 hy8 hv8
  have hb8 : b8 = 1 := by omega
  rw [hb8] at hv8
  change 4+6 = lowDigit a8 z7 + lowDigit (4+9*z7) z8 at hv8
  obtain ⟨r8,hr8,hrev8⟩ := tail8.outer_carry
  obtain ⟨heq8,hlow8⟩ := growing_source_balance 4 6 z7 a8 z8 r8
    (by decide) (by decide) hz7 ha8 hz8 hr8 hy8 hv8 hrev8
  rw [hlow8,heq8] at tail8
  obtain ⟨a9,z9,s9,_hs9,_ha9,hz9,hy9,hv9,_tail9⟩ := overflow_uncons tail8
  have bounds9 := growing_output_bounds 6 z8 (8+9*b9) a9 z9
    hz8 hz9 hy9 hv9
  have hb9 : b9 = 0 := by omega
  exact ⟨hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9⟩

private theorem prefix_eleven (q : Nat → Nat) :
    wordPrefix q 11 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8,q 9,q 10] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Keep the same actual predecessor, full forward equations, and both modes. -/
theorem actual_family_predecessor_modes
    (t L b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 12 ≤ L)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 11 =
      [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      (DecimalDigits.carry (columnSum e K) K = 0 ∨
        wordPrefix (columnSum d L) 11 = [9,14,10,11,13,11,8,8,10,8,1] ∨
        wordPrefix (columnSum d L) 11 = [9,14,10,11,13,11,8,8,10,8,10]) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 11 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 11 =
      wordPrefix (columnSum d L) 11 := by
    rw [prefix_eleven,prefix_eleven,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega),
      hcols 8 (by omega),hcols 9 (by omega),hcols 10 (by omega)]
  have hfam := himage.trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · exact Or.inl ho
  · apply Or.inr
    have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 10 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 10) (segment q 1 10)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hfam
    change nextColumns q K 0 = 9 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, ho1,
        DecimalDigits.carry, SevenColumn.lowDigit, Nat.add_comm] using hemit
    have houter9 : 9 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter9
    have hzero : q 0 = 18 := by
      change 18 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hfam
    change segment (nextColumns q K) 1 10 =
      [14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
        8+9*b7,1+9*b8,8+9*b9,1+9*b10] at hrest
    rw [hrest,hzero] at htail
    obtain ⟨hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9⟩ :=
      family_growing_bits b2 b3 b4 b5 b6 b7 b8 b9 b10 (segment q 1 10)
        h2 h3 h4 h5 h6 h7 h8 h9 htail
    have hb10 : b10 = 0 ∨ b10 = 1 := by omega
    rcases hb10 with hb10 | hb10
    · left
      rw [hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10] at hp
      exact hp
    · right
      rw [hb2,hb3,hb4,hb5,hb6,hb7,hb8,hb9,hb10] at hp
      exact hp

#print axioms actual_family_predecessor_modes

end Actual196BSecondNongrowingRootOneGrowingRestriction
