import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-!
A low-return obstruction for the same root1 symbolic ancestry.
The prefix [1,4,6,3,u] with u at least eleven has no positive compatible
predecessor. Its forced shifted source bases are one, three, three, zero.

This is an arbitrary-tail obstruction, not an inverse enumeration.
The actual endpoint retains one genuine canonical predecessor.
Strict compilation and the imported new source remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowReturnObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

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

/-- The zero target difference still fixes the source and both outgoing ports. -/
theorem growing_zero_balance (A p a z r : Nat)
    (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A = lowDigit a p + lowDigit (A+9*p) z)
    (hreverse : carry a r = z) :
    a = 0+9*z ∧ carry a p = z := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hp' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;>
    rcases hr' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;>
    constructor <;> omega

/-- No positive source can emit this five-column prefix in either mode. -/
theorem one_four_six_three_high_impossible
    (u : Nat) (s : List Nat) (hu : 11 ≤ u)
    (h : LongCompatible [1,4,6,3,u] s) : False := by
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
      change OverflowTail [4,6,3,u] _ 10 1 1 at tail0
      obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
        overflow_uncons tail0
      obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
      obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 3 1 a1 z1 r1
        (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
      rw [hlow1,heq1] at tail1
      obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
        overflow_uncons tail1
      obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
      obtain ⟨heq2,hlow2⟩ := growing_source_balance 3 3 z1 a2 z2 r2
        (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
      rw [hlow2,heq2] at tail2
      obtain ⟨a3,z3,s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
        overflow_uncons tail2
      obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
      obtain ⟨heq3,hlow3⟩ := growing_zero_balance 3 z2 a3 z3 r3
        hz2 ha3 hz3 hr3 hy3 hv3 hrev3
      rw [hlow3,heq3] at tail3
      obtain ⟨a4,z4,s4,_hs4,_ha4,hz4,hy4,hv4,_tail4⟩ :=
        overflow_uncons tail3
      have hbound := growing_output_bounds 0 z3 u a4 z4 hz3 hz4 hy4 hv4
      omega

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The obstruction applies to one genuine actual predecessor and arbitrary suffix. -/
theorem actual_one_four_six_three_high_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hu : 11 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,4,6,3,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 5
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  rw [himage,hp] at hactual
  exact one_four_six_three_high_impossible u _ hu hactual


/-- This exact short witness is reused only after actual nongrowing transport. -/
private theorem two_eight_nongrowing_witness (b : Nat) (hb : b ≤ 1) :
    NoOverflow [2,8,12,7,5+3*b] [1,4,6,3,12+2*b] 0 0 := by
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl
  · exact NoOverflow.cons (z := 1) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _)
  · exact NoOverflow.cons (z := 0) (by decide) (by decide)
      (by decide) (by decide) (NoOverflow.nil _ _)

/-- The same actual [2,8,12,7,5+3*b] row must have a growing predecessor. -/
theorem actual_two_eight_twelve_seven_growing_predecessor
    (t L b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 7 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,12,7,5+3*b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · have hactual := actual_noOverflow q K 0 5 ha (by omega) ho
    simp only [Nat.sub_zero] at hactual
    rw [ho] at hactual
    change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0
      at hactual
    rw [himage,hp] at hactual
    have hsafety : ∀ v, v ∈ [2,8,12,7,5+3*b] →
        1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      all_goals
        refine ⟨?_,?_,?_⟩ <;> omega
    have hprefix := interior_nongrowing_unique
      [2,8,12,7,5+3*b] (wordPrefix q 5) [1,4,6,3,12+2*b] 0 0
      hsafety (by decide) (by decide) hactual (two_eight_nongrowing_witness b hb)
    exact False.elim (actual_one_four_six_three_high_impossible
      (t-1) K (12+2*b) e (by omega) hK (by omega) he hprefix)
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    change DecimalDigits.carry q K = 1
    omega


/-- A drop below the shifted base forces the unique unequal-port source nine. -/
theorem growing_minus_one_balance (A p a z : Nat)
    (hA : 1 ≤ A) (hp : p < 2) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry (A+9*p) z = p)
    (hv : A-1 = lowDigit a p + lowDigit (A+9*p) z) :
    p = 1 ∧ z = 0 ∧ a = 9 ∧ carry a p = 1 := by
  cases A with
  | zero => omega
  | succ B =>
      change SevenColumn.carry (B+1+9*p) z = p at hy
      change B = lowDigit a p + lowDigit (B+1+9*p) z at hv
      have hp' : p = 0 ∨ p = 1 := by omega
      have hz' : z = 0 ∨ z = 1 := by omega
      rcases hp' with rfl | rfl <;>
        rcases hz' with rfl | rfl
      all_goals
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
        refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- The complementary shifted prefix forces its next coefficient to be at least nine. -/
theorem two_eight_twelve_five_growing_tail_impossible
    (u : Nat) (s : List Nat) (hu : u ≤ 8)
    (tail0 : OverflowTail [8,12,5,u] s 11 1 1) : False := by
  obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 6 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 6 6 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    overflow_uncons tail2
  obtain ⟨_hp3,heqz3,heqa3,hlow3⟩ := growing_minus_one_balance 6 z2 a3 z3
    (by decide) hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heqa3,heqz3] at tail3
  obtain ⟨a4,z4,s4,_hs4,_ha4,_hz4,hy4,hv4,_tail4⟩ :=
    overflow_uncons tail3
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
  omega

/-- Keep the same actual predecessor and force its nongrowing terminal carry. -/
theorem actual_two_eight_twelve_five_nongrowing_predecessor
    (t L u : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hu : u ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [2,8,12,5,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  have hfam := himage.trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hfam
    change nextColumns q K 0 = 2 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter2 : 2 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      exact houter
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter2
    have hzero : q 0 = 11 := by
      change 11 = q 0 at heq
      exact heq.symm
    have hrest := congrArg List.tail hfam
    change segment (nextColumns q K) 1 4 = [8,12,5,u] at hrest
    rw [hrest,hzero] at htail
    exact False.elim (two_eight_twelve_five_growing_tail_impossible u _ hu htail)

#print axioms actual_one_four_six_three_high_impossible
#print axioms actual_two_eight_twelve_seven_growing_predecessor
#print axioms actual_two_eight_twelve_five_nongrowing_predecessor

end Actual196BSecondNongrowingRootOneLowReturnObstruction
