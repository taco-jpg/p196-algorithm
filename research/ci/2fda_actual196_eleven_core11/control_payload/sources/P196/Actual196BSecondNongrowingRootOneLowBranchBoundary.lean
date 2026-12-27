import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-!
A seven-column boundary obstruction for the low-bit symbolic branch.
The actual prefix [9,14,10,2,13,11,17] has only its nongrowing mode,
whose same predecessor prefix is [4,17,4,11,6,5,18].
That prefix has no positive compatible predecessor in either mode.

This is a symbolic carry argument with two genuine actual predecessor rows.
Later coefficients remain unrestricted. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneLowBranchBoundary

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
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

private theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧ carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

/-- At these exact carry ports the coefficient eighteen cannot be emitted. -/
theorem eighteen_at_zero_one_impossible (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hc : carry a z = 1)
    (hv : 18 = lowDigit a 0 + lowDigit a z) : False := by
  have hz' : z = 0 ∨ z = 1 := by omega
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Both possible incoming modes fail for this exact boundary prefix. -/
theorem seven_boundary_impossible (s : List Nat)
    (h : LongCompatible [4,17,4,11,6,5,18] s) : False := by
  cases h with
  | noOverflow _hpositive hno =>
      obtain ⟨a0,z0,s0,_hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
        nongrowing_uncons hno
      obtain ⟨_heqa0,heqz0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
        (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
      rw [hlow0,heqz0] at tail0
      obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
        nongrowing_uncons tail0
      obtain ⟨_heqa1,heqz1,hlow1⟩ := nongrowing_inverse_unique 17 a1 0 0 z1
        (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
      rw [hlow1,heqz1] at tail1
      obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
        nongrowing_uncons tail1
      obtain ⟨_heqa2,heqz2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
        (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
      rw [hlow2,heqz2] at tail2
      obtain ⟨a3,z3,s3,_hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
        nongrowing_uncons tail2
      obtain ⟨_heqa3,heqz3,hlow3⟩ := nongrowing_inverse_unique 11 a3 1 0 z3
        (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
      rw [hlow3,heqz3] at tail3
      obtain ⟨a4,z4,s4,_hs4,ha4,hz4,hy4,hv4,tail4⟩ :=
        nongrowing_uncons tail3
      obtain ⟨_heqa4,heqz4,hlow4⟩ := nongrowing_inverse_unique 6 a4 0 0 z4
        (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
      rw [hlow4,heqz4] at tail4
      obtain ⟨a5,z5,s5,_hs5,ha5,hz5,hy5,hv5,tail5⟩ :=
        nongrowing_uncons tail4
      obtain ⟨_heqa5,heqz5,hlow5⟩ := nongrowing_inverse_unique 5 a5 0 0 z5
        (by decide) (by decide) (by decide) ha5 (by decide) hz5 hy5 hv5
      rw [hlow5,heqz5] at tail5
      obtain ⟨a6,z6,s6,_hs6,ha6,hz6,hy6,hv6,_tail6⟩ :=
        nongrowing_uncons tail5
      exact eighteen_at_zero_one_impossible a6 z6 ha6 hz6 hy6 hv6
  | overflow _hpositive ha hv tail0 =>
      obtain ⟨z,hz,hy⟩ := tail0.outer_carry
      obtain ⟨_hbound,heq⟩ := overflowFirst_eq ha hz hy hv
      rw [← heq] at tail0
      change OverflowTail [17,4,11,6,5,18] _ 13 1 1 at tail0
      obtain ⟨a1,z1,s1,_hs1,_ha1,hz1,hy1,hv1,_tail1⟩ :=
        overflow_uncons tail0
      have hbound := growing_output_bounds 4 1 17 a1 z1
        (by decide) hz1 hy1 hv1
      omega

private theorem prefix_seven (q : Nat → Nat) :
    wordPrefix q 7 = [q 0,q 1,q 2,q 3,q 4,q 5,q 6] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- Preserve the actual predecessor when applying the boundary obstruction. -/
theorem actual_seven_boundary_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [4,17,4,11,6,5,18]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 7 ≤ K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 7
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 7 =
      wordPrefix (columnSum d L) 7 := by
    rw [prefix_seven,prefix_seven,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega)]
  rw [himage,hp] at hactual
  exact seven_boundary_impossible _ hactual

private theorem low_family_nongrowing_witness :
    NoOverflow [9,14,10,2,13,11,17] [4,17,4,11,6,5,18] 0 0 := by
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 0) (by decide) (by decide) (by decide) (by decide) ?_
  refine NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide) ?_
  exact NoOverflow.cons (z := 1) (by decide) (by decide) (by decide) (by decide)
    (NoOverflow.nil _ _)

private theorem low_family_nongrowing_unique (s : List Nat)
    (h : NoOverflow [9,14,10,2,13,11,17] s 0 0) :
    s = [4,17,4,11,6,5,18] := by
  obtain ⟨a,z,r,hs,ha,hz,hc,he,tail⟩ := nongrowing_uncons h
  obtain ⟨heqa,heqz,hlow⟩ := nine_zero_ports a z ha hz hc he
  rw [hlow,heqz] at tail
  have chosen := low_family_nongrowing_witness
  obtain ⟨b,w,r2,hs2,hb,hw,hc2,he2,tail2⟩ := nongrowing_uncons chosen
  obtain ⟨heqb,heqw,hlow2⟩ := nine_zero_ports b w hb hw hc2 he2
  rw [hlow2,heqw] at tail2
  have hsafety : ∀ v, v ∈ [14,10,2,13,11,17] →
      1 ≤ v ∧ v ≤ 17 ∧ v ≠ 9 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_,?_,?_⟩ <;> omega
  have hr := interior_nongrowing_unique [14,10,2,13,11,17]
    r r2 0 1 hsafety (by decide) (by decide) tail tail2
  rw [hs,hs2,heqa,heqb,hr]

private theorem low_family_growing_impossible (s : List Nat)
    (tail0 : OverflowTail [14,10,2,13,11,17] s 18 1 1) : False := by
  obtain ⟨a1,z1,s1,_hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 9 5 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,_hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 5 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,_hs3,_ha3,hz3,hy3,hv3,_tail3⟩ :=
    overflow_uncons tail2
  have hbound := growing_output_bounds 5 z2 2 a3 z3 hz2 hz3 hy3 hv3
  omega

/-- A new uniform low-bit restriction, with all later coefficients unrestricted. -/
theorem actual_low_family_seven_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 9 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7 = [9,14,10,2,13,11,17]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 8 ≤ K := by
    change nextWidth q K = L at hwidth
    omega
  have himage : wordPrefix (nextColumns q K) 7 =
      wordPrefix (columnSum d L) 7 := by
    rw [prefix_seven,prefix_seven,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega)]
  have hfam := himage.trans hp
  by_cases ho : DecimalDigits.carry q K = 0
  · have hactual := actual_noOverflow q K 0 7 ha (by omega) ho
    simp only [Nat.sub_zero,DecimalDigits.carry,ho] at hactual
    change NoOverflow (wordPrefix (nextColumns q K) 7) (wordPrefix q 7) 0 0
      at hactual
    rw [hfam] at hactual
    have hprefix := low_family_nongrowing_unique _ hactual
    exact actual_seven_boundary_impossible (t-1) K e (by omega) hK he hprefix
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 6 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hfam
    change nextColumns q K 0 = 9 at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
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
    change segment (nextColumns q K) 1 6 = [14,10,2,13,11,17] at hrest
    rw [hrest,hzero] at htail
    exact low_family_growing_impossible _ htail

#print axioms actual_seven_boundary_impossible
#print axioms actual_low_family_seven_impossible

end Actual196BSecondNongrowingRootOneLowBranchBoundary
