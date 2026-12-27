import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-!
Determine the shape of the fourth actual row in the low branch.
The growing image [1,4,6,2,10+b] has source prefix
[10,3+9*c,12,9,b] for one binary c. The terminal carry relation is retained.
This is scalar symbolic transport, not an inverse search. Strict checking
and independent review remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFourthRowShape

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
open SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode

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

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

/-- The fourth scalar coefficient uses the retained terminal reverse carry. -/
theorem low_return_growing_source
    (b : Nat) (s : List Nat) (hb : b ≤ 1)
    (h : OverflowTail [4,6,2,10+b] s 10 1 1) :
    ∃ c, c ≤ 1 ∧ s = [3+9*c,12,9,b] := by
  obtain ⟨a1,z1,s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 3 1 a1 z1 r1
    (by decide) (by decide) (by decide) ha1 hz1 hr1 hy1 hv1 hrev1
  rw [hlow1,heq1] at tail1
  obtain ⟨a2,z2,s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 3 3 z1 a2 z2 r2
    (by decide) (by decide) hz1 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2] at tail2
  obtain ⟨a3,z3,s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨hz2one,hz3zero,heq3,hlow3⟩ :=
    growing_minus_one_balance 3 z2 a3 z3 (by decide) hz2 ha3 hz3 hy3 hv3
  rw [hlow3,heq3,hz3zero] at tail3
  obtain ⟨a4,z4,s4,hs4,_ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,_hr4,hrev4⟩ := tail4.outer_carry
  have hz4zero : z4 = 0 := by
    simp only [SevenColumn.carry] at hy4
    omega
  rw [hz4zero] at hv4 hrev4
  have heq4 : a4 = b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hv4 hrev4
    omega
  refine ⟨z1,by omega,?_⟩
  cases tail4
  rw [hs1,hs2,hs3,hs4,heq1,heq2,hz2one,heq3,heq4]

/-- Identify the supplied growing source while preserving its actual terminal data. -/
theorem low_return_forward_source_shape
    (q : Nat → Nat) (K b : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K) (hb : b ≤ 1)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [1,4,6,2,10+b]) :
    ∃ c, c ≤ 1 ∧ wordPrefix q 5 = [10,3+9*c,12,9,b] := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change nextColumns q K 0 = 1 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter1 : 1 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [hhead] using houter
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter1
  have hzero : q 0 = 10 := by
    change 10 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [4,6,2,10+b] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨c,hc,hsource⟩ := low_return_growing_source b (segment q 1 4) hb htail
  refine ⟨c,hc,?_⟩
  change q 0 :: segment q 1 4 = [10,3+9*c,12,9,b]
  rw [hzero,hsource]

/-- A genuine predecessor, its exact width and every forward coefficient are returned. -/
theorem actual_low_return_growing_shape
    (t L b : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 6 ≤ L) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [1,4,6,2,10+b]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 ∧
      ∃ c, c ≤ 1 ∧ wordPrefix (columnSum e K) 5 = [10,3+9*c,12,9,b] := by
  have hhead := congrArg (fun w : List Nat => w.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  have ha := canonical_admissible _ _ _ he
  have hwidth' : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hK : 5 ≤ K := by omega
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      wordPrefix (columnSum d L) 5 := by
    rw [prefix_five,prefix_five,
      hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega)]
  exact ⟨e,K,he,hwidth,hcols,ho,
    low_return_forward_source_shape (columnSum e K) K b ha hK hb ho
      (himage.trans hp)⟩

#print axioms low_return_growing_source
#print axioms low_return_forward_source_shape
#print axioms actual_low_return_growing_shape

end Actual196BSecondNongrowingRootOneLowFourthRowShape
