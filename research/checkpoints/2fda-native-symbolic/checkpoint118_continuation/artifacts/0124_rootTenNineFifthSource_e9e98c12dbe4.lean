import P196.Actual196BSecondNongrowingRootOneLowTenNineGrowing
import P196.Actual196BSecondNongrowingRootOneLowNineNineFourteenObstruction

/-!
The fifth output column closes the remaining growing branch for
[10,9,4,4+9*c,6+e+9*b], with c,e,b <= 1.
Every local source retains the following reverse carry, including the
terminal OverflowTail port. Actual transport uses the SAME predecessor.
The five private constructor/projection/boundary utilities are attributed
copies from LowTenNineGrowing and LowFourFourteenSixteenObstruction.
No inverse enumeration or orbit census is used. Strict Lean is pending.
-/
namespace Actual196BSecondNongrowingRootOneLowTenNineFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowTenNineGrowing
open Actual196BSecondNongrowingRootOneLowNineNineFourteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

private theorem nine_after_nine_high_source (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry 9 z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit 9 z) :
    a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem four_after_nine_high_source (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hy : SevenColumn.carry 9 z = 1)
    (hv : 4 = lowDigit a 0 + lowDigit 9 z)
    (hrev : SevenColumn.carry a r = z) :
    a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_fifth_suffix_cases
    (c e b a z v w r : Nat)
    (hc : c ≤ 1) (he : e ≤ 1) (hb : b ≤ 1)
    (ha : a < 19) (hz : z < 2) (hv : v < 19) (hw : w < 2) (hr : r < 2)
    (hy3 : SevenColumn.carry 14 z = 1)
    (hv3 : 4+9*c = lowDigit a 1 + lowDigit 14 z)
    (hy4 : SevenColumn.carry a w = z)
    (hv4 : 6+e+9*b = lowDigit v (SevenColumn.carry a 1) + lowDigit a w)
    (hreverse : SevenColumn.carry v r = w) :
    SuffixCases a v := by
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases hc' with rfl | rfl
  · obtain ⟨_hp,hz0,ha9,hlow⟩ := growing_minus_one_balance 5 1 a z
      (by decide) (by decide) ha hz hy3 hv3
    rw [hlow,ha9] at hv4
    rw [ha9,hz0] at hy4
    have hvsmall : 5 ≤ v ∧ v ≤ 6 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4 hreverse
      constructor <;> omega
    exact Or.inl ⟨ha9,hvsmall⟩
  · obtain ⟨heq,hlow⟩ := growing_source_balance 5 8 1 a z w
      (by decide) (by decide) (by decide) ha hz hw hy3 hv3 hy4
    rw [hlow,heq] at hv4
    rw [heq] at hy4
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · have hbounds := growing_output_bounds 8 z (6+e+9*0) v w hz hw hy4 hv4
      have he1 : e = 1 := by omega
      have hv4' : 8-1 = lowDigit v z + lowDigit (8+9*z) w := by
        simpa [he1] using hv4
      obtain ⟨hz1,_hw0,hv9,_hlowv⟩ := growing_minus_one_balance 8 z v w
        (by decide) hz hv hw hy4 hv4'
      have ha17 : a = 17 := by omega
      exact Or.inr (Or.inl ⟨ha17,hv9⟩)
    · have hv4' : 8+(7+e) = lowDigit v z + lowDigit (8+9*z) w := by
        have heqv : 8+(7+e) = 6+e+9*1 := by omega
        rw [heqv]
        exact hv4
      obtain ⟨heqv,_hlowv⟩ := growing_source_balance 8 (7+e) z v w r
        (by omega) (by omega) hz hv hw hr hy4 hv4' hreverse
      apply Or.inr
      apply Or.inr
      constructor <;> omega

/-- The complete four-column tail supplies the exact suffix cases of its source. -/
theorem ten_nine_four_fifth_growing_sources
    (c e b : Nat) (s : List Nat)
    (hc : c ≤ 1) (he : e ≤ 1) (hb : b ≤ 1)
    (h : OverflowTail [9,4,4+9*c,6+e+9*b] s 9 0 1) :
    ∃ v w, s = [9,14,v,w] ∧ SuffixCases v w := by
  obtain ⟨a1,z1,_s1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨heq1,hport1,hlow1⟩ := nine_after_nine_high_source
    a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,heq1,hport1] at tail1
  obtain ⟨a2,z2,_s2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨heq2,hport2,hlow2⟩ := four_after_nine_high_source
    a2 z2 r2 ha2 hz2 hr2 hy2 hv2 hrev2
  rw [hlow2,heq2,hport2] at tail2
  obtain ⟨a3,z3,_s3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨a4,z4,_s4,hs4,ha4,hz4,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨r4,hr4,hrev4⟩ := tail4.outer_carry
  have hcase := growing_fifth_suffix_cases c e b a3 z3 a4 z4 r4
    hc he hb ha3 hz3 ha4 hz4 hr4 hy3 hv3 hy4 hv4 hrev4
  cases tail4
  refine ⟨a3,a4,?_,hcase⟩
  rw [hs1,hs2,hs3,hs4,heq1,heq2]

/-- The complete forward equation converts the local suffix result to five source columns. -/
theorem ten_nine_four_fifth_forward_shape
    (c e b : Nat) (q : Nat → Nat) (K : Nat)
    (hc : c ≤ 1) (he : e ≤ 1) (hb : b ≤ 1)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 5 = [10,9,4,4+9*c,6+e+9*b]) :
    ∃ v w, wordPrefix q 5 = [9,9,14,v,w] ∧ SuffixCases v w := by
  have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun p : List Nat => p.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have houter : 10 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    rw [← hhead]
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = 9 := by
    change 9 = q 0 at heq
    exact heq.symm
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 4 = [9,4,4+9*c,6+e+9*b] at hrest
  rw [hrest,hzero] at htail
  obtain ⟨v,w,hsource,hcase⟩ := ten_nine_four_fifth_growing_sources c e b _ hc he hb htail
  refine ⟨v,w,?_,hcase⟩
  change q 0 :: segment q 1 4 = [9,9,14,v,w]
  rw [hzero,hsource]

/-- The forced growing mode and fifth-column refinement keep the SAME actual row. -/
theorem actual_ten_nine_four_fifth_transport
    (t L c e b : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L) (hc : c ≤ 1) (he : e ≤ 1) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,9,4,4+9*c,6+e+9*b]) :
    ∃ f K v w, Canonical (orbit 196 (t-1)) f K ∧
      K+1 = L ∧ nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f K) K = 1 ∧
      wordPrefix (columnSum f K) 5 = [9,9,14,v,w] ∧ SuffixCases v w := by
  have hfour := congrArg (fun p : List Nat => p.take 4) hp
  change wordPrefix (columnSum d L) 4 = [10,9,4,4+9*c] at hfour
  have hL6 := ten_nine_four_width (columnSum d L) L c
    (canonical_admissible _ _ _ hd) (by omega) hc hfour
  obtain ⟨f,K,hf,hwidth,hcols,ho⟩ :=
    actual_ten_nine_four_growing_predecessor t L c d ht (by omega) hc hd hfour
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_five (columnSum f K) K L d hL hcols).trans hp
  obtain ⟨v,w,hsource,hcase⟩ := ten_nine_four_fifth_forward_shape c e b
    (columnSum f K) K hc he hb (canonical_admissible _ _ _ hf) (by omega) ho hip
  exact ⟨f,K,v,w,hf,hKeq,hwidth,hcols,ho,hsource,hcase⟩

/-- All displayed bit choices are impossible after six actual steps. -/
theorem actual_ten_nine_four_fifth_impossible
    (t L c e b : Nat) (d : Nat → Nat)
    (ht : 6 ≤ t) (hL : 5 ≤ L) (hc : c ≤ 1) (he : e ≤ 1) (hb : b ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [10,9,4,4+9*c,6+e+9*b]) : False := by
  have hfour := congrArg (fun p : List Nat => p.take 4) hp
  change wordPrefix (columnSum d L) 4 = [10,9,4,4+9*c] at hfour
  have hL6 := ten_nine_four_width (columnSum d L) L c
    (canonical_admissible _ _ _ hd) (by omega) hc hfour
  obtain ⟨f,K,v,w,hf,hKeq,_hwidth,_hcols,_ho,hsource,hcase⟩ :=
    actual_ten_nine_four_fifth_transport t L c e b d ht hL hc he hb hd hp
  exact actual_nine_nine_fourteen_cases_impossible
    (t-1) K v w f (by omega) (by omega) hcase hf hsource

#print axioms ten_nine_four_fifth_growing_sources
#print axioms ten_nine_four_fifth_forward_shape
#print axioms actual_ten_nine_four_fifth_transport
#print axioms actual_ten_nine_four_fifth_impossible

end Actual196BSecondNongrowingRootOneLowTenNineFifthObstruction
