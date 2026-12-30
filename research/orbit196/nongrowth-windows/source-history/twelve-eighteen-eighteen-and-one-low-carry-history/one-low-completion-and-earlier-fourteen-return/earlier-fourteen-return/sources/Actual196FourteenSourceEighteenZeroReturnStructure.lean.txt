import P196.Actual196FourteenSourceEighteenZeroRestriction
import P196.Actual196FourteenSourceNineReturnSlice08

/-!
Bounded native preparation of the unchanged actual width-minus-two Return.
All declarations are exact original925ea source slices except recorded scalar proof refinements.
Original private utilities have visibility-only changes for cross-file reuse.
All original public statements and SAME actual witnesses are retained.
Native official replay and endpoint audit remain separate.
-/
namespace Actual196FourteenSourceEighteenZeroReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem nongrowing_uncons
    {v x y : Nat} {p s : List Nat}
    (h : NoOverflow (v :: p) s x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry a z = y ∧
      v = lowDigit a x + lowDigit a z ∧
      NoOverflow p r (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

theorem overflow_uncons
    {v prev x y : Nat} {p s : List Nat}
    (h : OverflowTail (v :: p) s prev x y) :
    ∃ a z r, s = a :: r ∧ a < 19 ∧ z < 2 ∧
      SevenColumn.carry prev z = y ∧
      v = lowDigit a x + lowDigit prev z ∧
      OverflowTail p r a (SevenColumn.carry a x) z := by
  cases h with
  | cons ha hz hy hv tail => exact ⟨_,_,_,rfl,ha,hz,hy,hv,tail⟩

theorem nongrowing_prefix
    (q : Nat → Nat) (K n : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : n ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) n = p) :
    NoOverflow p (wordPrefix q n) 0 0 := by
  have h := actual_noOverflow q K 0 n ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) n) (wordPrefix q n) 0 0 at h
  rw [hp] at h
  exact h

theorem short_forward_nongrowing
    (v : Nat) (p : List Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : p.length+1 ≤ K)
    (hp : wordPrefix (nextColumns q K) (p.length+1) = v :: p) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 p.length ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 p.length)
      (segment q 1 p.length) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun s : List Nat => s.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = v+9 := by
      simpa only [overflowFirst,if_pos hv9] using heq.symm
    have hlow : SevenColumn.carry (v+9) 0 = 1 := by
      simp only [SevenColumn.carry]
      omega
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 p.length = p at hrest
    rw [hrest,hzero,hlow] at htail
    exact False.elim (hdead _ htail)

theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4 = [q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

theorem image_four
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 4 = wordPrefix (columnSum d L) 4 := by
  rw [prefix_four,prefix_four,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega),hcols 3 (by omega)]

theorem forward_head_gt_ten_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hhead : 10 < nextColumns q K 0) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    simp only [SevenColumn.lowDigit] at houter
    omega

theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

theorem overflow_two_view
    (v w prev : Nat) (s : List Nat)
    (h : OverflowTail [v,w] s prev 1 1) :
    ∃ A B z u n, s = [A,B] ∧ A < 19 ∧ B < 19 ∧
      z < 2 ∧ u < 2 ∧ n < 2 ∧
      SevenColumn.carry prev z = 1 ∧
      v = lowDigit A 1 + lowDigit prev z ∧
      SevenColumn.carry A u = z ∧
      w = lowDigit B (SevenColumn.carry A 1) + lowDigit A u ∧
      SevenColumn.carry B n = u := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,u,_s2,hs1,hB,hu,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨n,hn,hy2⟩ := tail1.outer_carry
  cases tail1
  exact ⟨A,B,z,u,n,by rw [hs0,hs1],hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩

theorem growing_four_frame
    (v a b c : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [v,a,b,c]) :
    q 0 = v+9 ∧
      OverflowTail [a,b,c] (segment q 1 3) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = v at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := hhead.symm.trans hout
  have hq0 : q 0 < 19 := by
    have hh := ha.2.2.1 0 ha.1
    omega
  obtain ⟨z,hz,hy⟩ := htail.outer_carry
  obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
  have hzero : q 0 = v+9 := by
    simpa only [overflowFirst,if_pos hv9] using heq.symm
  have hport : SevenColumn.carry (v+9) 0 = 1 := by
    simp only [SevenColumn.carry]
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩

theorem nongrowing_four_view
    (u v w x : Nat) (s : List Nat) (h : NoOverflow [u,v,w,x] s 0 0) :
    ∃ A B C D p q r z, s = [A,B,C,D] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ D < 19 ∧ p < 2 ∧ q < 2 ∧ r < 2 ∧ z < 2 ∧
      SevenColumn.carry A p = 0 ∧ u = lowDigit A 0 + lowDigit A p ∧
      SevenColumn.carry B q = p ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B q ∧
      SevenColumn.carry C r = q ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) + lowDigit C r ∧
      SevenColumn.carry D z = r ∧
      x = lowDigit D (SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 0))) +
        lowDigit D z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  exact ⟨A,B,C,D,p,q,r,z,by rw [hs0,hs1,hs2,hs3],
    hA,hB,hC,hD,hp,hq,hr,hz,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩

theorem overflow_three_view
    (u v w prev : Nat) (s : List Nat)
    (h : OverflowTail [u,v,w] s prev 1 1) :
    ∃ A B C p q r n, s = [A,B,C] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ p < 2 ∧ q < 2 ∧ r < 2 ∧ n < 2 ∧
      SevenColumn.carry prev p = 1 ∧
      u = lowDigit A 1 + lowDigit prev p ∧
      SevenColumn.carry A q = p ∧
      v = lowDigit B (SevenColumn.carry A 1) + lowDigit A q ∧
      SevenColumn.carry B r = q ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 1)) + lowDigit B r ∧
      SevenColumn.carry C n = r := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  cases tail2
  exact ⟨A,B,C,p,q,r,n,by rw [hs0,hs1,hs2],
    hA,hB,hC,hp,hq,hr,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3⟩

theorem actual_nongrowing_four_relation
    (t L u v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [u,v,w,x])
    (hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [u,v,w,x] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w,x] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    nongrowing_prefix q K 4 [u,v,w,x] ha hK ho hip⟩

def SameNongrowingFourStep
    (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 4 = p ∧
    wordPrefix (columnSum e K) 4 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 4) 0 0

end Actual196FourteenSourceEighteenZeroReturn
