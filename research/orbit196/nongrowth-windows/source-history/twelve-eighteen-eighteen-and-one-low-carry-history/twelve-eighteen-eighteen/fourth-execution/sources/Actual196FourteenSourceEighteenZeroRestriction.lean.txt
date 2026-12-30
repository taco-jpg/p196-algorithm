import P196.Actual196FourteenSourceEighteenRestriction

/-!
A local restriction on the same actual c=0 Eighteen growing ancestor.
Twelve structural utility declarations are exact attributed copies from the
reviewed Eighteen sources and the existing AZero exclusion. The three-column
growing frame is a literal arity adaptation of the four-column frame.
The private head-one large-second obstruction reuses the accepted head-one
growing theorem through its two-column carry calculation; it is not claimed
as a new discovery. No R26 or other pending ancestry source is imported.
All original source rows and reverse ports remain in the history refiners.
This candidate is source-only until independent review and strict compilation.
-/
namespace Actual196FourteenSourceEighteenZeroRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem nongrowing_prefix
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

private theorem short_forward_nongrowing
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

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2 = [q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_two
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 2 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 2 = wordPrefix (columnSum d L) 2 := by
  rw [prefix_two,prefix_two,hcols 0 (by omega),hcols 1 (by omega)]

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (hL : 3 ≤ L)
    (hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i) :
    wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
  rw [prefix_three,prefix_three,hcols 0 (by omega),hcols 1 (by omega),
    hcols 2 (by omega)]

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

private theorem forward_head_gt_ten_nongrowing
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

private theorem actual_width_four_positive
    (t L : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L = W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ he)
  rw [← hW] at hu
  omega

private theorem growing_three_frame
    (v a b : Nat) (hv1 : 1 ≤ v) (hv9 : v ≤ 9)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 3 = [v,a,b]) :
    q 0 = v+9 ∧
      OverflowTail [a,b] (segment q 1 2) (v+9) 1 1 := by
  have htail := actual_overflowTail q K 1 2 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 2) (segment q 1 2)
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
  change segment (nextColumns q K) 1 2 = [a,b] at hrest
  rw [hrest,hzero,hport] at htail
  exact ⟨hzero,htail⟩


private theorem nongrowing_three_view
    (u v w : Nat) (s : List Nat) (h : NoOverflow [u,v,w] s 0 0) :
    ∃ A B C x y z, s = [A,B,C] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ x < 2 ∧ y < 2 ∧ z < 2 ∧
      SevenColumn.carry A x = 0 ∧ u = lowDigit A 0 + lowDigit A x ∧
      SevenColumn.carry B y = x ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B y ∧
      SevenColumn.carry C z = y ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) +
        lowDigit C z := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨A,B,C,x,y,z,by rw [hs0,hs1,hs2],hA,hB,hC,hx,hy,hz,
    hy0,hv0,hy1,hv1,hy2,hv2⟩

private theorem overflow_two_view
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

private theorem actual_nongrowing_three
    (t L u v w A B C : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0)
    (hsource : ∀ s, NoOverflow [u,v,w] s 0 0 → s = [A,B,C]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [A,B,C] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource _ hno⟩

private theorem twelve_head_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (_hK : 3 ≤ K)
    (hp : wordPrefix (nextColumns q K) 3 = [12,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 12 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem actual_one_large_width_four_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2 = [1,v]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_two q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail [v] s 10 1 1 → False := by
    intro s h
    obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_hrest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at heq
    omega
  have hz := short_forward_nongrowing 1 [v] (by decide) (by decide)
    hdead q K ha (by change 2 ≤ K; omega) hip
  omega

private theorem three_two_nongrowing_first
    (v : Nat) (s : List Nat) (h : NoOverflow [3,2,v] s 0 0) :
    ∃ C, s = [1,11,C] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 3 2 v s h
  have hfirst : A = 1 ∧ B = 11 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1
    omega
  exact ⟨C,by simpa only [hfirst.1,hfirst.2] using hs⟩

private theorem actual_three_two_growing_predecessor
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,2,v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  refine ⟨e,K,he,hwidth,hcols,?_⟩
  change DecimalDigits.carry q K = 1
  by_cases ho : DecimalDigits.carry q K = 0
  · have hKL : K = L := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 3 [3,2,v] ha (by omega) ho hip
    obtain ⟨C,hs⟩ := three_two_nongrowing_first v _ hno
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
    change q 0 = 1 at h0
    change q 1 = 11 at h1
    have hpair : wordPrefix q 2 = [1,11] := by rw [prefix_two,h0,h1]
    exact False.elim (actual_one_large_width_four_impossible
      (t-1) K 11 e (by omega) (by decide) he hpair)
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    omega

private theorem three_two_growing_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [2,v] s 12 1 1) :
    9 ≤ v := by
  obtain ⟨A,B,z,u,n,_hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 2 v 12 s h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2
  omega

theorem actual_three_two_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : v < 9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,2,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_two_growing_predecessor t L v d hL hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail [2,v] s 12 1 1 → False := by
    intro s h
    have := three_two_growing_lower v s h
    omega
  have hz := short_forward_nongrowing 3 [2,v] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  omega
private theorem six_four_source
    (b : Nat) (hb : b < 2) (s : List Nat) (h : NoOverflow [6,4,11+b] s 0 0) :
    s = [3,2,5+b] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (6) (4) (11+b) s h
  have heq : A = 3 ∧ B = 2 ∧ C = 5+b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs

private theorem twelve_nine_source
    (b : Nat) (hb : b < 2) (s : List Nat) (h : NoOverflow [12,9,2+2*b] s 0 0) :
    s = [6,4,11+b] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (12) (9) (2+2*b) s h
  have heq : A = 6 ∧ B = 4 ∧ C = 11+b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs

private theorem six_five_source
    (b : Nat) (_hb : b < 2) (s : List Nat) (h : NoOverflow [6,5,4+4*b] s 0 0) :
    s = [3,2,12+2*b] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (6) (5) (4+4*b) s h
  have heq : A = 3 ∧ B = 2 ∧ C = 12+2*b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs

private theorem twelve_ten_source
    (b : Nat) (hb : b < 2) (s : List Nat) (h : NoOverflow [12,10,8+9*b] s 0 0) :
    s = [6,5,4+4*b] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (12) (10) (8+9*b) s h
  have hfirst : A = 6 ∧ B = 5 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1
    omega
  have hthird : C = 4+4*b := by
    rw [hfirst.1,hfirst.2.1] at hv2
    rw [hfirst.2.2] at hy2
    change (C+z)/10 = 0 at hy2
    have hcz : C+z < 10 := by omega
    have hC10 : C < 10 := by omega
    change 8+9*b = C%10+(C+z)%10 at hv2
    rw [Nat.mod_eq_of_lt hC10,Nat.mod_eq_of_lt hcz] at hv2
    omega
  simpa only [hfirst.1,hfirst.2.1,hthird] using hs

private theorem twelve_one_eight_source
    (s : List Nat) (h : NoOverflow [12,1,8] s 0 0) :
    s = [6,0,14] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (12) (1) (8) s h
  have heq : A = 6 ∧ B = 0 ∧ C = 14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs

private theorem six_zero_fourteen_source
    (s : List Nat) (h : NoOverflow [6,0,14] s 0 0) :
    s = [3,0,7] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (6) (0) (14) s h
  have heq : A = 3 ∧ B = 0 ∧ C = 7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs

private theorem three_zero_seven_source
    (s : List Nat) (h : NoOverflow [3,0,7] s 0 0) :
    s = [1,10,3] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view (3) (0) (7) s h
  have heq : A = 1 ∧ B = 10 ∧ C = 3 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2 hv2
    omega
  simpa only [heq.1,heq.2.1,heq.2.2] using hs


private theorem small_second_growing_impossible
    (A v w : Nat) (s : List Nat) (hA : 10 ≤ A) (hA18 : A ≤ 18)
    (hv : v+10 < A) (h : OverflowTail [v,w] s A 1 1) : False := by
  obtain ⟨B,z,_tail,_hs,_hB,hz,_hy,heq,_hrest⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at heq
  omega

private theorem six_five_growing_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [5,v] s 15 1 1) :
    9 ≤ v := by
  obtain ⟨A,B,z,u,n,_hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 5 v 15 s h
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2
  omega

private theorem three_two_twelve_growing_source
    (b : Nat) (hb : b < 2) (s : List Nat)
    (h : OverflowTail [2,12+2*b] s 12 1 1) : s = [9,2+2*b] := by
  obtain ⟨A,B,z,u,n,hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 2 (12+2*b) 12 s h
  have heq : A = 9 ∧ B = 2+2*b := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0 hy1 hv1 hy2
    omega
  simpa only [heq.1,heq.2] using hs

theorem actual_six_four_middle_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,4,11+b]) : False := by
  have hdead : ∀ s, OverflowTail [4,11+b] s 15 1 1 → False := by
    intro s h
    exact small_second_growing_impossible 15 4 (11+b) s
      (by decide) (by decide) (by decide) h
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [4,11+b] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 4 (11+b) 3 2 (5+b) d hL hd hp
      hmode (six_four_source b hb)
  exact actual_three_two_small_impossible (t-1) K (5+b) e
    (by omega) (by omega) he hs

theorem actual_twelve_nine_even_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,9,2+2*b]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 9 (2+2*b) 6 4 (11+b) d hL hd hp
      (twelve_head_nongrowing 9 (2+2*b)) (twelve_nine_source b hb)
  exact actual_six_four_middle_impossible (t-1) K b e (by omega) hb he hs

theorem actual_three_two_twelve_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,2,12+2*b]) : False := by
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_three_two_growing_predecessor t L (12+2*b) d (by omega) hd hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  obtain ⟨hq0,htail⟩ := growing_three_frame 3 2 (12+2*b)
    (by decide) (by decide) q K ha (by omega) ho hip
  have hs := three_two_twelve_growing_source b hb _ htail
  have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change q 1 = 9 at h1
  change q 2 = 2+2*b at h2
  have hsource : wordPrefix q 3 = [12,9,2+2*b] := by
    rw [prefix_three,hq0,h1,h2]
  exact actual_twelve_nine_even_impossible (t-1) K b e (by omega) hb he hsource

theorem actual_six_five_middle_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,5,4+4*b]) : False := by
  have hdead : ∀ s, OverflowTail [5,4+4*b] s 15 1 1 → False := by
    intro s h
    have := six_five_growing_lower (4+4*b) s h
    omega
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [5,4+4*b] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 5 (4+4*b) 3 2 (12+2*b) d (by omega) hd hp
      hmode (six_five_source b hb)
  exact actual_three_two_twelve_impossible (t-1) K b e (by omega) hb he hs

theorem actual_twelve_ten_middle_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,10,8+9*b]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 10 (8+9*b) 6 5 (4+4*b) d (by omega) hd hp
      (twelve_head_nongrowing 10 (8+9*b)) (twelve_ten_source b hb)
  exact actual_six_five_middle_impossible (t-1) K b e (by omega) hb he hs

private theorem one_ten_growing_lower
    (v : Nat) (s : List Nat) (h : OverflowTail [10,v] s 10 1 1) :
    8 ≤ v := by
  obtain ⟨A,B,z,u,n,_hs,hA,hB,hz,hu,hn,hy0,hv0,hy1,hv1,hy2⟩ :=
    overflow_two_view 10 v 10 s h
  have hz1 : z = 1 := by
    by_cases hz0 : z = 0
    · rw [hz0] at hv0
      simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] at hv0
      omega
    · omega
  have hA18 : A = 18 := by
    rw [hz1] at hv0 hy1
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.reduceAdd,Nat.reduceMod] at hv0 hy1
    omega
  rw [hA18] at hv1
  have hrem : lowDigit 18 u = 8+u := by
    simp only [SevenColumn.lowDigit]
    omega
  rw [hrem] at hv1
  omega

theorem actual_one_ten_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : v < 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,10,v]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hdead : ∀ s, OverflowTail [10,v] s 10 1 1 → False := by
    intro s h
    have := one_ten_growing_lower v s h
    omega
  have hz := short_forward_nongrowing 1 [10,v] (by decide) (by decide)
    hdead q K ha (by change 3 ≤ K; omega) hip
  omega

theorem actual_three_zero_seven_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,0,7]) : False := by
  have hdead : ∀ s, OverflowTail [0,7] s 12 1 1 → False := by
    intro s h
    exact small_second_growing_impossible 12 0 7 s
      (by decide) (by decide) (by decide) h
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 3 [0,7] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 3 0 7 1 10 3 d hL hd hp hmode three_zero_seven_source
  exact actual_one_ten_small_impossible (t-1) K 3 e (by omega) (by decide) he hs

theorem actual_six_zero_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,0,14]) : False := by
  have hdead : ∀ s, OverflowTail [0,14] s 15 1 1 → False := by
    intro s h
    exact small_second_growing_impossible 15 0 14 s
      (by decide) (by decide) (by decide) h
  have hmode := fun q K ha hK hip =>
    short_forward_nongrowing 6 [0,14] (by decide) (by decide)
      hdead q K ha (by change 3 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 6 0 14 3 0 7 d hL hd hp hmode six_zero_fourteen_source
  exact actual_three_zero_seven_impossible (t-1) K e (by omega) he hs

theorem actual_twelve_one_eight_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [12,1,8]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hs⟩ :=
    actual_nongrowing_three t L 12 1 8 6 0 14 d hL hd hp
      (twelve_head_nongrowing 1 8) twelve_one_eight_source
  exact actual_six_zero_fourteen_impossible (t-1) K e (by omega) he hs

theorem actual_twelve_middle_bits
    (t K a b u : Nat) (d : Nat → Nat) (hK : 4 ≤ K)
    (ha : a < 2) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d K)
    (hp : wordPrefix (columnSum d K) 4 = [12,1+9*a,8+9*b,u]) :
    a = 0 ∧ b = 1 := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  change columnSum d K 0 = 12 at h0
  change columnSum d K 1 = 1+9*a at h1
  change columnSum d K 2 = 8+9*b at h2
  have hp3 : wordPrefix (columnSum d K) 3 = [12,1+9*a,8+9*b] := by
    rw [prefix_three,h0,h1,h2]
  have ha0 : a = 0 := by
    by_cases hzero : a = 0
    · exact hzero
    · have ha1 : a = 1 := by omega
      have hK5 : 5 ≤ K := by
        by_cases hwide : 5 ≤ K
        · exact hwide
        · have hind : K-1-1 = 2 := by omega
          have hsym := columnSum_symmetric d K 1 (by omega)
          rw [hind,h1,h2,ha1] at hsym
          omega
      exact False.elim (actual_twelve_ten_middle_impossible t K b d hK5 hb hd
        (by simpa only [ha1,Nat.reduceMul,Nat.reduceAdd] using hp3))
  have hb1 : b = 1 := by
    by_cases hone : b = 1
    · exact hone
    · have hb0 : b = 0 := by omega
      exact False.elim (actual_twelve_one_eight_impossible t K d hK hd
        (by simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hp3))
  exact ⟨ha0,hb1⟩

theorem twelve_one_seventeen_width
    (K r z : Nat) (q : Nat → Nat) (hK : 4 ≤ K)
    (hr : r < 2) (hz : z < 2) (ha : Admissible K q)
    (hp : wordPrefix q 4 = [12,1,17,2+r+9*z]) :
    7 ≤ K ∧ (K = 7 → r = z) := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 1 at h1
  change q 2 = 17 at h2
  change q 3 = 2+r+9*z at h3
  have hK7 : 7 ≤ K := by
    by_cases hwide : 7 ≤ K
    · exact hwide
    · have casesK : K = 4 ∨ K = 5 ∨ K = 6 := by omega
      rcases casesK with h4 | h5 | h6
      · have hi : K-1-1 = 2 := by omega
        have hs := ha.2.2.2.1 1 (by omega)
        rw [hi,h1,h2] at hs
        omega
      · have hi : K-1-1 = 3 := by omega
        have hs := ha.2.2.2.1 1 (by omega)
        rw [hi,h1,h3] at hs
        omega
      · have hi : K-1-2 = 3 := by omega
        have hs := ha.2.2.2.1 2 (by omega)
        rw [hi,h2,h3] at hs
        omega
  refine ⟨hK7,?_⟩
  intro h7
  have heven := ha.2.2.2.2 3 (by omega) (by omega)
  rw [h3] at heven
  omega

def ThreeFourNineZeroBitHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ a b z n, ThreeFourNineGrowingPorts (columnSum e K) K r 0 a b z n ∧
      a = 0 ∧ b = 1 ∧ 7 ≤ K ∧ (K = 7 → r = z)

theorem refine_three_four_nine_zero_bits
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (history : ThreeFourNineGrowingHistory t L r 0 d) :
    ThreeFourNineZeroBitHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports⟩ := history
  have hportsKeep := hports
  obtain ⟨ha,hb,hz,_hn,_ho,_hl1,_hl2,_hl3,_hl4,_hu1,_hu2,_hu3,_hu4,hprefix⟩ := hports
  have hprefix' : wordPrefix (columnSum e K) 4 = [12,1+9*a,8+9*b,2+r+9*z] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hprefix
  obtain ⟨ha0,hb1⟩ := actual_twelve_middle_bits (t-1) K a b (2+r+9*z) e
    (by omega) ha hb he hprefix'
  have hs : wordPrefix (columnSum e K) 4 = [12,1,17,2+r+9*z] := by
    simpa only [ha0,hb1,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd] using hprefix'
  obtain ⟨hK7,hmid⟩ := twelve_one_seventeen_width K r z (columnSum e K)
    (by omega) hr hz (canonical_admissible _ _ _ he) hs
  exact ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hportsKeep,ha0,hb1,hK7,hmid⟩

theorem three_four_nine_zero_bits_preserve_growing_history
    (t L r : Nat) (d : Nat → Nat)
    (history : ThreeFourNineZeroBitHistory t L r d) :
    ThreeFourNineGrowingHistory t L r 0 d := by
  obtain ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports,_ha0,_hb1,_hK,_hmid⟩ := history
  exact ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports⟩

def TwelveEighteenZeroBitHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  8 ≤ L ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 0 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H = K ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      SixNineNineNongrowingPorts (columnSum f H) H (1+r) 0 ∧
      wordPrefix (columnSum f H) 4 = [3,4,9,10+r] ∧
      ThreeFourNineZeroBitHistory ((t-1)-1) H r f

theorem refine_twelve_eighteen_zero_bits
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (history : TwelveEighteenZeroThreeStepHistory t L r d) :
    TwelveEighteenZeroBitHistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,hthird⟩ := history
  have hnew := refine_three_four_nine_zero_bits ((t-1)-1) H r f (by omega) hr hthird
  have hL8 : 8 ≤ L := by
    obtain ⟨g,J,_hg,hJH,_hw3,_hcols3,a,b,z,n,_hgports,_ha,_hb,hJ7,_hmid⟩ := hnew
    omega
  exact ⟨hL8,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,hnew⟩

theorem twelve_eighteen_zero_bits_preserve_three_step_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenZeroBitHistory t L r d) :
    TwelveEighteenZeroThreeStepHistory t L r d := by
  obtain ⟨_hL,e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,hthird⟩ := history
  exact ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hHK,hw2,hcols2,hfports,hs,
    three_four_nine_zero_bits_preserve_growing_history ((t-1)-1) H r f hthird⟩

theorem actual_twelve_eighteen_zero_bit_history
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r]) :
    TwelveEighteenZeroBitHistory t L r d := by
  exact refine_twelve_eighteen_zero_bits t L r d hL hr
    (actual_twelve_eighteen_zero_three_step_history t L r d hL hr hd hp)

#print axioms actual_three_two_small_impossible
#print axioms actual_six_four_middle_impossible
#print axioms actual_twelve_nine_even_impossible
#print axioms actual_three_two_twelve_impossible
#print axioms actual_six_five_middle_impossible
#print axioms actual_twelve_ten_middle_impossible
#print axioms actual_one_ten_small_impossible
#print axioms actual_three_zero_seven_impossible
#print axioms actual_six_zero_fourteen_impossible
#print axioms actual_twelve_one_eight_impossible
#print axioms actual_twelve_middle_bits
#print axioms twelve_one_seventeen_width
#print axioms refine_three_four_nine_zero_bits
#print axioms three_four_nine_zero_bits_preserve_growing_history
#print axioms refine_twelve_eighteen_zero_bits
#print axioms twelve_eighteen_zero_bits_preserve_three_step_history
#print axioms actual_twelve_eighteen_zero_bit_history

end Actual196FourteenSourceEighteenZeroRestriction
