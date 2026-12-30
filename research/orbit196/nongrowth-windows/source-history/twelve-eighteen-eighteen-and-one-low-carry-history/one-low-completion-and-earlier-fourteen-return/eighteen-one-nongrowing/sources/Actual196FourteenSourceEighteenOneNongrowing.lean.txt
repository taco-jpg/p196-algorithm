import P196.Actual196FourteenSourceEighteenZeroRestriction

/-!
The c=1 nongrowing second-predecessor branch reaches the same one-ten-nine
family as the c=0 branch, with all canonical witnesses and full forward maps.
This does not eliminate the separate growing second-predecessor branch.
The initial private structural utilities are attributed exact declaration
copies from the existing ZeroReturn preparation; they are not new results.
Exact source spans are recorded in one-nongrowing-attribution.json.
-/
namespace Actual196FourteenSourceEighteenOneNongrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceEighteenZeroRestriction
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction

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

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

private theorem nongrowing_four_view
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

private theorem actual_nongrowing_four_relation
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

private theorem mode_twelve_four
    (v w x : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (_hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [12,v,w,x]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 12 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem mode_small_zero_four
    (v w x : Nat) (hv : v = 3 ∨ v = 6)
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [v,0,w,x]) :
    DecimalDigits.carry q K = 0 := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  change nextColumns q K 0 = v at h0
  change nextColumns q K 1 = 0 at h1
  have hp2 : wordPrefix (nextColumns q K) 2 = [v,0] := by rw [prefix_two,h0,h1]
  have hdead : ∀ s, OverflowTail [0] s (v+9) 1 1 → False := by
    intro s h
    obtain ⟨A,z,_tail,_hs,_hA,hz,_hy,heq,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at heq
    rcases hv with h3 | h6 <;> omega
  exact short_forward_nongrowing v [0] (by rcases hv with h3 | h6 <;> omega)
    (by rcases hv with h3 | h6 <;> omega) hdead q K ha
    (by change 2 ≤ K; omega) hp2

/-- The c=1 predecessor has the same minimum width as the c=0 predecessor. -/
theorem twelve_one_seventeen_one_width
    (K r z : Nat) (q : Nat → Nat) (hK : 4 ≤ K)
    (hr : r < 2) (hz : z < 2) (ha : Admissible K q)
    (hp : wordPrefix q 4 = [12,1,17,4+r+9*z]) :
    7 ≤ K ∧ (K = 7 → r = z) := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 1 at h1
  change q 2 = 17 at h2
  change q 3 = 4+r+9*z at h3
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

theorem twelve_one_seventeen_one_source
    (r z : Nat) (hr : r < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [12,1,17,4+r+9*z] s 0 0) :
    s = [6,0,18,11+(1+r+9*z)/2] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 12 1 17 (4+r+9*z) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 12 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA6 : A = 6 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA6 with rfl
  rcases hp0 with rfl
  change 1 = lowDigit B 0 + lowDigit B q at hv1
  obtain ⟨heqB,hportB,_hlowB⟩ := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hB0 : B = 0 := by simpa using heqB
  have hq1 : q = 1 := by simpa using hportB
  rcases hB0 with rfl
  rcases hq1 with rfl
  change 17 = lowDigit C 0 + lowDigit C j at hv2
  obtain ⟨heqC,hportC,_hlowC⟩ := nongrowing_inverse_unique 17 C 0 1 j
    (by decide) (by decide) (by decide) hC (by decide) hj hy2 hv2
  have hC18 : C = 18 := by simpa using heqC
  have hj1 : j = 1 := by simpa using hportC
  rcases hC18 with rfl
  rcases hj1 with rfl
  change 4+r+9*z = lowDigit D 1 + lowDigit D n at hv3
  have hne : 4+r+9*z ≠ 9 := by
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl <;> omega
  obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (4+r+9*z) D 1 1 n
    (by omega) (by omega) hne hD (by decide) hn hy3 hv3
  have hDformula : D = 11+(1+r+9*z)/2 := by omega
  simpa only [hDformula] using hs

theorem six_zero_eighteen_one_source
    (r z : Nat) (hr : r < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [6,0,18,11+(1+r+9*z)/2] s 0 0) :
    s = [3,0,9,(11+(1+r+9*z)/2)/2] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 6 0 18 (11+(1+r+9*z)/2) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 6 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA3 : A = 3 := by simpa using heqA
  have hp0 : p = 0 := by simpa using hportA
  rcases hA3 with rfl
  rcases hp0 with rfl
  change 0 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : B = 0 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB0,hq0⟩ := hBports
  rcases hB0 with rfl
  rcases hq0 with rfl
  change 18 = lowDigit C 0 + lowDigit C j at hv2
  have hCports : C = 9 ∧ j = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hC9,hj0⟩ := hCports
  rcases hC9 with rfl
  rcases hj0 with rfl
  change 11+(1+r+9*z)/2 = lowDigit D 0 + lowDigit D n at hv3
  obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique (11+(1+r+9*z)/2) D 0 0 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have hDformula : D = (11+(1+r+9*z)/2)/2 := by simpa using heqD
  simpa only [hDformula] using hs

theorem three_zero_nine_one_source
    (r z : Nat) (hr : r < 2) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [3,0,9,(11+(1+r+9*z)/2)/2] s 0 0) :
    ∃ b D, (b = 4 ∨ b = 9) ∧ s = [1,10,b,D] ∧ (b = 9 → D = 2+z) := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 3 0 9 ((11+(1+r+9*z)/2)/2) s h
  obtain ⟨heqA,hportA,_hlowA⟩ := nongrowing_inverse_unique 3 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA1 : A = 1 := by simpa using heqA
  have hp1 : p = 1 := by simpa using hportA
  rcases hA1 with rfl
  rcases hp1 with rfl
  change 0 = lowDigit B 0 + lowDigit B q at hv1
  have hBports : B = 10 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB10,hq0⟩ := hBports
  rcases hB10 with rfl
  rcases hq0 with rfl
  change 9 = lowDigit C 1 + lowDigit C j at hv2
  have hCports : (C = 4 ∨ C = 9) ∧ j = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hCcases,hj0⟩ := hCports
  rcases hj0 with rfl
  have hfinal : C = 9 → D = 2+z := by
    intro hC9
    rw [hC9] at hv3
    change (11+(1+r+9*z)/2)/2 = lowDigit D 1 + lowDigit D n at hv3
    obtain ⟨heqD,_hportD,_hlowD⟩ := nongrowing_inverse_unique ((11+(1+r+9*z)/2)/2) D 1 0 n
      (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
    have hr01 : r = 0 ∨ r = 1 := by omega
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hr01 with rfl | rfl <;> rcases hz01 with rfl | rfl
    all_goals simpa using heqD
  exact ⟨C,D,hCcases,hs,hfinal⟩

def OneNongrowingToOneTenHistory
    (t L r z : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K
      [12,1,17,4+r+9*z] [6,0,18,11+(1+r+9*z)/2] ∧
    ∃ f H, SameNongrowingFourStep (t-1) K e f H
        [6,0,18,11+(1+r+9*z)/2] [3,0,9,(11+(1+r+9*z)/2)/2] ∧
      ∃ g J, SameNongrowingFourStep ((t-1)-1) H f g J
        [3,0,9,(11+(1+r+9*z)/2)/2] [1,10,9,2+z]

/-- Three genuine nongrowing predecessors reach the already studied one-ten family. -/
theorem actual_twelve_one_seventeen_one_to_one_ten
    (t L r z : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hr : r < 2) (hz : z < 2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,1,17,4+r+9*z]) :
    OneNongrowingToOneTenHistory t L r z d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 12 1 17 (4+r+9*z) d (by omega) hd hp
      (mode_twelve_four 1 17 (4+r+9*z))
  have hs := twelve_one_seventeen_one_source r z hr hz _ hno
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 6 0 18 (11+(1+r+9*z)/2) e
      (by omega) he hs
      (mode_small_zero_four 6 18 (11+(1+r+9*z)/2) (Or.inr rfl))
  have hs2 := six_zero_eighteen_one_source r z hr hz _ hno2
  obtain ⟨g,J,hg,hJH,hw3,hcols3,ho3,hno3⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) H 3 0 9 ((11+(1+r+9*z)/2)/2) f
      (by omega) hf hs2
      (mode_small_zero_four 3 9 ((11+(1+r+9*z)/2)/2) (Or.inl rfl))
  obtain ⟨b,D,hb,hs3,hD⟩ := three_zero_nine_one_source r z hr hz _ hno3
  have hb9 : b = 9 := by
    rcases hb with hb4 | hb9
    · have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs3
      have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs3
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hs3
      change columnSum g J 0 = 1 at h0
      change columnSum g J 1 = 10 at h1
      change columnSum g J 2 = b at h2
      have hsmall : wordPrefix (columnSum g J) 3 = [1,10,4] := by
        rw [prefix_three,h0,h1,h2,hb4]
      exact False.elim (actual_one_ten_small_impossible (((t-1)-1)-1) J 4 g
        (by omega) (by decide) hg hsmall)
    · exact hb9
  have hs3' : wordPrefix (columnSum g J) 4 = [1,10,9,2+z] := by
    simpa only [hb9,hD hb9] using hs3
  exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,
    f,H,⟨hf,hHK,hw2,hcols2,ho2,hs,hs2,hno2⟩,
    g,J,⟨hg,hJH,hw3,hcols3,ho3,hs2,hs3',hno3⟩⟩

def ThreeFourNineOnePrehistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    ∃ a b z n, ThreeFourNineGrowingPorts (columnSum e K) K r 1 a b z n ∧
      a = 0 ∧ b = 1 ∧ 7 ≤ K ∧ (K = 7 → r = z) ∧
      OneNongrowingToOneTenHistory (t-1) K r z e

theorem refine_three_four_nine_one_prehistory
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (history : ThreeFourNineGrowingHistory t L r 1 d) :
    ThreeFourNineOnePrehistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports⟩ := history
  have hportsKeep := hports
  obtain ⟨ha,hb,hz,_hn,_ho,_hl1,_hl2,_hl3,_hl4,_hu1,_hu2,_hu3,_hu4,hprefix⟩ := hports
  obtain ⟨ha0,hb1⟩ := actual_twelve_middle_bits (t-1) K a b (2+r+2*1+9*z) e
    (by omega) ha hb he hprefix
  have hs : wordPrefix (columnSum e K) 4 = [12,1,17,4+r+9*z] := by
    simpa only [ha0,hb1,Nat.mul_zero,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hprefix
  obtain ⟨hK7,hmid⟩ := twelve_one_seventeen_one_width K r z (columnSum e K)
    (by omega) hr hz (canonical_admissible _ _ _ he) hs
  have hnext := actual_twelve_one_seventeen_one_to_one_ten (t-1) K r z e hK7 hr hz he hs
  exact ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hportsKeep,ha0,hb1,hK7,hmid,hnext⟩

theorem three_four_nine_one_prehistory_preserves_growing_history
    (t L r : Nat) (d : Nat → Nat)
    (history : ThreeFourNineOnePrehistory t L r d) :
    ThreeFourNineGrowingHistory t L r 1 d := by
  obtain ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports,_ha0,_hb1,_hK,_hmid,_hnext⟩ := history
  exact ⟨e,K,he,hKL,hw,hcols,a,b,z,n,hports⟩

theorem three_four_nine_one_prehistory_endpoint
    (t L r : Nat) (d : Nat → Nat)
    (history : ThreeFourNineOnePrehistory t L r d) :
    ∃ e K z, Canonical (orbit 196 (t-4)) e K ∧ K+1 = L ∧ 7 ≤ K ∧
      t-4 < t ∧ z < 2 ∧ wordPrefix (columnSum e K) 4 = [1,10,9,2+z] := by
  obtain ⟨e,K,_he,hKL,_hw,_hcols,_a,_b,z,_n,hports,_ha0,_hb1,hK,_hmid,hnext⟩ := history
  have hz := hports.2.2.1
  obtain ⟨f,H,hstep1,g,J,hstep2,q,Q,hstep3⟩ := hnext
  obtain ⟨_hf,hHK,_hw1,_hcols1,_ho1,_hout1,_hs1,_hno1⟩ := hstep1
  obtain ⟨_hg,hJH,_hw2,_hcols2,_ho2,_hout2,_hs2,_hno2⟩ := hstep2
  obtain ⟨hq,hQJ,_hw3,_hcols3,_ho3,_hout3,hs3,_hno3⟩ := hstep3
  have ht : (((t-1)-1)-1)-1 = t-4 := by omega
  have hq' : Canonical (orbit 196 (t-4)) q Q := by simpa only [ht] using hq
  have hpositive := actual_width_four_positive (t-4) Q q (by omega) hq'
  exact ⟨q,Q,z,hq',by omega,by omega,by omega,hz,hs3⟩

def TwelveEighteenOnePrehistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r 1 ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      ((H = K ∧ SixNineNineNongrowingPorts (columnSum f H) H (1+r+4*1) 0 ∧
        ThreeFourNineOnePrehistory ((t-1)-1) H r f) ∨
       (H+1 = K ∧ SixNineNineGrowingCases (columnSum f H) H r 1))

theorem refine_twelve_eighteen_one_prehistory
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (history : TwelveEighteenAncestryHistory t L r 1 d) :
    TwelveEighteenOnePrehistory t L r d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ := history
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · obtain ⟨hHK,hfports,hthird⟩ := hng
    exact Or.inl ⟨hHK,hfports,
      refine_three_four_nine_one_prehistory ((t-1)-1) H r f (by omega) hr hthird⟩
  · exact Or.inr hg

theorem twelve_eighteen_one_prehistory_preserves_ancestry
    (t L r : Nat) (d : Nat → Nat)
    (history : TwelveEighteenOnePrehistory t L r d) :
    TwelveEighteenAncestryHistory t L r 1 d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ := history
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl ⟨hng.1,hng.2.1,
      three_four_nine_one_prehistory_preserves_growing_history ((t-1)-1) H r f hng.2.2⟩
  · exact Or.inr hg

theorem actual_twelve_eighteen_one_prehistory
    (t L r : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hr : r < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,11+2*r]) :
    TwelveEighteenOnePrehistory t L r d := by
  have hp' : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*1] := by
    have heq : 2+2*r+9*1 = 11+2*r := by omega
    rw [heq]
    exact hp
  exact refine_twelve_eighteen_one_prehistory t L r d hL hr
    (actual_twelve_eighteen_ancestry_history t L r 1 d hL hr (by decide) hd hp')

#print axioms twelve_one_seventeen_one_width
#print axioms twelve_one_seventeen_one_source
#print axioms six_zero_eighteen_one_source
#print axioms three_zero_nine_one_source
#print axioms actual_twelve_one_seventeen_one_to_one_ten
#print axioms refine_three_four_nine_one_prehistory
#print axioms three_four_nine_one_prehistory_preserves_growing_history
#print axioms three_four_nine_one_prehistory_endpoint
#print axioms refine_twelve_eighteen_one_prehistory
#print axioms twelve_eighteen_one_prehistory_preserves_ancestry
#print axioms actual_twelve_eighteen_one_prehistory

end Actual196FourteenSourceEighteenOneNongrowing
