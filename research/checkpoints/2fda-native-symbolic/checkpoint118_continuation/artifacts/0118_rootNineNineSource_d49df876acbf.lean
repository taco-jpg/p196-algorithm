import P196.Actual196BSecondNongrowingRootOneLowFourFourteenSixteenObstruction
import P196.Actual196BSecondNongrowingRootOneLowFourNineSeventeenObstruction

/-!
Symbolic exclusion of three five-column families beginning [9,9,14].
The local alternatives are transported through the SAME actual predecessor,
including its width and every forward column. The suffix predicate is exact.
Constructor/projection utilities are attributed copies from
LowFourFourteenSixteenObstruction; nine_zero_one_ports is an attributed
private copy from LowFifthDoubleZeroExclusion.
No inverse enumeration or orbit census is used. Strict Lean is pending.
-/
namespace Actual196BSecondNongrowingRootOneLowNineNineFourteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFifthZeroBranch
open Actual196BSecondNongrowingRootOneLowFourFourteenSixteenObstruction
open Actual196BSecondNongrowingRootOneLowFourNineSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The three complete suffix alternatives emitted by the later growing step. -/
def SuffixCases (v w : Nat) : Prop :=
  (v = 9 ∧ 5 ≤ w ∧ w ≤ 6) ∨
  (v = 17 ∧ w = 9) ∨
  ((v = 8 ∨ v = 17) ∧ ((7 ≤ w ∧ w ≤ 8) ∨ (16 ≤ w ∧ w ≤ 17)))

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

private theorem nongrowing_five
    (q : Nat → Nat) (K : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 5 = p) :
    NoOverflow p (wordPrefix q 5) 0 0 := by
  have h := actual_noOverflow q K 0 5 ha (by omega) ho
  simp only [Nat.sub_zero] at h
  rw [ho] at h
  change NoOverflow (wordPrefix (nextColumns q K) 5) (wordPrefix q 5) 0 0 at h
  rw [hp] at h
  exact h

private theorem five_forward_nongrowing
    (v a b c d start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s start x 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)


private theorem nine_zero_one_ports (a z : Nat)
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

private theorem nine_after_eighteen_sources (a z r : Nat)
    (ha : a < 19) (hz : z < 2) (hr : r < 2)
    (hv : 9 = lowDigit a 1 + lowDigit 18 z)
    (hreverse : SevenColumn.carry a r = z) :
    (a = 0 ∧ z = 0 ∧ SevenColumn.carry a 1 = 0) ∨
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 1 = 1) := by
  by_cases hz0 : z = 0
  · left
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    refine ⟨?_,?_,?_⟩ <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

private theorem nine_nine_fourteen_growing_impossible
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [9,14,v,w] s 18 1 1) : False := by
  obtain ⟨a1,z1,_s1,_hs1,ha1,hz1,_hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  rcases nine_after_eighteen_sources a1 z1 r1 ha1 hz1 hr1 hv1 hrev1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,heq1,hport1] at tail1
    obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
    have hb := growing_output_bounds 0 0 14 a2 z2 (by decide) hz2 hy2 hv2
    omega
  · rw [hlow1,heq1,hport1] at tail1
    obtain ⟨a2,z2,_s2,_hs2,_ha2,hz2,hy2,hv2,_tail2⟩ := overflow_uncons tail1
    have hb := growing_output_bounds 0 1 14 a2 z2 (by decide) hz2 hy2 hv2
    omega

/-- The first three target columns exclude a growing source independently of the suffix. -/
theorem nine_nine_fourteen_forward_nongrowing
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [9,9,14,v,w]) :
    DecimalDigits.carry q K = 0 := by
  exact five_forward_nongrowing 9 9 14 v w 18 1 (by decide) (by decide)
    (fun s h => nine_nine_fourteen_growing_impossible v w s h) q K ha hK hp

/-- Nongrowth retains both nine-boundary alternatives with their exact residual ports. -/
theorem nine_nine_fourteen_nongrowing_sources
    (v w : Nat) (s : List Nat)
    (h : NoOverflow [9,9,14,v,w] s 0 0) :
    (∃ tail, s = 4 :: 9 :: 17 :: tail ∧ NoOverflow [v,w] tail 1 0) ∨
    (∃ tail, s = 4 :: 14 :: 16 :: tail ∧ NoOverflow [v,w] tail 1 1) := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_ports a1 z1 ha1 hz1 hy1 hv1 with
    ⟨heq1,hport1,hlow1⟩ | ⟨heq1,hport1,hlow1⟩
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 14 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 17 := by simpa using heq2
    have hport2' : z2 = 0 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    left
    refine ⟨_s3,?_,tail2⟩
    rw [hs0,hs1,hs2,heq0,heq1,heq2']
  · rw [hlow1,hport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 14 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have heq2' : a2 = 16 := by simpa using heq2
    have hport2' : z2 = 1 := by simpa using hport2
    rw [hlow2,hport2'] at tail2
    right
    refine ⟨_s3,?_,tail2⟩
    rw [hs0,hs1,hs2,heq0,heq1,heq2']

/-- On the low residual port, all suffixes have a small source except the one exact boundary. -/
theorem suffix_left_source
    (v w : Nat) (s : List Nat)
    (hcase : SuffixCases v w)
    (h : NoOverflow [v,w] s 1 0) :
    ∃ a b, s = [a,b] ∧ (a ≤ 8 ∨ (a = 9 ∧ b = 2)) := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy,hv,tail0⟩ := nongrowing_uncons h
  obtain ⟨b,z1,_s2,hs1,hb,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have habound : a ≤ 9 := by
    simp only [SevenColumn.carry] at hy
    omega
  have hresult : a ≤ 8 ∨ (a = 9 ∧ b = 2) := by
    by_cases ha9 : a = 9
    · have hz0 : z = 0 := by
        simp only [SevenColumn.carry] at hy
        omega
      have hv9 : v = 9 := by
        simpa [ha9,hz0,SevenColumn.lowDigit] using hv
      have hw : 5 ≤ w ∧ w ≤ 6 := by
        unfold SuffixCases at hcase
        omega
      have hb2 : b = 2 := by
        simp only [ha9,hz0,SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
        omega
      exact Or.inr ⟨ha9,hb2⟩
    · exact Or.inl (by omega)
  cases tail1
  refine ⟨a,b,?_,hresult⟩
  rw [hs0,hs1]

private theorem nine_one_one_ports (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 1 + lowDigit a z) :
    a = 14 ∧ z = 0 ∧ SevenColumn.carry a 1 = 1 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_⟩ <;> omega

/-- The high residual port produces precisely the three already excluded suffix classes. -/
theorem suffix_right_source
    (v w : Nat) (s : List Nat)
    (hcase : SuffixCases v w)
    (h : NoOverflow [v,w] s 1 1) :
    ∃ a b, s = [a,b] ∧
      ((a = 13 ∧ 12 ≤ b) ∨ (a = 14 ∧ b ≤ 5) ∨ (a = 18 ∧ b ≤ 9)) := by
  obtain ⟨a,z,_s1,hs0,ha,hz,hy,hv,tail0⟩ := nongrowing_uncons h
  have hvset : v = 8 ∨ v = 9 ∨ v = 17 := by
    unfold SuffixCases at hcase
    omega
  rcases hvset with rfl | rfl | rfl
  · obtain ⟨heq,hport,hlow⟩ := nongrowing_inverse_unique 8 a 1 1 z
      (by decide) (by decide) (by decide) ha (by decide) hz hy hv
    have heq' : a = 13 := by simpa using heq
    have hport' : z = 1 := by simpa using hport
    rw [hlow,hport'] at tail0
    obtain ⟨b,z1,_s2,hs1,hb,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
    have hw : 7 ≤ w := by
      unfold SuffixCases at hcase
      omega
    have hb12 : 12 ≤ b := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    cases tail1
    refine ⟨13,b,?_,Or.inl ⟨rfl,hb12⟩⟩
    rw [hs0,hs1,heq']
  · obtain ⟨heq,hport,hlow⟩ := nine_one_one_ports a z ha hz hy hv
    rw [hlow,hport] at tail0
    obtain ⟨b,z1,_s2,hs1,hb,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
    have hw : w ≤ 6 := by
      unfold SuffixCases at hcase
      omega
    have hb5 : b ≤ 5 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
      omega
    cases tail1
    refine ⟨14,b,?_,Or.inr (Or.inl ⟨rfl,hb5⟩)⟩
    rw [hs0,hs1,heq]
  · obtain ⟨heq,hport,hlow⟩ := nongrowing_inverse_unique 17 a 1 1 z
      (by decide) (by decide) (by decide) ha (by decide) hz hy hv
    have heq' : a = 18 := by simpa using heq
    have hport' : z = 0 := by simpa using hport
    rw [hlow,hport'] at tail0
    obtain ⟨b,z1,_s2,hs1,hb,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
    have hb9 : b ≤ 9 := by
      simp only [SevenColumn.carry] at hy1
      omega
    cases tail1
    refine ⟨18,b,?_,Or.inr (Or.inr ⟨rfl,hb9⟩)⟩
    rw [hs0,hs1,heq']

/-- Reflection rules out the sole minimum width before taking a real predecessor. -/
theorem nine_nine_fourteen_cases_width
    (q : Nat → Nat) (L v w : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hcase : SuffixCases v w)
    (hp : wordPrefix q 5 = [9,9,14,v,w]) : 6 ≤ L := by
  by_cases h5 : L = 5
  · have h0 := congrArg (fun p : List Nat => p.getD 0 0) hp
    have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
    have h3 := congrArg (fun p : List Nat => p.getD 3 0) hp
    have h4 := congrArg (fun p : List Nat => p.getD 4 0) hp
    change q 0 = 9 at h0
    change q 1 = 9 at h1
    change q 3 = v at h3
    change q 4 = w at h4
    have hs0 := ha.2.2.2.1 0 ha.1
    have hs1 := ha.2.2.2.1 1 (by omega)
    rw [h5] at hs0 hs1
    change q 0 = q 4 at hs0
    change q 1 = q 3 at hs1
    unfold SuffixCases at hcase
    omega
  · omega

/-- Both local alternatives use the SAME complete canonical predecessor. -/
theorem actual_nine_nine_fourteen_cases_transport
    (t L v w : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hcase : SuffixCases v w)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,14,v,w]) :
    ∃ e K a b, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      ((wordPrefix (columnSum e K) 5 = [4,9,17,a,b] ∧
          (a ≤ 8 ∨ (a = 9 ∧ b = 2))) ∨
       (wordPrefix (columnSum e K) 5 = [4,14,16,a,b] ∧
          ((a = 13 ∧ 12 ≤ b) ∨ (a = 14 ∧ b ≤ 5) ∨ (a = 18 ∧ b ≤ 9)))) := by
  have hL6 := nine_nine_fourteen_cases_width
    (columnSum d L) L v w (canonical_admissible _ _ _ hd) hL hcase hp
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_five q K L d hL hcols).trans hp
  have ho := nine_nine_fourteen_forward_nongrowing v w q K ha hK hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_five q K [9,9,14,v,w] ha hK ho hip
  rcases nine_nine_fourteen_nongrowing_sources v w _ hno with
    ⟨tail,hsource,hresidual⟩ | ⟨tail,hsource,hresidual⟩
  · obtain ⟨a,b,hword,hnextcase⟩ := suffix_left_source v w tail hcase hresidual
    rw [hword] at hsource
    exact ⟨e,K,a,b,he,hKeq,hwidth,hcols,ho,Or.inl ⟨hsource,hnextcase⟩⟩
  · obtain ⟨a,b,hword,hnextcase⟩ := suffix_right_source v w tail hcase hresidual
    rw [hword] at hsource
    exact ⟨e,K,a,b,he,hKeq,hwidth,hcols,ho,Or.inr ⟨hsource,hnextcase⟩⟩

/-- Four real ancestry steps exclude all three five-column families. -/
theorem actual_nine_nine_fourteen_cases_impossible
    (t L v w : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hcase : SuffixCases v w)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,14,v,w]) : False := by
  have hL6 := nine_nine_fourteen_cases_width
    (columnSum d L) L v w (canonical_admissible _ _ _ hd) hL hcase hp
  obtain ⟨e,K,a,b,he,hKeq,_hwidth,_hcols,_ho,hsource⟩ :=
    actual_nine_nine_fourteen_cases_transport t L v w d (by omega) hL hcase hd hp
  rcases hsource with ⟨hpast,hcasepast⟩ | ⟨hpast,hcasepast⟩
  · rcases hcasepast with ha8 | ⟨ha9,hb2⟩
    · have hfour := congrArg (fun p : List Nat => p.take 4) hpast
      change wordPrefix (columnSum e K) 4 = [4,9,17,a] at hfour
      exact actual_four_nine_seventeen_small_impossible
        (t-1) K a e (by omega) (by omega) ha8 he hfour
    · rw [ha9,hb2] at hpast
      exact actual_four_nine_seventeen_nine_two_impossible
        (t-1) K e (by omega) (by omega) he hpast
  · exact actual_four_fourteen_sixteen_cases_impossible
      (t-1) K a b e (by omega) (by omega) hcasepast he hpast

theorem actual_nine_nine_fourteen_nine_small_impossible
    (t L e : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (he : e ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,14,9,5+e]) : False := by
  exact actual_nine_nine_fourteen_cases_impossible t L 9 (5+e) d ht hL
    (Or.inl ⟨rfl,by omega,by omega⟩) hd hp

theorem actual_nine_nine_fourteen_seventeen_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,14,17,9]) : False := by
  exact actual_nine_nine_fourteen_cases_impossible t L 17 9 d ht hL
    (Or.inr (Or.inl ⟨rfl,rfl⟩)) hd hp

theorem actual_nine_nine_fourteen_eight_seven_impossible
    (t L r e s : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 5 ≤ L) (hr : r ≤ 1) (he : e ≤ 1) (hs : s ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [9,9,14,8+9*r,7+e+9*s]) : False := by
  have hcase : SuffixCases (8+9*r) (7+e+9*s) := by
    unfold SuffixCases
    apply Or.inr
    apply Or.inr
    constructor <;> omega
  exact actual_nine_nine_fourteen_cases_impossible
    t L (8+9*r) (7+e+9*s) d ht hL hcase hd hp

#print axioms nine_nine_fourteen_forward_nongrowing
#print axioms nine_nine_fourteen_nongrowing_sources
#print axioms suffix_left_source
#print axioms suffix_right_source
#print axioms nine_nine_fourteen_cases_width
#print axioms actual_nine_nine_fourteen_cases_transport
#print axioms actual_nine_nine_fourteen_cases_impossible
#print axioms actual_nine_nine_fourteen_nine_small_impossible
#print axioms actual_nine_nine_fourteen_seventeen_nine_impossible
#print axioms actual_nine_nine_fourteen_eight_seven_impossible

end Actual196BSecondNongrowingRootOneLowNineNineFourteenObstruction
