import Lean
import P196.Actual196FifteenNineTwelveOrderedAncestorBits
import P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext

/-! The a=0 ancestor corner is excluded by an exact actual-predecessor chain.
The established zero-port and first-growing-gap utilities retain their credit.
All residual b choices and the complete original history are retained. -/
namespace Actual196FifteenNineTwelveUpperSecondAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FifteenNineTwelveIncoming
open Actual196FifteenNineTwelveOrderedAncestorBits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "upperSecondAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

private theorem one_zero_nine_small_growing_impossible
    (V : Nat) (hV : V≤8) (s : List Nat)
    (h : OverflowTail [0,9,V] s 10 1 1) : False := by
  obtain ⟨A,z0,_s1,_hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons h
  have hA9 : A=9 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0
    omega
  have hz00 : z0=0 := by
    simp only [hA9,SevenColumn.lowDigit] at he0
    omega
  have hl0 : SevenColumn.carry A 1=1 := by
    simp [hA9,SevenColumn.carry]
  rw [hl0,hA9,hz00] at tail0
  obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  have hz10 : z1=0 := by
    simp only [SevenColumn.carry] at hy1
    omega
  have hB9 : B=9 := by
    simp only [hz10,SevenColumn.lowDigit] at he1
    omega
  have hl1 : SevenColumn.carry B 1=1 := by
    simp [hB9,SevenColumn.carry]
  rw [hl1,hB9,hz10] at tail1
  obtain ⟨C,z2,_s3,_hs2,_hC,hz2,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hz20 : z2=0 := by
    simp only [SevenColumn.carry] at hy2
    omega
  simp only [hz20,SevenColumn.lowDigit] at he2
  omega

theorem actual_one_zero_nine_small_fourth_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,0,9,V]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hh : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hh
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hmap).trans hp
  have hno := short_forward_nongrowing 1 [0,9,V]
    (by decide) (by decide) (one_zero_nine_small_growing_impossible V hV)
    q K ha (by change 4≤K; omega) hip
  omega

private theorem two_zero_eighteen_fourth_nongrowing_source
    (V : Nat) (hV : V≤14) (s : List Nat)
    (h : NoOverflow [2,0,18,V] s 0 0) :
    ∃ W, W≤7 ∧ s=[1,0,9,W] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 2 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := (upperSecondAccepted% zero_zero_ports) B z1 hB hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hC9 : C=9 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2
    omega
  have hz20 : z2=0 := by
    simp only [hC9,SevenColumn.carry] at hy2
    omega
  have hl2 : SevenColumn.carry C 0=0 := by
    simp [hC9,SevenColumn.carry]
  rw [hl2,hz20] at tail2
  obtain ⟨D,z3,s4,hs3,_hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hD7 : D≤7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,hD7,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,hC9]

theorem actual_two_zero_eighteen_small_fourth_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,0,18,V]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,0,18,V] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 2 [0,18,V] (by decide) (by decide)
      (fun s h => (upperSecondAccepted% first_growing_below)
        2 0 [18,V] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 0 18 V d hL hd hp hmode
  obtain ⟨W,hW,hs⟩ := two_zero_eighteen_fourth_nongrowing_source V hV _ hno
  exact actual_one_zero_nine_small_fourth_impossible
    (t-1) K W e (by omega) (by omega) he hs

private theorem four_one_seventeen_fourth_nongrowing_source
    (V : Nat) (hV : V≤9) (s : List Nat)
    (h : NoOverflow [4,1,17,V] s 0 0) :
    ∃ W, W≤14 ∧ s=[2,0,18,W] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=0 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 1 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=18 ∧ z2=1 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 17 C 0 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have hD14 : D≤14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 he3
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,hD14,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

theorem actual_four_one_seventeen_small_fourth_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : V≤9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,1,17,V]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,1,17,V] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 4 [1,17,V] (by decide) (by decide)
      (fun s h => (upperSecondAccepted% first_growing_below)
        4 1 [17,V] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 1 17 V d hL hd hp hmode
  obtain ⟨W,hW,hs⟩ := four_one_seventeen_fourth_nongrowing_source V hV _ hno
  exact actual_two_zero_eighteen_small_fourth_impossible
    (t-1) K W e (by omega) hW he hs

private theorem eight_three_fourteen_nongrowing_source
    (V : Nat) (s : List Nat)
    (h : NoOverflow [8,3,14,V] s 0 0) :
    ∃ W, W≤9 ∧ s=[4,1,17,W] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 3 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=17 ∧ z2=0 ∧ SevenColumn.carry C 0=1 := by
    simpa using nongrowing_inverse_unique 14 C 0 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hD9 : D≤9 := by
    simp only [SevenColumn.carry] at hy3
    omega
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,hD9,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

theorem actual_eight_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[8,3,14]) : False := by
  have h0 : columnSum d L 0=8 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum d L 2=14 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hp4 : wordPrefix (columnSum d L) 4=[8,3,14,columnSum d L 3] := by
    rw [prefix_four,h0,h1,h2]
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[8,3,14,columnSum d L 3] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 8 [3,14,columnSum d L 3]
      (by decide) (by decide)
      (fun s h => (upperSecondAccepted% first_growing_below)
        8 3 [14,columnSum d L 3] s (by decide) h) q K ha hK hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 8 3 14 (columnSum d L 3)
      d hL hd hp4 hmode
  obtain ⟨W,hW,hs⟩ := eight_three_fourteen_nongrowing_source
    (columnSum d L 3) _ hno
  exact actual_four_one_seventeen_small_fourth_impossible
    (t-1) K W e (by omega) hW he hs

private theorem sixteen_seven_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,7,8] s 0 0) :
    s=[8,3,14] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ z1=1 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 7 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hC14 : C=14 :=
    (nongrowing_inverse_unique 8 C 0 1 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2).1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  rw [hs0,hs1,hs2,hs3,h0.1,h1.1,hC14]

theorem actual_sixteen_seven_eight_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7,8]) : False := by
  have h1 : columnSum d L 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum d L 2=8 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have had : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hL5 : 5≤L := by
    by_cases h4 : L=4
    · have hi : L-1-1=2 := by omega
      have hs := had.2.2.2.1 1 (by omega)
      rw [hi,h1,h2] at hs
      omega
    · omega
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hmap).trans hp
  have hhead : nextColumns q K 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have ho := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa [nextWidth,ho] using hw
  have hno := nongrowing_prefix q K 3 [16,7,8] ha (by omega) ho hip
  have hs := sixteen_seven_eight_nongrowing_source _ hno
  exact actual_eight_three_fourteen_impossible (t-1) K e (by omega) he hs

theorem actual_sixteen_seven_eight_upper_second_bit
    (t L a b : Nat) (d : Nat → Nat) (hL : 4≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[16,7+9*a,8+9*b]) : a=1 := by
  have hord := actual_sixteen_seven_eight_ordered_bits t L a b d hL ha hb hd hp
  by_cases ha1 : a=1
  · exact ha1
  · have ha0 : a=0 := by omega
    have hb0 : b=0 := by omega
    have hbad : wordPrefix (columnSum d L) 3=[16,7,8] := by
      simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hp
    exact False.elim (actual_sixteen_seven_eight_impossible t L d hL hd hbad)

def UpperSecondAncestorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  OrderedAncestorBitsHistory t L d ∧
  ∃ e K f J a b,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ J+1=K ∧ 4≤J ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum e K) 3=[7,14,15] ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum f J) J=1 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum f J) 3=[16,7+9*a,8+9*b] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ b≤a ∧ a=1

theorem refine_upper_second_ancestor
    (t L : Nat) (d : Nat → Nat) (h : OrderedAncestorBitsHistory t L d) :
    UpperSecondAncestorHistory t L d := by
  obtain ⟨e,K,f,J,a,b,he,hKL,hK,hf,hJK,hJ,heWidth,heMap,heMode,hePrefix,
    hfWidth,hfMap,hfMode,ha,hb,hfPrefix,heAge,hfAge,hord⟩ := h.2
  have ha1 := actual_sixteen_seven_eight_upper_second_bit
    ((t-1)-1) J a b f hJ ha hb hf hfPrefix
  exact ⟨h,e,K,f,J,a,b,he,hKL,hK,hf,hJK,hJ,heWidth,heMap,heMode,hePrefix,
    hfWidth,hfMap,hfMode,ha,hb,hfPrefix,heAge,hfAge,hord,ha1⟩

end Actual196FifteenNineTwelveUpperSecondAncestor

#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_one_zero_nine_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_two_zero_eighteen_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_four_one_seventeen_small_fourth_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_eight_three_fourteen_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_impossible
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.actual_sixteen_seven_eight_upper_second_bit
#print axioms Actual196FifteenNineTwelveUpperSecondAncestor.refine_upper_second_ancestor
