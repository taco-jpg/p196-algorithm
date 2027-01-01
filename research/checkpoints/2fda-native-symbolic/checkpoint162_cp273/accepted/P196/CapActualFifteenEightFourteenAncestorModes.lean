import Lean
import P196.CapActualThreeSevenSixNineSeventeenObstruction

/-!
A connected obstruction for two nongrowing ancestors in the remaining
[15,8,14,4,9] family. The complete actual family remains open.
The canonical predecessor, finite-map and prefix framework is reused
without additional credit.
-/
namespace CapActualFifteenEightFourteenAncestorModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open CapActualSixFourteenThirteenFifthIncomingModes
open CapActualThreeSevenSixNineSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capFifteenAncestor%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualThreeSevenSixNineSeventeenObstruction
    (`CapActualThreeSevenSixNineSeventeenObstruction ++ n.getId)))

private theorem one_one_zero_growing_bound
    (V : Nat) (s : List Nat)
    (h : OverflowTail [1,0,V] s 10 1 1) : V≤10 := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,_s2,_hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  have hten : SevenColumn.lowDigit 10 a=a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a z hA ha hz hy1 hres
  have hezero : 0=SevenColumn.lowDigit B a+SevenColumn.lowDigit (9*a) z := by
    have he := he1
    rw [hAlower,hAshape] at he
    exact he
  have hza : z=a := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl
    · have hzlow : SevenColumn.lowDigit (9*0) z=z := by
        unfold SevenColumn.lowDigit
        omega
      rw [hzlow] at hezero
      omega
    · have hr := hy1
      rw [hAshape] at hr
      unfold SevenColumn.carry at hr
      omega
  have hBshape : B=9*a ∧ SevenColumn.carry B a=a := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl
    · have hsmall : B+w<10 := by
        rw [hza] at hy2
        unfold SevenColumn.carry at hy2
        omega
      have hBzero : B=0 := by
        rw [hza] at hezero
        unfold SevenColumn.lowDigit at hezero
        omega
      refine ⟨by omega,?_⟩
      rw [hBzero]
      all_goals decide +kernel
    · have hBnine : B=9 := by
        rw [hza] at hezero
        unfold SevenColumn.lowDigit at hezero
        omega
      refine ⟨by omega,?_⟩
      rw [hBnine]
      all_goals decide +kernel
  have hrB : SevenColumn.carry (0+9*a) w=a := by
    simpa only [Nat.zero_add,hBshape.1,hza] using hy2
  have heV : V=SevenColumn.lowDigit C a+
      SevenColumn.lowDigit (0+9*a) w := by
    have he := he2
    rw [hAlower,hBshape.2,hBshape.1] at he
    simpa only [Nat.zero_add] using he
  exact (growing_output_bounds 0 a V C w ha hw hrB heV).2

private theorem actual_one_one_zero_large_fourth_impossible
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 11≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,1,0,V]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 4 [1,1,0,V] ha (by omega) ho hip
    obtain ⟨A,z,_rest,hs,hA,hz,hy,hev,_tail⟩ := nongrowing_uncons hno
    have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 1 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hev
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hpos := ha.2.1
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      1 1 0 V (by decide) (by decide) q K ha (by omega) ho1 hip
    have hbound := one_one_zero_growing_bound V _ htail
    omega

private theorem two_two_one_two_growing_bound
    (W : Nat) (s : List Nat)
    (h : OverflowTail [2,1,2,W] s 11 1 1) : W≤11 := by
  obtain ⟨A,a,_s1,_hs0,hA,ha,_hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,_s2,_hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,r,_s4,_hs3,_hD,hr,hy3,he3,_tail3⟩ := overflow_uncons tail2
  have heleven : SevenColumn.lowDigit 11 a=1+a := by
    unfold SevenColumn.lowDigit
    omega
  have hres : 1=SevenColumn.lowDigit A 1+a := by omega
  obtain ⟨hAshape,hAlower⟩ :=
    (capFifteenAncestor% zero_residue_source) A a z hA ha hz hy1 hres
  have hrA : SevenColumn.carry (0+9*a) z=a := by
    simpa only [Nat.zero_add,hAshape] using hy1
  have heB : 0+1=SevenColumn.lowDigit B a+
      SevenColumn.lowDigit (0+9*a) z := by
    have he := he1
    rw [hAlower,hAshape] at he
    simpa only [Nat.zero_add] using he
  obtain ⟨hBshape,hBlower⟩ := growing_source_balance
    0 1 a B z w (by decide) (by decide) ha hB hz hw hrA heB hy2
  have hrB : SevenColumn.carry (1+9*z) w=z := by
    simpa only [hBshape] using hy2
  have heC : 1+1=SevenColumn.lowDigit C z+
      SevenColumn.lowDigit (1+9*z) w := by
    have he := he2
    rw [hAlower,hBlower,hBshape] at he
    exact he
  obtain ⟨hCshape,hClower⟩ := growing_source_balance
    1 1 z C w r (by decide) (by decide) hz hC hw hr hrB heC hy3
  have hrC : SevenColumn.carry (1+9*w) r=w := by
    simpa only [hCshape] using hy3
  have heW : W=SevenColumn.lowDigit D w+
      SevenColumn.lowDigit (1+9*w) r := by
    have he := he3
    rw [hAlower,hBlower,hClower,hCshape] at he
    exact he
  exact (growing_output_bounds 1 w W D r hw hr hrC heW).2

theorem actual_two_two_one_two_large_fifth_impossible
    (t L W : Nat) (d : Nat → Nat) (hL : 5≤L) (hW : 12≤W)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[2,2,1,2,W]) : False := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=W := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 5 [2,2,1,2,W] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 2 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=1 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
      simpa using nongrowing_inverse_unique 2 B 0 0 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    rw [h1.2.2,h1.2.1] at tail1
    obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
    have h2 : C=0 ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
      simpa using nongrowing_inverse_unique 1 C 0 0 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
    rw [h2.2.2,h2.2.1] at tail2
    obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,_tail3⟩ := nongrowing_uncons tail2
    have h3 : D=11 ∧ z3=0 ∧ SevenColumn.carry D 0=1 := by
      simpa using nongrowing_inverse_unique 2 D 0 1 z3
        (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
    have hsource : wordPrefix q 5=A::B::C::D::s4 := by
      rw [hs0,hs1,hs2,hs3]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hq2 : q 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
    have hq3 : q 3=D := congrArg (fun xs : List Nat => xs.getD 3 0) hsource
    have hp4 : wordPrefix q 4=[1,1,0,11] := by
      rw [prefix_four,hq0,hq1,hq2,hq3,h0.1,h1.1,h2.1,h3.1]
    exact actual_one_one_zero_large_fourth_impossible
      (t-1) K 11 e (by omega) (by decide) he hp4
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      2 2 1 2 W (by decide) (by decide) q K ha (by omega) ho1 hip
    have hbound := two_two_one_two_growing_bound W _ htail
    omega

private theorem nongrowing_large_reverse_one_source
    (V A z : Nat) (hV : 10≤V) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : V=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    15≤A := by
  by_cases hA10 : 10≤A
  · have hcarry : SevenColumn.carry A 0=1 := by
      unfold SevenColumn.carry
      omega
    have hbal0 := (capSixFourteenAccepted% low_carry_sum) A 0
    have hbalz := (capSixFourteenAccepted% low_carry_sum) A z
    rw [hcarry] at hbal0
    rw [hy] at hbalz
    omega
  · have hAz : A=9 ∧ z=1 := by
      unfold SevenColumn.carry at hy
      omega
    have hV9 : V=9 := by
      simpa [hAz.1,hAz.2,SevenColumn.lowDigit] using he
    omega

private theorem nongrowing_four_four_large_source
    (V : Nat) (hV : 10≤V) (s : List Nat)
    (h : NoOverflow [4,4,2,5,V] s 0 0) :
    ∃ W, 15≤W ∧ s=[2,2,1,2,W] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=2 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 4 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=1 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 2 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=2 ∧ z3=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 5 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨W,z4,s5,hs4,hW,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hW15 := nongrowing_large_reverse_one_source V W z4 hV hW hz4 hy4 he4
  refine ⟨W,hW15,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]

theorem actual_four_four_two_five_large_fifth_growing_only
    (t L V : Nat) (d : Nat → Nat) (hL : 5≤L) (hV : 10≤V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,4,2,5,V]) :
    0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=13 ∧
      OverflowTail [4,2,5,V] (segment (columnSum e K) 1 4) 13 1 1 := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=4 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=V := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K=1 := by
    by_cases hzero : DecimalDigits.carry q K=0
    · have hKL : K=L := by
        change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
        rw [if_pos hzero] at hw
        exact hw
      have hno := nongrowing_prefix q K 5 [4,4,2,5,V] ha (by omega) hzero hip
      obtain ⟨W,hW,hsource⟩ := nongrowing_four_four_large_source V hV _ hno
      exact False.elim (actual_two_two_one_two_large_fifth_impossible
        (t-1) K W e (by omega) (by omega) he hsource)
    · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_neg (by omega)] at hw
    exact hw
  obtain ⟨h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
    4 4 2 5 V (by decide) (by decide) q K ha (by omega) ho hip
  exact ⟨ht,e,K,he,by omega,hw,hcols,hKL,ho,h0,htail⟩

def FourFourLargeGrowingHistory
    (t L V : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
    (columnSum e K) 0=13 ∧
    OverflowTail [4,2,5,V] (segment (columnSum e K) 1 4) 13 1 1

private theorem nongrowing_eight_eight_small_source
    (U : Nat) (hU : U≤7) (s : List Nat)
    (h : NoOverflow [8,8,4,11,U] s 0 0) :
    ∃ V, 10≤V ∧ s=[4,4,2,5,V] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=4 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 8 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=4 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 8 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=2 ∧ z2=0 ∧ SevenColumn.carry C 0=0 := by
    simpa using nongrowing_inverse_unique 4 C 0 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=5 ∧ z3=1 ∧ SevenColumn.carry D 0=0 := by
    simpa using nongrowing_inverse_unique 11 D 0 0 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨V,z4,s5,hs4,_hV,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hV10 : 10≤V := by
    apply Classical.byContradiction
    intro hn
    have hVz : V=9 ∧ z4=1 := by
      unfold SevenColumn.carry at hy4
      omega
    have hU9 : U=9 := by
      simpa [hVz.1,hVz.2,SevenColumn.lowDigit] using he4
    omega
  refine ⟨V,hV10,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]

def EightEightSmallIncomingHistory
    (t L U : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 5≤L ∧ U≤7 ∧
  wordPrefix (columnSum d L) 5=[8,8,4,11,U] ∧ 0<t ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=17 ∧
      OverflowTail [8,4,11,U] (segment (columnSum e K) 1 4) 17 1 1) ∨
     (K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      ∃ V, 10≤V ∧ wordPrefix (columnSum e K) 5=[4,4,2,5,V] ∧
        FourFourLargeGrowingHistory (t-1) K V e))

theorem actual_eight_eight_four_eleven_small_incoming
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[8,8,4,11,U]) :
    EightEightSmallIncomingHistory t L U d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv4 : v 4=U := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := hv.2.2.2.1 0 (by omega)
      rw [hL5] at href
      change v 0=v 4 at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [←hw]
    unfold nextWidth
    split <;> omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d (by omega) hcols).trans hp
  refine ⟨hd,hL,hU,hp,ht,e,K,he,by omega,hw,hcols,?_⟩
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 5 [8,8,4,11,U] ha (by omega) ho hip
    obtain ⟨V,hV,hsource⟩ := nongrowing_eight_eight_small_source U hU _ hno
    have hnext : FourFourLargeGrowingHistory (t-1) K V e :=
      actual_four_four_two_five_large_fifth_growing_only
        (t-1) K V e (by omega) hV he hsource
    exact Or.inr ⟨hKL,ho,V,hV,hsource,hnext⟩
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_neg ho] at hw
      exact hw
    obtain ⟨h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      8 8 4 11 U (by decide) (by decide) q K ha (by omega) ho1 hip
    exact Or.inl ⟨hKL,ho1,h0,htail⟩

private theorem nongrowing_nine_one_zero_cases
    (A z : Nat) (hz : z<2)
    (hy : SevenColumn.carry A z=0)
    (he : 9=SevenColumn.lowDigit A 1+SevenColumn.lowDigit A z) :
    (A=4 ∨ A=9) ∧ z=0 := by
  have hsmall : A+z<10 := by
    unfold SevenColumn.carry at hy
    omega
  by_cases hA9 : A=9
  · exact ⟨Or.inr hA9,by omega⟩
  · have hA8 : A≤8 := by omega
    have hlow1 : SevenColumn.lowDigit A 1=A+1 := by
      unfold SevenColumn.lowDigit
      omega
    have hlowz : SevenColumn.lowDigit A z=A+z := by
      unfold SevenColumn.lowDigit
      omega
    exact ⟨Or.inl (by omega),by omega⟩

private theorem nongrowing_fifteen_eight_source
    (s : List Nat) (h : NoOverflow [15,8,14,4,9] s 0 0) :
    ∃ V, (V=4 ∨ V=9) ∧ s=[7,14,6,12,V] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=7 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 15 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=14 ∧ z1=0 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 8 B 0 1 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=6 ∧ z2=1 ∧ SevenColumn.carry C 1=0 := by
    simpa using nongrowing_inverse_unique 14 C 1 0 z2
      (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=12 ∧ z3=0 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 4 D 0 1 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨V,z4,s5,hs4,_hV,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5=[] := by cases tail4 <;> rfl
  obtain ⟨hV,_hz4zero⟩ := nongrowing_nine_one_zero_cases V z4 hz4 hy4 he4
  refine ⟨V,hV,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,h2.1,h3.1]

private theorem growing_seven_fourteen_six_twelve_source
    (V : Nat) (hV : V=4 ∨ V=9) (s : List Nat)
    (h : OverflowTail [14,6,12,V] s 16 1 1) :
    ∃ c, c<2 ∧ s=[16,9,2,V-2+9*c] := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z,_s2,hs1,hB,hz,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,c,s4,hs3,hD,hc,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  have terminal : ∃ r, r<2 ∧ SevenColumn.carry D r=c := by
    cases tail3 with
    | nil terminal => exact terminal
  obtain ⟨r,hr,hy4⟩ := terminal
  obtain ⟨hAshape,hAlower⟩ := growing_source_balance
    7 7 1 A a z (by decide) (by decide) (by decide) hA ha hz hy0 he0 hy1
  have hbalance := (capSixFourteenAccepted% low_carry_sum) A z
  rw [hy1] at hbalance
  have heB : 6=SevenColumn.lowDigit B a+SevenColumn.lowDigit A z := by
    have he := he1
    rw [hAlower] at he
    exact he
  have ha1 : a=1 := by omega
  have hz0 : z=0 := by omega
  have hA16 : A=16 := by omega
  have hB9 : B=9 := by
    have hA6 : SevenColumn.lowDigit A z=6 := by
      rw [hA16,hz0]
      all_goals decide +kernel
    have hBzero : SevenColumn.lowDigit B 1=0 := by
      rw [ha1] at heB
      omega
    unfold SevenColumn.lowDigit at hBzero
    omega
  have hBlower : SevenColumn.carry B a=1 := by
    rw [hB9,ha1]
    all_goals decide +kernel
  have hw0 : w=0 := by
    rw [hB9,hz0] at hy2
    unfold SevenColumn.carry at hy2
    omega
  have heC : 12=SevenColumn.lowDigit C 1+9 := by
    have he := he2
    rw [hAlower,hBlower,hB9,hw0] at he
    simpa [SevenColumn.lowDigit] using he
  have hCsmall : C+c<10 := by
    rw [hw0] at hy3
    unfold SevenColumn.carry at hy3
    omega
  have hC2 : C=2 := by
    unfold SevenColumn.lowDigit at heC
    omega
  have hClower : SevenColumn.carry C 1=0 := by
    rw [hC2]
    all_goals decide +kernel
  have hrC : SevenColumn.carry (2+9*0) c=0 := by
    simpa only [hC2,hw0,Nat.mul_zero,Nat.add_zero] using hy3
  have heD : 2+(V-2)=SevenColumn.lowDigit D 0+
      SevenColumn.lowDigit (2+9*0) c := by
    have he := he3
    rw [hAlower,hBlower,hClower,hC2] at he
    have hV2 : 2≤V := by rcases hV with rfl | rfl <;> omega
    have hVsum : 2+(V-2)=V := by omega
    rw [hVsum]
    simpa only [Nat.mul_zero,Nat.add_zero] using he
  have hres1 : 1≤V-2 := by rcases hV with rfl | rfl <;> omega
  have hres8 : V-2≤8 := by rcases hV with rfl | rfl <;> omega
  obtain ⟨hDshape,_hDlower⟩ := growing_source_balance
    2 (V-2) 0 D c r hres1 hres8 (by decide) hD hc hr hrC heD hy4
  refine ⟨c,hc,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hA16,hB9,hC2,hDshape]

private theorem nongrowing_sixteen_sixteen_source
    (V c : Nat) (hV : V=4 ∨ V=9) (hc : c<2) (s : List Nat)
    (h : NoOverflow [16,16,9,2,V-2+9*c] s 0 0) :
    ∃ U, (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧ s=[8,8,4,11,U] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=8 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 16 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=8 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 16 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,_hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heC,hClower⟩ := (capFifteenAncestor% zero_reverse_cell) 9 C z2 hy2 he2
  have hC4 : C=4 := by omega
  have hz21 : z2=1 := by omega
  rw [hClower,hz21] at tail2
  obtain ⟨D,z3,_s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3 : D=11 ∧ z3=0 ∧ SevenColumn.carry D 0=1 := by
    simpa using nongrowing_inverse_unique 2 D 0 1 z3
      (by decide) (by decide) (by decide) hD (by decide) hz3 hy3 he3
  rw [h3.2.2,h3.2.1] at tail3
  obtain ⟨U,z4,s5,hs4,hU,hz4,hy4,he4,tail4⟩ := nongrowing_uncons tail3
  have hs5 : s5=[] := by cases tail4 <;> rfl
  have hvalue1 : 1≤V-2+9*c := by rcases hV with rfl | rfl <;> omega
  have hvalue17 : V-2+9*c≤17 := by rcases hV with rfl | rfl <;> omega
  have hvalue9 : V-2+9*c≠9 := by rcases hV with rfl | rfl <;> omega
  have h4 := nongrowing_inverse_unique (V-2+9*c) U 1 0 z4
    hvalue1 hvalue17 hvalue9 hU (by decide) hz4 hy4 he4
  have hcases : U=0 ∨ U=3 ∨ U=5 ∨ U=7 := by
    have hcbits : c=0 ∨ c=1 := by omega
    rcases hV with hV4 | hV9
    · rcases hcbits with hc0 | hc1
      · exact Or.inl (by simpa [hV4,hc0] using h4.1)
      · exact Or.inr (Or.inr (Or.inl (by simpa [hV4,hc1] using h4.1)))
    · rcases hcbits with hc0 | hc1
      · exact Or.inr (Or.inl (by simpa [hV9,hc0] using h4.1))
      · exact Or.inr (Or.inr (Or.inr (by simpa [hV9,hc1] using h4.1)))
  refine ⟨U,hcases,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hs5,h0.1,h1.1,hC4,h3.1]

def FifteenEightIncomingHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 5=[15,8,14,4,9] ∧ 0<t ∧
  ∃ e K f J g M V c U,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 0<t-1 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
    (V=4 ∨ V=9) ∧ wordPrefix (columnSum e K) 5=[7,14,6,12,V] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ 0<(t-1)-1 ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    J+1=K ∧ DecimalDigits.carry (columnSum f J) J=1 ∧ c<2 ∧
    wordPrefix (columnSum f J) 5=[16,16,9,2,V-2+9*c] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g M ∧ ((t-1)-1)-1<(t-1)-1 ∧
    nextWidth (columnSum g M) M=J ∧
    (∀ i, i<J → nextColumns (columnSum g M) M i=columnSum f J i) ∧
    M=J ∧ DecimalDigits.carry (columnSum g M) M=0 ∧
    (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧
    wordPrefix (columnSum g M) 5=[8,8,4,11,U] ∧
    EightEightSmallIncomingHistory (((t-1)-1)-1) M U g

theorem actual_fifteen_eight_fourteen_incoming_modes
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,8,14,4,9]) :
    FifteenEightIncomingHistory t L d := by
  let v := columnSum d L
  have hv : Admissible L v := canonical_admissible _ _ _ hd
  have hv0 : v 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have hv1 : v 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hv2 : v 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have hv3 : v 3=4 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hv4 : v 4=9 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL9 : 9≤L := by
    apply Classical.byContradiction
    intro hn
    have hcases : L=5 ∨ L=6 ∨ L=7 ∨ L=8 := by omega
    rcases hcases with h5 | h6 | h7 | h8
    · have href := hv.2.2.2.1 0 (by omega)
      rw [h5] at href
      change v 0=v 4 at href
      omega
    · have href := hv.2.2.2.1 1 (by omega)
      rw [h6] at href
      change v 1=v 4 at href
      omega
    · have href := hv.2.2.2.1 2 (by omega)
      rw [h7] at href
      change v 2=v 4 at href
      omega
    · have href := hv.2.2.2.1 3 (by omega)
      rw [h8] at href
      change v 3=v 4 at href
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw1,hcols1⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q1 := columnSum e K
  have ha1 : Admissible K q1 := canonical_admissible _ _ _ he
  have hip1 := ((capSixFourteenAccepted% image_five)
    q1 K L d (by omega) hcols1).trans hp
  have hhead1 : nextColumns q1 K 0=15 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip1
  have hmode1 : DecimalDigits.carry q1 K=0 :=
    forward_head_gt_ten_nongrowing q1 K ha1 (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q1 K=0 then K else K+1)=L at hw1
    rw [if_pos hmode1] at hw1
    exact hw1
  have hno1 := nongrowing_prefix q1 K 5 [15,8,14,4,9]
    ha1 (by omega) hmode1 hip1
  obtain ⟨V,hV,hpe⟩ := nongrowing_fifteen_eight_source _ hno1
  have ht1 := actual_width_four_positive (t-1) K e (by omega) he
  obtain ⟨f,J,hf,hw2,hcols2⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e ht1 he
  let q2 := columnSum f J
  have ha2 : Admissible J q2 := canonical_admissible _ _ _ hf
  change nextWidth q2 J=K at hw2
  have hmax2 : K≤J+1 := by
    rw [←hw2]
    unfold nextWidth
    split <;> omega
  have hip2 := ((capSixFourteenAccepted% image_five)
    q2 J K e (by omega) hcols2).trans hpe
  have hmode2 : DecimalDigits.carry q2 J=1 := by
    by_cases hzero : DecimalDigits.carry q2 J=0
    · have hno2 := nongrowing_prefix q2 J 5 [7,14,6,12,V]
        ha2 (by omega) hzero hip2
      obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno2
      have h0 : A=3 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
        simpa using nongrowing_inverse_unique 7 A 0 0 z0
          (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
      rw [h0.2.2,h0.2.1] at tail0
      obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
      have h1 : B=17 ∧ z1=0 ∧ SevenColumn.carry B 0=1 := by
        simpa using nongrowing_inverse_unique 14 B 0 1 z1
          (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
      have hsource : wordPrefix q2 5=A::B::s2 := by rw [hs0,hs1]
      have hq20 : q2 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
      have hq21 : q2 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
      have hp17 : wordPrefix q2 2=[3,17] := by
        change [q2 0,q2 1]=[3,17]
        rw [hq20,hq21,h0.1,h1.1]
      exact False.elim
        (Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible
          ((t-1)-1) J 17 f (by omega) (by decide) hf hp17)
    · have hbit := DecimalDigits.carry_bounded q2 J ha2.2.2.1 J (Nat.le_refl J)
      omega
  have hJK : J+1=K := by
    change (if DecimalDigits.carry q2 J=0 then J else J+1)=K at hw2
    rw [if_neg (by omega)] at hw2
    exact hw2
  obtain ⟨hq20,htail2⟩ := (capSixFourteenAccepted% growing_five_frame)
    7 14 6 12 V (by decide) (by decide) q2 J ha2 (by omega) hmode2 hip2
  obtain ⟨c,hc,hsegment⟩ := growing_seven_fourteen_six_twelve_source V hV _ htail2
  have hq21 : q2 1=16 := congrArg (fun xs : List Nat => xs.getD 0 0) hsegment
  have hq22 : q2 2=9 := congrArg (fun xs : List Nat => xs.getD 1 0) hsegment
  have hq23 : q2 3=2 := congrArg (fun xs : List Nat => xs.getD 2 0) hsegment
  have hq24 : q2 4=V-2+9*c := congrArg (fun xs : List Nat => xs.getD 3 0) hsegment
  have hpf : wordPrefix q2 5=[16,16,9,2,V-2+9*c] := by
    change [q2 0,q2 1,q2 2,q2 3,q2 4]=[16,16,9,2,V-2+9*c]
    rw [hq20,hq21,hq22,hq23,hq24]
  have ht2 := actual_width_four_positive ((t-1)-1) J f (by omega) hf
  obtain ⟨g,M,hg,hw3,hcols3⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns ((t-1)-1) J f ht2 hf
  let q3 := columnSum g M
  have ha3 : Admissible M q3 := canonical_admissible _ _ _ hg
  have hip3 := ((capSixFourteenAccepted% image_five)
    q3 M J f (by omega) hcols3).trans hpf
  have hhead3 : nextColumns q3 M 0=16 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip3
  have hmode3 : DecimalDigits.carry q3 M=0 :=
    forward_head_gt_ten_nongrowing q3 M ha3 (by omega)
  have hMJ : M=J := by
    change (if DecimalDigits.carry q3 M=0 then M else M+1)=J at hw3
    rw [if_pos hmode3] at hw3
    exact hw3
  have hno3 := nongrowing_prefix q3 M 5 [16,16,9,2,V-2+9*c]
    ha3 (by omega) hmode3 hip3
  obtain ⟨U,hU,hpg⟩ := nongrowing_sixteen_sixteen_source V c hV hc _ hno3
  have hU7 : U≤7 := by rcases hU with h0 | h3 | h5 | h7 <;> omega
  have hnext := actual_eight_eight_four_eleven_small_incoming
    (((t-1)-1)-1) M U g (by omega) hU7 hg hpg
  exact ⟨hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,by omega,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,by omega,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,by omega,hw3,hcols3,hMJ,hmode3,hU,hpg,hnext⟩

theorem actual_six_fourteen_thirteen_fifth_ancestor_modes
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightIncomingHistory (t-1) K e := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail⟩ :=
    actual_six_fourteen_thirteen_fifth_growing_only t L d hL hd hp
  have hnext := actual_fifteen_eight_fourteen_incoming_modes
    (t-1) K e (by omega) he hprefix
  exact ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hnext⟩

end CapActualFifteenEightFourteenAncestorModes

#print axioms CapActualFifteenEightFourteenAncestorModes.actual_two_two_one_two_large_fifth_impossible
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_four_four_two_five_large_fifth_growing_only
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_eight_eight_four_eleven_small_incoming
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_fifteen_eight_fourteen_incoming_modes
#print axioms CapActualFifteenEightFourteenAncestorModes.actual_six_fourteen_thirteen_fifth_ancestor_modes
