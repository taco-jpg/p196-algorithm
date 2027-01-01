import Lean
import P196.CapActualSixFourteenThirteenFifthIncomingModes
import P196.Actual196ThreeTwoObstruction

/-!
The actual nongrowing predecessor [3,7,6,9,17] is impossible.
The proof follows genuine canonical predecessors and reuses the accepted
three-two obstruction. Both emitted-nine possibilities are retained.
The remaining [6,14,13,9,14] entrance therefore has the SAME growing
predecessor [15,8,14,4,9]. That remaining family is not excluded here.
-/
namespace CapActualThreeSevenSixNineSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenOuterOneZero
open CapActualSixFourteenThirteenFifthIncomingModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "capTThreeTwoAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196ThreeTwoObstruction
    (`Actual196TwoFourteenOuterOneZero ++ n.getId)))

private theorem zero_output_cell
    (A x y z : Nat) (hx : x<2) (hz : z<2)
    (hy : SevenColumn.carry A z=y)
    (he : 0=SevenColumn.lowDigit A x+SevenColumn.lowDigit A z) :
    A+x=10*y ∧ z=x ∧ SevenColumn.carry A x=y := by
  have bx := (capSixFourteenAccepted% low_carry_sum) A x
  have bz := (capSixFourteenAccepted% low_carry_sum) A z
  rw [hy] at bz
  have ex : SevenColumn.lowDigit A x=0 := by omega
  have ez : SevenColumn.lowDigit A z=0 := by omega
  rw [ex] at bx
  rw [ez] at bz
  exact ⟨by omega,by omega,by omega⟩

private theorem zero_reverse_cell
    (v A z : Nat) (hy : SevenColumn.carry A z=0)
    (he : v=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) :
    v=2*A+z ∧ SevenColumn.carry A 0=0 := by
  have bx := (capSixFourteenAccepted% low_carry_sum) A 0
  have bz := (capSixFourteenAccepted% low_carry_sum) A z
  have hb : SevenColumn.lowDigit A z<10 := Nat.mod_lt _ (by decide)
  rw [hy] at bz
  exact ⟨by omega,by omega⟩

private theorem zero_residue_source
    (A y z : Nat) (hA : A<19) (hy : y<2) (_hz : z<2)
    (hr : SevenColumn.carry A z=y)
    (he : 1=SevenColumn.lowDigit A 1+y) :
    A=9*y ∧ SevenColumn.carry A 1=y := by
  have hycases : y=0 ∨ y=1 := by omega
  rcases hycases with rfl | rfl
  · have hsmall : A+z<10 := by
      unfold SevenColumn.carry at hr
      omega
    have hA0 : A=0 := by
      unfold SevenColumn.lowDigit at he
      omega
    refine ⟨by omega,?_⟩
    rw [hA0]
    all_goals decide +kernel
  · have hA9 : A=9 := by
      unfold SevenColumn.lowDigit at he
      omega
    refine ⟨by omega,?_⟩
    rw [hA9]
    all_goals decide +kernel

private theorem ten_second_source
    (A z r : Nat) (hA : A<19) (hz : z<2) (hr : r<2)
    (hback : SevenColumn.carry A r=z)
    (he : 10=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 10 z) :
    A=18 ∧ z=1 ∧ SevenColumn.carry A 1=1 := by
  have hten : SevenColumn.lowDigit 10 z=z := by
    unfold SevenColumn.lowDigit
    omega
  have hmod : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
  have hz1 : z=1 := by omega
  have hA18 : A=18 := by
    rw [hz1] at hback
    unfold SevenColumn.carry at hback
    unfold SevenColumn.lowDigit at he
    omega
  refine ⟨hA18,hz1,?_⟩
  rw [hA18]
  all_goals decide +kernel

private theorem actual_one_ten_small_third_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,10,v]) : False := by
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
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 3 [1,10,v] ha (by omega) ho hip
    obtain ⟨A,z,_s,hs,hA,hz,hy,hev,_tail⟩ := nongrowing_uncons hno
    have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 1 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hev
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hpos := ha.2.1
    omega
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
      1 10 v (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨_B,z1,_s2,_hs1,_hB,hz1,hy1,_he1,_tail1⟩ := overflow_uncons tail0
    obtain ⟨hA18,_hz01,_hAlower⟩ := ten_second_source A z0 z1 hA hz0 hz1 hy1 he0
    have hprev : 8≤SevenColumn.lowDigit A z1 := by
      rw [hA18]
      unfold SevenColumn.lowDigit
      omega
    omega

private theorem actual_six_four_any_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[6,4,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 6 4 v d (by omega) hd hp (by
        intro q K ha hK hip
        by_cases ho : DecimalDigits.carry q K=0
        · exact ho
        · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
          have ho1 : DecimalDigits.carry q K=1 := by omega
          obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
            6 4 v (by decide) (by decide) q K ha hK ho1 hip
          obtain ⟨A,z,_s,_hs,_hA,hz,hy,hev,_tail⟩ := overflow_uncons htail
          have hbound := growing_output_bounds 6 1 4 A z (by decide) hz hy hev
          omega)
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=2 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 4 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  obtain ⟨C,_z2,s3,hs2,_hC,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[3,2,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,h1.1]
  exact actual_three_two_width_five_impossible (t-1) K C e (by omega) he hpq

private theorem actual_twelve_nine_any_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[12,9,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 12 9 v d (by omega) hd hp (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
        change nextColumns q K 0=12 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=6 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,_hB,_hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hcell := zero_reverse_cell 9 B z1 hy1 he1
  have hB4 : B=4 := by omega
  obtain ⟨C,_z2,s3,hs2,_hC,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[6,4,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,hB4]
  exact actual_six_four_any_impossible (t-1) K C e (by omega) he hpq

private theorem actual_three_zero_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[3,0,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 3 0 v d (by omega) hd hp (by
        intro q K ha hK hip
        by_cases ho : DecimalDigits.carry q K=0
        · exact ho
        · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
          have ho1 : DecimalDigits.carry q K=1 := by omega
          obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
            3 0 v (by decide) (by decide) q K ha hK ho1 hip
          obtain ⟨A,z,_s,_hs,_hA,hz,hy,hev,_tail⟩ := overflow_uncons htail
          have hbound := growing_output_bounds 3 1 0 A z (by decide) hz hy hev
          omega)
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,_hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := zero_output_cell B 0 1 z1 (by decide) hz1 hy1 he1
  have hB10 : B=10 := by omega
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,_hC,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hsmall : C+z2<10 := by
    unfold SevenColumn.carry at hy2
    omega
  have hCne : C≠9 := by
    intro h9
    have hz20 : z2=0 := by omega
    have hv9 : v=9 := by
      simpa only [h9,hz20,SevenColumn.lowDigit,Nat.reduceAdd,Nat.add_zero,
        Nat.reduceMod] using he2
    omega
  have hC1 : C+1<10 := by omega
  have hCbound : C≤1 := by
    simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hC1,
      Nat.mod_eq_of_lt hsmall] at he2
    omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[1,10,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,hB10]
  exact actual_one_ten_small_third_impossible (t-1) K C e
    (by omega) (by omega) he hpq

private theorem actual_six_zero_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[6,0,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 6 0 v d (by omega) hd hp (by
        intro q K ha hK hip
        by_cases ho : DecimalDigits.carry q K=0
        · exact ho
        · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
          have ho1 : DecimalDigits.carry q K=1 := by omega
          obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
            6 0 v (by decide) (by decide) q K ha hK ho1 hip
          obtain ⟨A,z,_s,_hs,_hA,hz,hy,hev,_tail⟩ := overflow_uncons htail
          have hbound := growing_output_bounds 6 1 0 A z (by decide) hz hy hev
          omega)
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,_hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := zero_output_cell B 0 0 z1 (by decide) hz1 hy1 he1
  have hB0 : B=0 := by omega
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,_hC,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := zero_reverse_cell v C z2 hy2 he2
  have hCbound : C≤4 := by omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[3,0,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,hB0]
  exact actual_three_zero_small_impossible (t-1) K C e
    (by omega) hCbound he hpq

private theorem actual_twelve_zero_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5≤L) (hv : v≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[12,0,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 12 0 v d (by omega) hd hp (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
        change nextColumns q K 0=12 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=6 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,_hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 := zero_output_cell B 0 0 z1 (by decide) hz1 hy1 he1
  have hB0 : B=0 := by omega
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,_hC,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := zero_reverse_cell v C z2 hy2 he2
  have hCbound : C≤8 := by omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[6,0,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,hB0]
  exact actual_six_zero_small_impossible (t-1) K C e
    (by omega) hCbound he hpq

private theorem actual_three_three_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hv : 1≤v) (hv8 : v≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[3,3,v]) : False := by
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
  have hK : 5≤K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 3 [3,3,v] ha (by omega) ho hip
    obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 3 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
    have h1 : B=11 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 3 B 0 1 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    obtain ⟨C,_z2,s3,hs2,_hC,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
    have hs3 : s3=[] := by cases tail2 <;> rfl
    have hprefix : wordPrefix q 3=[1,11,C] := by
      rw [hs0,hs1,hs2,hs3,h0.1,h1.1]
    have hq0 : q 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
    have hq1 : q 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
    have hp4 : wordPrefix q 4=[1,11,q 2,q 3] := by
      rw [prefix_four,hq0,hq1]
    exact (capSixFourteenAccepted% actual_one_large_second_impossible)
      (t-1) K 11 (q 2) (q 3) e hK (by decide) he hp4
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
      3 3 v (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,s1,hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
    have hs2 : s2=[] := by cases tail1 <;> rfl
    have terminal : ∃ z2, z2<2 ∧ SevenColumn.carry B z2=z1 := by
      cases tail1 with
      | nil terminal => exact terminal
    obtain ⟨z2,hz2,hy2⟩ := terminal
    have h12 : SevenColumn.lowDigit 12 z0=2+z0 := by
      unfold SevenColumn.lowDigit
      omega
    change 3=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 12 z0 at he0
    have hAres : 1=SevenColumn.lowDigit A 1+z0 := by omega
    obtain ⟨hAshape,hAlower⟩ := zero_residue_source A z0 z1 hA hz0 hz1 hy1 hAres
    have hrA : SevenColumn.carry (0+9*z0) z1=z0 := by
      simpa only [hAshape,Nat.zero_add] using hy1
    have hem : 0+v=SevenColumn.lowDigit B z0+
        SevenColumn.lowDigit (0+9*z0) z1 := by
      have he := he1
      rw [hAlower,hAshape] at he
      simpa only [Nat.zero_add] using he
    obtain ⟨_hBshape,_hBlower⟩ := growing_source_balance
      0 v z0 B z1 z2 hv hv8 hz0 hB hz1 hz2 hrA hem hy2
    have hB17 : B≤17 := by omega
    have hsegment : segment q 1 2=[A,B] := by
      rw [hs0,hs1,hs2]
    have hq1 : q 1=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsegment
    have hq2 : q 2=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsegment
    have hpq : wordPrefix q 3=[12,9*z0,B] := by
      rw [prefix_three,h0,hq1,hAshape,hq2]
    have hz0cases : z0=0 ∨ z0=1 := by omega
    rcases hz0cases with hzero | hone
    · have hpzero : wordPrefix q 3=[12,0,B] := by
        simpa only [hzero,Nat.mul_zero] using hpq
      exact actual_twelve_zero_small_impossible (t-1) K B e hK hB17 he hpzero
    · have hpone : wordPrefix q 3=[12,9,B] := by
        simpa only [hone,Nat.mul_one] using hpq
      exact actual_twelve_nine_any_impossible (t-1) K B e hK he hpone

private theorem actual_six_six_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hv : 11≤v) (hv17 : v≤17)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[6,6,v]) : False := by
  obtain ⟨e,K,he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    (capTThreeTwoAccepted% actual_nongrowing_three_relation)
      t L 6 6 v d (by omega) hd hp (by
        intro q K ha hK hip
        by_cases ho : DecimalDigits.carry q K=0
        · exact ho
        · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
          have ho1 : DecimalDigits.carry q K=1 := by omega
          obtain ⟨_h0,htail⟩ := (capTThreeTwoAccepted% growing_three_frame)
            6 6 v (by decide) (by decide) q K ha hK ho1 hip
          obtain ⟨A,z0,s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons htail
          obtain ⟨B,z1,_s2,_hs1,_hB,hz1,hy1,he1,_tail1⟩ := overflow_uncons tail0
          have h15 : SevenColumn.lowDigit 15 z0=5+z0 := by
            unfold SevenColumn.lowDigit
            omega
          change 6=SevenColumn.lowDigit A 1+SevenColumn.lowDigit 15 z0 at he0
          have hres : 1=SevenColumn.lowDigit A 1+z0 := by omega
          obtain ⟨hAshape,hAlower⟩ := zero_residue_source A z0 z1 hA hz0 hz1 hy1 hres
          have hrA : SevenColumn.carry (0+9*z0) z1=z0 := by
            simpa only [hAshape,Nat.zero_add] using hy1
          have hem : v=SevenColumn.lowDigit B z0+
              SevenColumn.lowDigit (0+9*z0) z1 := by
            have he := he1
            rw [hAlower,hAshape] at he
            simpa only [Nat.zero_add] using he
          have hbound := growing_output_bounds 0 z0 v B z1 hz0 hz1 hrA hem
          omega)
  obtain ⟨A,z0,s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=3 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 6 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,s3,hs2,_hC,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 := zero_reverse_cell v C z2 hy2 he2
  have hClo : 1≤C := by omega
  have hChi : C≤8 := by omega
  have hs3 : s3=[] := by cases tail2 <;> rfl
  have hpq : wordPrefix (columnSum e K) 3=[3,3,C] := by
    rw [hs0,hs1,hs2,hs3,h0.1,h1.1]
  exact actual_three_three_small_impossible (t-1) K C e
    (by omega) hClo hChi he hpq

private theorem actual_one_ten_nine_next_bound
    (t L b w : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,10,9+b,w]) : w≤b+10 := by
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
  · have hno := nongrowing_prefix q K 4 [1,10,9+b,w] ha (by omega) ho hip
    obtain ⟨A,z,_s,hs,hA,hz,hy,hev,_tail⟩ := nongrowing_uncons hno
    have h0 : A=0 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 1 A 0 0 z
        (by decide) (by decide) (by decide) hA (by decide) hz hy hev
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hpos := ha.2.1
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      1 10 (9+b) w (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z0,_s1,_hs0,hA,hz0,_hy0,he0,tail0⟩ := overflow_uncons htail
    obtain ⟨B,z1,_s2,_hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
    obtain ⟨C,z2,_s3,_hs2,_hC,hz2,hy2,he2,_tail2⟩ := overflow_uncons tail1
    obtain ⟨hA18,hz01,hAlower⟩ := ten_second_source A z0 z1 hA hz0 hz1 hy1 he0
    have hrA : SevenColumn.carry 18 z1=1 := by
      simpa only [hA18,hz01] using hy1
    have hem : 9+b=SevenColumn.lowDigit B 1+SevenColumn.lowDigit 18 z1 := by
      have h := he1
      rw [hAlower,hA18] at h
      exact h
    have h18 : SevenColumn.lowDigit 18 z1=8+z1 := by
      unfold SevenColumn.lowDigit
      omega
    have hres : b+1=SevenColumn.lowDigit B 1+z1 := by omega
    have hBshape : B=b+9*z1 ∧ SevenColumn.carry B 1=z1 := by
      have hbcases : b=0 ∨ b=1 := by omega
      rcases hbcases with rfl | rfl
      · simpa only [Nat.zero_add] using
          zero_residue_source B z1 z2 hB hz1 hz2 hy2 hres
      · exact growing_source_balance 9 1 1 B z1 z2
          (by decide) (by decide) (by decide) hB hz1 hz2 hrA hem hy2
    have hrB : SevenColumn.carry (b+9*z1) z2=z1 := by
      simpa only [hBshape.1] using hy2
    have hew : w=SevenColumn.lowDigit C z1+
        SevenColumn.lowDigit (b+9*z1) z2 := by
      have h := he2
      rw [hAlower,hBshape.2,hBshape.1] at h
      exact h
    exact (growing_output_bounds b z1 w C z2 hz1 hz2 hrB hew).2

private theorem nongrowing_three_one_alternative
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [3,1,2*b,11+5*b] s 0 0) :
    s=[1,10,9+b,15+2*b] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 3 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=10 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
    simpa using nongrowing_inverse_unique 1 B 0 1 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : C=9+b ∧ z2=1 ∧ SevenColumn.carry C 1=1 := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl | rfl
    · have hz := zero_output_cell C 1 1 z2 (by decide) hz2 hy2 he2
      exact ⟨by omega,by omega,hz.2.2⟩
    · simpa using nongrowing_inverse_unique 2 C 1 1 z2
        (by decide) (by decide) (by decide) hC (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3raw := nongrowing_inverse_unique (11+5*b) D 1 1 z3
    (by omega) (by omega) (by omega) hD (by decide) hz3 hy3 he3
  have h3 : D=15+2*b ∧ z3=b ∧ SevenColumn.carry D 1=1 := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl | rfl <;> simpa using h3raw
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem actual_three_one_alternative_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,1,2*b,11+5*b]) : False := by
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
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [3,1,2*b,11+5*b] ha (by omega) ho hip
    have hpq := nongrowing_three_one_alternative b hb _ hno
    have hbound := actual_one_ten_nine_next_bound (t-1) K b (15+2*b) e
      (by omega) hb he hpq
    omega
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      3 1 (2*b) (11+5*b) (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z,_s,_hs,_hA,hz,hy,hev,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 3 1 1 A z (by decide) hz hy hev
    omega

private theorem nongrowing_six_two_alternative
    (b : Nat) (hb : b<2) (s : List Nat)
    (h : NoOverflow [6,2,1+4*b,3+10*b] s 0 0) :
    s=[3,1,2*b,11+5*b] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=3 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 6 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : B=1 ∧ z1=0 ∧ SevenColumn.carry B 0=0 := by
    simpa using nongrowing_inverse_unique 2 B 0 0 z1
      (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2raw := nongrowing_inverse_unique (1+4*b) C 0 0 z2
    (by omega) (by omega) (by omega) hC (by decide) hz2 hy2 he2
  have h2 : C=2*b ∧ z2=1 ∧ SevenColumn.carry C 0=0 := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl | rfl <;> simpa using h2raw
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3raw := nongrowing_inverse_unique (3+10*b) D 0 1 z3
    (by omega) (by omega) (by omega) hD (by decide) hz3 hy3 he3
  have h3 : D=11+5*b ∧ z3=1 ∧ SevenColumn.carry D 0=1 := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl | rfl <;> simpa using h3raw
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem actual_six_two_alternative_impossible
    (t L b : Nat) (d : Nat → Nat) (hL : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,2,1+4*b,3+10*b]) : False := by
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
  · have hKL : K=L := by
      change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
      rw [if_pos ho] at hw
      exact hw
    have hno := nongrowing_prefix q K 4 [6,2,1+4*b,3+10*b] ha (by omega) ho hip
    have hpq := nongrowing_six_two_alternative b hb _ hno
    exact actual_three_one_alternative_impossible (t-1) K b e (by omega) hb he hpq
  · have hbit := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨_h0,htail⟩ := growing_four_frame
      6 2 (1+4*b) (3+10*b) (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨A,z,_s,_hs,_hA,hz,hy,hev,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 6 1 2 A z (by decide) hz hy hev
    omega

private theorem nongrowing_twelve_two_bits
    (a b : Nat) (ha : a<2) (hb : b<2) (s : List Nat)
    (h : NoOverflow [12,4+9*a,2+9*b,7] s 0 0) :
    s=[6,2+4*a,1+10*a+4*b,3+10*b] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A=6 ∧ z0=0 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 12 A 0 0 z0
      (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1raw := nongrowing_inverse_unique (4+9*a) B 0 0 z1
    (by omega) (by omega) (by omega) hB (by decide) hz1 hy1 he1
  have h1 : B=2+4*a ∧ z1=a ∧ SevenColumn.carry B 0=0 := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl <;> simpa using h1raw
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2raw := nongrowing_inverse_unique (2+9*b) C 0 a z2
    (by omega) (by omega) (by omega) hC (by decide) hz2 hy2 he2
  have h2 : C=1+10*a+4*b ∧ z2=b ∧ SevenColumn.carry C 0=a := by
    have hbcases : b=0 ∨ b=1 := by omega
    rcases hbcases with rfl | rfl
    · simpa [Nat.add_comm] using h2raw
    · have h2' : C=5+10*a ∧ z2=1 ∧ SevenColumn.carry C 0=a := by
        simpa [Nat.add_comm] using h2raw
      exact ⟨by omega,h2'.2.1,h2'.2.2⟩
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,z3,s4,hs3,hD,hz3,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  have h3raw := nongrowing_inverse_unique 7 D a b z3
    (by decide) (by decide) (by decide) hD ha hz3 hy3 he3
  have h3 : D=3+10*b ∧ z3=1-a ∧ SevenColumn.carry D a=b := by
    have hacases : a=0 ∨ a=1 := by omega
    rcases hacases with rfl | rfl <;> simpa [Nat.add_comm] using h3raw
  have hs4 : s4=[] := by cases tail3 <;> rfl
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1,h3.1]

private theorem actual_twelve_two_bits_impossible
    (t L a b : Nat) (d : Nat → Nat) (hL : 6≤L)
    (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[12,4+9*a,2+9*b,7]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hcols⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) hip
  change nextColumns q K 0=12 at hhead
  have ho := forward_head_gt_ten_nongrowing q K hq (by omega)
  have hKL : K=L := by
    change (if DecimalDigits.carry q K=0 then K else K+1)=L at hw
    rw [if_pos ho] at hw
    exact hw
  have hno := nongrowing_prefix q K 4 [12,4+9*a,2+9*b,7] hq (by omega) ho hip
  have hps := nongrowing_twelve_two_bits a b ha hb _ hno
  have hacases : a=0 ∨ a=1 := by omega
  rcases hacases with hzero | hone
  · have hpzero : wordPrefix q 4=[6,2,1+4*b,3+10*b] := by
      simpa only [hzero,Nat.mul_zero,Nat.add_zero] using hps
    exact actual_six_two_alternative_impossible (t-1) K b e (by omega) hb he hpzero
  · have hpone : wordPrefix q 4=[6,6,11+4*b,3+10*b] := by
      simpa only [hone,Nat.mul_one,Nat.reduceAdd] using hps
    have hq0 : q 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) hpone
    have hq1 : q 1=6 := congrArg (fun xs : List Nat => xs.getD 1 0) hpone
    have hq2 : q 2=11+4*b := congrArg (fun xs : List Nat => xs.getD 2 0) hpone
    have hp3 : wordPrefix q 3=[6,6,11+4*b] := by
      rw [prefix_three,hq0,hq1,hq2]
    exact actual_six_six_large_impossible (t-1) K (11+4*b) e
      (by omega) (by omega) (by omega) he hp3

private theorem three_seven_six_nine_seventeen_growing_source
    (s : List Nat) (h : OverflowTail [7,6,9,17] s 12 1 1) :
    ∃ a b, a<2 ∧ b<2 ∧ s=[4+9*a,2+9*b,7,9] := by
  obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,z1,_s2,hs1,hB,hz1,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,z2,_s3,hs2,hC,hz2,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z3,s4,hs3,_hD,hz3,hy3,he3,tail3⟩ := overflow_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  obtain ⟨hAshape,hAlower⟩ := growing_source_balance
    3 4 1 A z0 z1 (by decide) (by decide) (by decide) hA hz0 hz1 hy0 he0 hy1
  have hrA : SevenColumn.carry (4+9*z0) z1=z0 := by
    simpa only [hAshape] using hy1
  have hemB : 4+2=SevenColumn.lowDigit B z0+
      SevenColumn.lowDigit (4+9*z0) z1 := by
    have he := he1
    rw [hAlower,hAshape] at he
    exact he
  obtain ⟨hBshape,hBlower⟩ := growing_source_balance
    4 2 z0 B z1 z2 (by decide) (by decide) hz0 hB hz1 hz2 hrA hemB hy2
  have hrB : SevenColumn.carry (2+9*z1) z2=z1 := by
    simpa only [hBshape] using hy2
  have hemC : 2+7=SevenColumn.lowDigit C z1+
      SevenColumn.lowDigit (2+9*z1) z2 := by
    have he := he2
    rw [hAlower,hBlower,hBshape] at he
    exact he
  obtain ⟨_hCshape,hClower⟩ := growing_source_balance
    2 7 z1 C z2 z3 (by decide) (by decide) hz1 hC hz2 hz3 hrB hemC hy3
  have hbalC := (capSixFourteenAccepted% low_carry_sum) C z3
  rw [hy3] at hbalC
  have he3' : 17=SevenColumn.lowDigit D z2+SevenColumn.lowDigit C z3 := by
    simpa only [hAlower,hBlower,hClower] using he3
  have hDmod : SevenColumn.lowDigit D z2<10 := Nat.mod_lt _ (by decide)
  have hz2zero : z2=0 := by omega
  have hz3one : z3=1 := by omega
  have hCseven : C=7 := by omega
  have hDdigit : SevenColumn.lowDigit D 0=9 := by
    rw [hz2zero] at he3'
    have hCeight : SevenColumn.lowDigit C z3=8 := by
      rw [hCseven,hz3one]
      all_goals decide +kernel
    omega
  have hDnine : D=9 := by
    unfold SevenColumn.lowDigit at hDdigit
    omega
  refine ⟨z0,z1,hz0,hz1,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hAshape,hBshape,hCseven,hDnine]

theorem actual_three_seven_six_nine_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[3,7,6,9,17]) : False := by
  let u := columnSum d L
  have hu : Admissible L u := canonical_admissible _ _ _ hd
  have hu1 : u 1=7 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have hu4 : u 4=17 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL7 : 7≤L := by
    by_cases hwide : 7≤L
    · exact hwide
    · have hL6 : L=6 := by omega
      have href := hu.2.2.2.1 1 (by omega)
      rw [hL6] at href
      change u 1=u 4 at href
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
  have hK : 6≤K := by omega
  have hip := ((capSixFourteenAccepted% image_five) q K L d (by omega) hcols).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hno := nongrowing_prefix q K 5 [3,7,6,9,17] ha (by omega) ho hip
    obtain ⟨A,z0,_s1,hs0,hA,hz0,hy0,he0,tail0⟩ := nongrowing_uncons hno
    have h0 : A=1 ∧ z0=1 ∧ SevenColumn.carry A 0=0 := by
      simpa using nongrowing_inverse_unique 3 A 0 0 z0
        (by decide) (by decide) (by decide) hA (by decide) hz0 hy0 he0
    rw [h0.2.2,h0.2.1] at tail0
    obtain ⟨B,z1,s2,hs1,hB,hz1,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
    have h1 : B=13 ∧ z1=1 ∧ SevenColumn.carry B 0=1 := by
      simpa using nongrowing_inverse_unique 7 B 0 1 z1
        (by decide) (by decide) (by decide) hB (by decide) hz1 hy1 he1
    have hsource : wordPrefix q 5=A::B::s2 := by
      rw [hs0,hs1]
    have hq0 : q 0=A := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
    have hq1 : q 1=B := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
    have hp4 : wordPrefix q 4=[1,13,q 2,q 3] := by
      rw [prefix_four,hq0,hq1,h0.1,h1.1]
    exact (capSixFourteenAccepted% actual_one_large_second_impossible)
      (t-1) K 13 (q 2) (q 3) e (by omega) (by decide) he hp4
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    obtain ⟨h0,htail⟩ := (capSixFourteenAccepted% growing_five_frame)
      3 7 6 9 17 (by decide) (by decide) q K ha (by omega) ho1 hip
    obtain ⟨a,b,hab,hbb,hs⟩ := three_seven_six_nine_seventeen_growing_source _ htail
    have hq1 : q 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have hq2 : q 2=2+9*b := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    have hq3 : q 3=7 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
    have hp4 : wordPrefix q 4=[12,4+9*a,2+9*b,7] := by
      rw [prefix_four,h0,hq1,hq2,hq3]
    exact actual_twelve_two_bits_impossible (t-1) K a b e hK hab hbb he hp4

theorem actual_six_fourteen_thirteen_fifth_growing_only
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hcases⟩ :=
    actual_six_fourteen_thirteen_fifth_same_modes t L d hL hd hp
  rcases hcases with hng | hg
  · obtain ⟨_hKL,_hmode,hprefix,_htail⟩ := hng
    exact False.elim (actual_three_seven_six_nine_seventeen_impossible
      (t-1) K e (by omega) he hprefix)
  · exact ⟨ht,e,K,he,hage,hw,hcols,hg⟩

end CapActualThreeSevenSixNineSeventeenObstruction

#print axioms CapActualThreeSevenSixNineSeventeenObstruction.actual_three_seven_six_nine_seventeen_impossible
#print axioms CapActualThreeSevenSixNineSeventeenObstruction.actual_six_fourteen_thirteen_fifth_growing_only
