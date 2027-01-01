import Lean
import P196.Actual196FifteenZeroSixteenLowReturnObstruction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame

/-!
A connected actual-history obstruction for the high-fourth continuation.
Every predecessor is the SAME canonical orbit predecessor. The head-ten
growing source-nine case is retained and excluded by its own next emission.
Existing predecessor, four-column transport and growing balance utilities
are called through their exact accepted interfaces and receive no new credit.
-/
namespace Actual196OneEightNineTwelveObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineTwelveReturn%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenLowReturnObstruction
    (`Actual196FifteenZeroSixteenLowReturnObstruction ++ n.getId)))

macro "nineTwelveHead%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196CommonSourceHeadEighteenGrowingFrame
    (`Actual196CommonSourceHeadEighteenGrowingFrame ++ n.getId)))

private theorem nongrowing_eighteen_reverse_one_false
    (A z : Nat) (hA : A<19) (hz : z<2)
    (hy : SevenColumn.carry A z=1)
    (he : 18=SevenColumn.lowDigit A 0+SevenColumn.lowDigit A z) : False := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit,Nat.add_zero] at hy he
  omega

private theorem actual_eleven_eighteen_impossible
    (t L U V : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,18,U,V]) : False := by
  obtain ⟨e,K,_he,_hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 11 18 U V d hL hd hp (by
        intro q K ha _hK hip
        have hh : nextColumns q K 0=11 :=
          congrArg (fun xs : List Nat => xs.headD 0) hip
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons hno
  have h0 : A=5 ∧ z=1 ∧ SevenColumn.carry A 0=0 := by
    simpa using nongrowing_inverse_unique 11 A 0 0 z
      (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  exact nongrowing_eighteen_reverse_one_false B w hB hw hy1 he1

private theorem one_five_seventeen_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [5,17,U] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 4 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  have hb := growing_output_bounds 4 u 17 B v hu hv hy1 he1
  omega

private theorem one_seven_zero_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [7,0,U] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 6 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  have hb := growing_output_bounds 6 u 0 B v hu hv hy1 he1
  omega

private theorem two_fourteen_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [14,0,U] s 11 1 1) : False := by
  obtain ⟨A,u,_s1,_hs0,_hA,hu,hy0,he0,_tail0⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 14 A u (by decide) hu hy0 he0
  omega

private theorem five_eight_one_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [8,1,U] s 14 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 3 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  have hb := growing_output_bounds 3 u 1 B v hu hv hy1 he1
  omega

private theorem two_fourteen_zero_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [2,14,0,U] s 0 0) :
    ∃ D, s=[1,7,0,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=7 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 14 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,_hA2,_hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=0 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    exact (kOneReturnAccepted% nongrowing_zero_zero) A2 z2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem five_eight_one_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [5,8,1,U] s 0 0) :
    ∃ D, s=[2,14,0,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=2 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=14 ∧ z1=0 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 8 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=0 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 1 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem two_eleven_fifteen_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [2,11,15,U] s 0 0) :
    ∃ D, s=[1,5,17,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=5 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=17 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 15 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem five_three_eleven_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [5,3,11,U] s 0 0) :
    ∃ D, s=[2,11,15,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=2 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=11 ∧ z1=1 ∧ SevenColumn.carry A1 0=1 := by
    simpa using nongrowing_inverse_unique 3 A1 0 1 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=15 ∧ z2=0 ∧ SevenColumn.carry A2 1=1 := by
    simpa using nongrowing_inverse_unique 11 A2 1 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem ten_seven_two_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [10,7,2,U] s 0 0) :
    ∃ D, s=[5,3,11,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=5 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=3 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 7 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=11 ∧ z2=0 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 2 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem ten_sixteen_two_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [10,16,2,U] s 0 0) :
    ∃ D, s=[5,8,1,D] := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=5 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨A1,z1,s2,hs1,hA1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have h1 : A1=8 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simpa using nongrowing_inverse_unique 16 A1 0 0 z1
      (by decide) (by decide) (by decide) hA1 (by decide) hz1 hy1 he1
  rw [h1.2.2,h1.2.1] at tail1
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=1 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 2 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]

private theorem actual_two_fourteen_zero_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,0,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 2 14 0 U d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [14,0,U] (by decide) (by decide)
          (two_fourteen_growing_false U) q K ha hK hip)
  obtain ⟨D,hs⟩ := two_fourteen_zero_nongrowing_source U _ hno
  exact (nineTwelveReturn% actual_one_four_dead)
    7 0 D (one_seven_zero_growing_false D) (t-1) K e (by omega) he hs

private theorem actual_five_eight_one_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,8,1,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 5 8 1 U d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 5 [8,1,U] (by decide) (by decide)
          (five_eight_one_growing_false U) q K ha hK hip)
  obtain ⟨D,hs⟩ := five_eight_one_nongrowing_source U _ hno
  exact actual_two_fourteen_zero_impossible (t-1) K D e (by omega) he hs

private theorem actual_two_eleven_fifteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,15,U]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  have hip := ((kOneReturnAccepted% image_four) q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [2,11,15,U] ha (by omega) ho hip
    obtain ⟨D,hs⟩ := two_eleven_fifteen_nongrowing_source U _ hno
    exact (nineTwelveReturn% actual_one_four_dead)
      5 17 D (one_five_seventeen_growing_false D) (t-1) K e (by omega) he hs
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hf := growing_four_frame 2 11 15 U (by decide) (by decide)
      q K ha (Nat.le_trans (by decide : 4≤5) hK) ho1 hip
    obtain ⟨A,u,s1,hs0,hA,hu,_hy0,he0,tail0⟩ := overflow_uncons hf.2
    obtain ⟨_B,v,_s2,_hs1,_hB,hv,hy1,_he1,_tail1⟩ := overflow_uncons tail0
    have hm : SevenColumn.lowDigit 11 u=1+u := by
      change (11+u)%10=1+u
      omega
    rw [hm] at he0
    have hlow : SevenColumn.lowDigit A 1<10 := Nat.mod_lt _ (by decide)
    have hu1 : u=1 := by omega
    have hlo : SevenColumn.lowDigit A 1=9 := by omega
    have hyr : SevenColumn.carry A v=1 := hy1.trans hu1
    obtain ⟨hA18,_hlA⟩ :=
      (nineTwelveReturn% low_one_nine_reverse_one) A v hA hv hyr hlo
    have hq1 : q 1=A := congrArg (fun xs : List Nat => xs.headD 0) hs0
    have hpq : wordPrefix q 4=[11,18,q 2,q 3] := by
      rw [prefix_four,hf.1,hq1,hA18]
    exact actual_eleven_eighteen_impossible (t-1) K (q 2) (q 3) e hK he hpq

private theorem actual_five_three_eleven_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,3,11,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 5 3 11 U d (by omega) hd hp (by
        intro q K ha hK hip
        exact (kOneReturnAccepted% forward_small_second_nongrowing)
          5 3 [11,U] (by decide) (by decide) (by decide) q K ha hK hip)
  obtain ⟨D,hs⟩ := five_three_eleven_nongrowing_source U _ hno
  exact actual_two_eleven_fifteen_impossible (t-1) K D e (by omega) he hs

private theorem ten_seven_two_growing_false
    (a U : Nat) (ha : a<2) (s : List Nat)
    (h : OverflowTail [7+9*a,2,U] s 9 0 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  have hu1 : u=1 := by
    simp only [SevenColumn.carry] at hy0
    omega
  rw [hu1] at he0
  simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add] at he0
  have hlow : A%10<10 := Nat.mod_lt _ (by decide)
  have ha0 : a=0 := by omega
  have hA17 : A=17 := by
    rw [hu1] at hy1
    simp only [SevenColumn.carry] at hy1
    omega
  have hlA : SevenColumn.carry A 0=1 := by
    rw [hA17]
    all_goals decide +kernel
  rw [hlA,hA17] at he1
  have hm : SevenColumn.lowDigit 17 v=7+v := by
    change (17+v)%10=7+v
    omega
  rw [hm] at he1
  have _selected_bit := And.intro ha ha0
  omega

private theorem forward_ten_seven_two_nongrowing
    (a U : Nat) (ha : a<2)
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q) (hK : 4≤K)
    (hp : wordPrefix (nextColumns q K) 4=[10,7+9*a,2,U]) :
    DecimalDigits.carry q K=0 := by
  by_cases ho : DecimalDigits.carry q K=0
  · exact ho
  · have hb := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hhead : nextColumns q K 0=10 :=
      congrArg (fun xs : List Nat => xs.headD 0) hp
    have hemit := folded_emission_overflow q K 0 hq.1 ho1
    have hout : nextColumns q K 0=1+SevenColumn.lowDigit (q 0) 0 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0<19 := by
      have hh := hq.2.2.1 0 hq.1
      omega
    have hq9 : q 0=9 := by
      simp only [SevenColumn.lowDigit] at hout
      omega
    have htail := actual_overflowTail q K 1 3 hq (by decide) hK ho1
    have hidx : K-1+1=K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 3=[7+9*a,2,U] at hrest
    rw [hrest,hq9] at htail
    have hl : SevenColumn.carry 9 0=0 := by decide
    rw [hl] at htail
    exact False.elim (ten_seven_two_growing_false a U ha _ htail)

private theorem actual_ten_bit_second_two_impossible
    (t L a U : Nat) (d : Nat → Nat) (hL : 6≤L) (ha : a<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[10,7+9*a,2,U]) : False := by
  obtain ⟨e,K,he,hKL,hno⟩ :=
    (kOneReturnAccepted% actual_nongrowing_four_relation)
      t L 10 (7+9*a) 2 U d (by omega) hd hp
      (forward_ten_seven_two_nongrowing a U ha)
  have hcases : a=0 ∨ a=1 := by omega
  rcases hcases with rfl | rfl
  · change NoOverflow [10,7,2,U] _ 0 0 at hno
    obtain ⟨D,hs⟩ := ten_seven_two_nongrowing_source U _ hno
    exact actual_five_three_eleven_impossible (t-1) K D e (by omega) he hs
  · change NoOverflow [10,16,2,U] _ 0 0 at hno
    obtain ⟨D,hs⟩ := ten_sixteen_two_nongrowing_source U _ hno
    exact actual_five_eight_one_impossible (t-1) K D e (by omega) he hs
private theorem one_eight_nine_twelve_growing_source
    (s : List Nat) (h : OverflowTail [8,9,12] s 10 1 1) :
    ∃ a, a<2 ∧ s=[7+9*a,2,9] := by
  obtain ⟨A,u,s1,hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 7 2 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  have hBn : SevenColumn.carry B (SevenColumn.carry A 1)=v := by
    rw [hAlow]
    exact hBlow
  rw [hBn,hBeq] at he2
  have htop := (nineTwelveHead% growing_top_source_nine)
    2 v C w n (by decide) (by decide) hv hC hw hn he2 hy3
  have hB2 : B=2 := by simpa [htop.1] using hBeq
  have hC9 : C=9 := htop.2.2.1
  have hs3 : s3=[] := by cases tail2 <;> rfl
  refine ⟨u,hu,?_⟩
  rw [hs0,hs1,hs2,hs3,hAeq,hB2,hC9]

theorem actual_one_eight_nine_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,8,9,12]) : False := by
  have h1 : columnSum d L 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 : columnSum d L 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 : columnSum d L 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have hc : L=5 ∨ L=6 := by omega
      rcases hc with hfive | hsix
      · have hs := columnSum_symmetric d L 1 (by omega)
        have hi : L-1-1=3 := by omega
        rw [hi] at hs
        omega
      · have hs := columnSum_symmetric d L 2 (by omega)
        have hi : L-1-2=3 := by omega
        rw [hi] at hs
        omega
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.headD 0) hp
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK6 : 6≤K := by omega
  have hip := ((kOneReturnAccepted% image_four) q K L d (by omega) hmap).trans hp
  have hf := growing_four_frame 1 8 9 12 (by decide) (by decide)
    q K ha (by omega) ho hip
  obtain ⟨a,hab,hs⟩ := one_eight_nine_twelve_growing_source _ hf.2
  have hq1 : q 1=7+9*a := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have hq2 : q 2=2 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  have hq3 : q 3=9 := congrArg (fun xs : List Nat => xs.getD 2 0) hs
  have hpq : wordPrefix q 4=[10,7+9*a,2,9] := by
    rw [prefix_four,hf.1,hq1,hq2,hq3]
  exact actual_ten_bit_second_two_impossible (t-1) K a 9 e hK6 hab he hpq

end Actual196OneEightNineTwelveObstruction

#print axioms Actual196OneEightNineTwelveObstruction.actual_one_eight_nine_twelve_impossible
