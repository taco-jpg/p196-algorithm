import Lean
import P196.Actual196OneEightNineTwelveObstruction

/-!
Two actual predecessor obstructions for the connected common low-nine return.
Every nongrowing and growing case uses the SAME canonical orbit predecessor.
Accepted inverse uniqueness, growing source balances, head-one obstruction
transport and the eleven-eighteen guard are reused through exact interfaces.
No inverse enumeration or new forward invariant is introduced.
-/
namespace Actual196CommonLowNinePredecessorObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "commonLowNineGuard%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OneEightNineTwelveObstruction
    (`Actual196OneEightNineTwelveObstruction ++ n.getId)))

private theorem one_five_eighteen_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [5,18,U] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 4 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  have hb := growing_output_bounds 4 u 18 B v hu hv hy1 he1
  omega

private theorem one_seven_one_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [7,1,U] s 10 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,_s2,_hs1,_hB,hv,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 6 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  have hb := growing_output_bounds 6 u 1 B v hu hv hy1 he1
  omega

private theorem two_fourteen_two_growing_false
    (U : Nat) (s : List Nat)
    (h : OverflowTail [14,2,U] s 11 1 1) : False := by
  obtain ⟨A,u,_s1,_hs0,_hA,hu,hy0,he0,_tail0⟩ := overflow_uncons h
  have hb := growing_output_bounds 2 1 14 A u (by decide) hu hy0 he0
  omega

private theorem five_eight_five_high_growing_false
    (U : Nat) (hU : 13≤U) (s : List Nat)
    (h : OverflowTail [8,5,U] s 14 1 1) : False := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,_s3,_hs2,_hC,hw,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 5 3 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 3 2 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  have hBn : SevenColumn.carry B (SevenColumn.carry A 1)=v := by
    rw [hAlow]
    exact hBlow
  rw [hBn,hBeq] at he2
  rw [hBeq] at hy2
  have hb := growing_output_bounds 2 v U C w hv hw hy2 he2
  omega

private theorem two_eleven_seventeen_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [2,11,17,U] s 0 0) :
    ∃ D, s=[1,5,18,D] := by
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
  have h2 : A2=18 ∧ z2=1 ∧ SevenColumn.carry A2 0=1 := by
    simpa using nongrowing_inverse_unique 17 A2 0 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem five_three_fifteen_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [5,3,15,U] s 0 0) :
    ∃ D, s=[2,11,17,D] := by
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
  have h2 : A2=17 ∧ z2=0 ∧ SevenColumn.carry A2 1=1 := by
    simpa using nongrowing_inverse_unique 15 A2 1 1 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem two_fourteen_two_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [2,14,2,U] s 0 0) :
    ∃ D, s=[1,7,1,D] := by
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
  obtain ⟨A2,z2,s3,hs2,hA2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have h2 : A2=1 ∧ z2=0 ∧ SevenColumn.carry A2 0=0 := by
    simpa using nongrowing_inverse_unique 2 A2 0 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem five_eight_five_nongrowing_source
    (U : Nat) (s : List Nat)
    (h : NoOverflow [5,8,5,U] s 0 0) :
    ∃ D, s=[2,14,2,D] := by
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
  have h2 : A2=2 ∧ z2=0 ∧ SevenColumn.carry A2 1=0 := by
    simpa using nongrowing_inverse_unique 5 A2 1 0 z2
      (by decide) (by decide) (by decide) hA2 (by decide) hz2 hy2 he2
  rw [h2.2.2,h2.2.1] at tail2
  obtain ⟨D,_z3,s4,hs3,_hD,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨D,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1,h1.1,h2.1]
  all_goals rfl

private theorem actual_two_eleven_seventeen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,11,17,U]) : False := by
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
  have hip := (image_four q K L d (by omega) hmap).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [2,11,17,U] ha (by omega) ho hip
    obtain ⟨D,hs⟩ := two_eleven_seventeen_nongrowing_source U _ hno
    exact (nineTwelveReturn% actual_one_four_dead)
      5 18 D (one_five_eighteen_growing_false D) (t-1) K e (by omega) he hs
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hf := growing_four_frame 2 11 17 U (by decide) (by decide)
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
    exact (commonLowNineGuard% actual_eleven_eighteen_impossible)
      (t-1) K (q 2) (q 3) e hK he hpq

private theorem actual_two_fourteen_two_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,14,2,U]) : False := by
  obtain ⟨e,K,he,hKL,_hwidth,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation
      t L 2 14 2 U d hL hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 2 [14,2,U] (by decide) (by decide)
          (two_fourteen_two_growing_false U) q K ha hK hip)
  obtain ⟨D,hs⟩ := two_fourteen_two_nongrowing_source U _ hno
  exact (nineTwelveReturn% actual_one_four_dead)
    7 1 D (one_seven_one_growing_false D) (t-1) K e (by omega) he hs

theorem actual_five_three_fifteen_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,3,15,U]) : False := by
  obtain ⟨e,K,he,hKL,_hwidth,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation
      t L 5 3 15 U d (by omega) hd hp (by
        intro q K ha hK hip
        exact (kOneReturnAccepted% forward_small_second_nongrowing)
          5 3 [15,U] (by decide) (by decide) (by decide) q K ha hK hip)
  obtain ⟨D,hs⟩ := five_three_fifteen_nongrowing_source U _ hno
  exact actual_two_eleven_seventeen_impossible (t-1) K D e (by omega) he hs

theorem actual_five_eight_five_high_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 6≤L) (hU : 13≤U)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,8,5,U]) : False := by
  obtain ⟨e,K,he,hKL,_hwidth,_hmap,_ho,hno⟩ :=
    actual_nongrowing_four_relation
      t L 5 8 5 U d (by omega) hd hp (by
        intro q K ha hK hip
        exact short_forward_nongrowing 5 [8,5,U] (by decide) (by decide)
          (five_eight_five_high_growing_false U hU) q K ha hK hip)
  obtain ⟨D,hs⟩ := five_eight_five_nongrowing_source U _ hno
  exact actual_two_fourteen_two_impossible (t-1) K D e (by omega) he hs

end Actual196CommonLowNinePredecessorObstruction

#print axioms Actual196CommonLowNinePredecessorObstruction.actual_five_three_fifteen_impossible
#print axioms Actual196CommonLowNinePredecessorObstruction.actual_five_eight_five_high_impossible
