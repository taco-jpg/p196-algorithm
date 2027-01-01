import Lean
import P196.Actual196TwelveTwelveLowFifthRestriction

/-!
Actual head-three obstruction used by the retained selected-family ancestry.
The predecessor is the SAME canonical actual word at t-1.
The existing head-one obstruction and private arithmetic identities are referenced.
-/
namespace Actual196ThreeLargeSecondObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "threeLargeSecondAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwelveTwelveLowFifthRestriction
    (`Actual196TwelveTwelveLowFifthRestriction ++ n.getId)))

private theorem growing_head_three_next_upper
    (u z A : Nat) (hz : z<2)
    (he : A=SevenColumn.lowDigit u 1+SevenColumn.lowDigit 12 z) :
    A≤12 := by
  have hm : SevenColumn.lowDigit 12 z=2+z := by
    have hz01 : z=0 ∨ z=1 := by omega
    rcases hz01 with rfl|rfl <;> decide +kernel
  have hlow : SevenColumn.lowDigit u 1<10 := Nat.mod_lt _ (by decide)
  rw [hm] at he
  omega

private theorem nongrowing_three_large_second_source
    (A B C : Nat) (s : List Nat) (hA : 13≤A)
    (h : NoOverflow [3,A,B,C] s 0 0) :
    ∃ X Y Z, s=[1,X,Y,Z] ∧ 11≤X := by
  obtain ⟨A0,z0,s1,hs0,hA0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have h0 : A0=1 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simpa using nongrowing_inverse_unique 3 A0 0 0 z0
      (by decide) (by decide) (by decide) hA0 (by decide) hz0 hy0 he0
  rw [h0.2.2,h0.2.1] at tail0
  obtain ⟨X,z1,s2,hs1,_hX,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hbal0 := (threeLargeSecondAccepted% low_carry_sum) X 0
  have hbalz := (threeLargeSecondAccepted% low_carry_sum) X z1
  rw [hy1] at hbalz
  have hlarge : 11≤X := by omega
  obtain ⟨Y,_z2,s3,hs2,_hY,_hz2,_hy2,_he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨Z,_z3,s4,hs3,_hZ,_hz3,_hy3,_he3,tail3⟩ := nongrowing_uncons tail2
  have hs4 : s4=[] := by cases tail3 <;> rfl
  refine ⟨X,Y,Z,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0.1]

theorem actual_three_large_second_impossible
    (t L A : Nat) (d : Nat → Nat) (hL : 5≤L) (hA : 13≤A)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[3,A]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨previous,K,hprevious,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum previous K
  have ha : Admissible K q := canonical_admissible _ _ _ hprevious
  change nextWidth q K=L at hw
  have hmax : L≤K+1 := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  change columnSum d L 0=3 at h0
  change columnSum d L 1=A at h1
  have hp4 : wordPrefix (columnSum d L) 4=
      [3,A,columnSum d L 2,columnSum d L 3] := by
    change [columnSum d L 0,columnSum d L 1,
      columnSum d L 2,columnSum d L 3]=_
    rw [h0,h1]
  have hip := ((threeLargeSecondAccepted% image_four) q K L d
    (by omega) hcols).trans hp4
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4
      [3,A,columnSum d L 2,columnSum d L 3] ha hK ho hip
    obtain ⟨X,Y,Z,hs,hX⟩ := nongrowing_three_large_second_source
      A (columnSum d L 2) (columnSum d L 3) (wordPrefix q 4) hA hno
    exact (threeLargeSecondAccepted% actual_one_large_second_impossible)
      (t-1) K X Y Z previous (by omega) hX hprevious hs
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hframe := growing_four_frame 3 A
      (columnSum d L 2) (columnSum d L 3)
      (by decide) (by decide) q K ha hK ho1 hip
    obtain ⟨u,z,_rest,_hshape,_hu,hz,_hy,he,_tail⟩ :=
      overflow_uncons hframe.2
    have hupper := growing_head_three_next_upper u z A hz he
    omega

end Actual196ThreeLargeSecondObstruction

#print axioms Actual196ThreeLargeSecondObstruction.actual_three_large_second_impossible
