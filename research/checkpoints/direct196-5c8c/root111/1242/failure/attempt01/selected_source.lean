import Lean
import P196.Direct196Overflow.BSixTwoOneObstruction

/-! SOURCE_ONLY_UNCOMPILED. The new live FwdW3 deletion1242 is justified
at every actual time: its SAME nongrowing source has prefix621, which is
already Lean verified impossible. The original621 proof is reused directly.
No width, time or fourth-coefficient premise is added to the public theorem.
-/
namespace Direct196Overflow.BTwelveFourTwoObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196FourteenSourceNineReturnSlice (prefix_three)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation mode_twelve_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "twelveFourTwoCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "twelveFourTwoInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "twelveFourTwoRoomFive" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_room_five_of_three))
open Lean in
macro "twelveFourTwoPrefixFour" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four))

theorem actual_twelve_four_two_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,4,2]) : False := by
  have room := twelveFourTwoRoomFive t n 12 4 2 d can head (by decide) (by decide)
  have head4 := twelveFourTwoPrefixFour (columnSum d n) 12 4 2 head
  obtain ⟨r,R,canR,width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 4 2 (columnSum d n 3) d room can head4
      (mode_twelve_four 4 2 (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=4 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=2 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell0 := twelveFourTwoCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := twelveFourTwoInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := twelveFourTwoCell q R 1 0 0 4 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := twelveFourTwoInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := twelveFourTwoCell q R 2 0 0 2 ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := twelveFourTwoInverse _ _ _ _ _ _ cell2
    (by decide) (by decide) (by decide) (by decide)
  have source : wordPrefix q 3=[6,2,1] := by rw [prefix_three,q0,q1,q2]
  exact BSixTwoOneObstruction.actual_six_two_one_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BTwelveFourTwoObstruction.actual_twelve_four_two_impossible
end Direct196Overflow.BTwelveFourTwoObstruction
