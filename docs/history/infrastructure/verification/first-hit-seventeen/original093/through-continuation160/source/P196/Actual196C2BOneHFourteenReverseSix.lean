import P196.Actual196C2BOneHFourteenPredecessor
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-!
A direct application of the existing zero-low-nine theorem to the SAME
actual R -> H predecessor retained by the H-fourteen reduction.
The start is5: R5=9, lowerR6=0 and reverseR6=1. Therefore reverseH6=0.
This does not identify the carries of any later or returned word.
The original H-fourteen predecessor record and all input hypotheses are
unchanged. This is a conditional actual-orbit port restriction, not a
whole-branch exclusion. The imported generic theorem is reused with
zero new generic-proof credit. Native checking is pending.
-/
namespace Actual196C2BOneHFourteenReverseSix

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196C2BOneHFourteenPredecessor
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem same_fixed_lower_fourteen_reverse_six_zero
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameFixedLowerFourteenPredecessor t L d e K) :
    DecimalDigits.carry (columnSum d L) (L-6)=0 := by
  obtain ⟨hd,he,hK,_hL,_ht,hKL,_hw,hmap,hGrow,hprefix,hLow,_hReverse5,hReverse6⟩ :=
    history
  have hNine := congrArg (fun xs : List Nat => xs.getD 5 0) hprefix
  change columnSum e K 5=9 at hNine
  exact growing_zero_low_nine_output_reverse_zero
    (columnSum e K) (columnSum d L) K L 5
    (canonical_admissible _ _ _ he) (canonical_admissible _ _ _ hd)
    hKL.symm (by omega) hGrow hmap hNine hLow hReverse6

theorem actual_fixed_lower_fourteen_reverse_six_zero
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]) :
    DecimalDigits.carry (columnSum d L) (L-6)=0 := by
  obtain ⟨e,K,history⟩ := actual_fixed_lower_fourteen_incoming t L d hL hd hp
  exact same_fixed_lower_fourteen_reverse_six_zero t L K d e history

#print axioms same_fixed_lower_fourteen_reverse_six_zero
#print axioms actual_fixed_lower_fourteen_reverse_six_zero

end Actual196C2BOneHFourteenReverseSix
