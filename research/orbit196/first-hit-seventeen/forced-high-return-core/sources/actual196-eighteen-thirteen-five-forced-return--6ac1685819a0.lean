import P196.Actual196EighteenFourFiveFourObstruction
import P196.Actual196EighteenFourThirteenGrowingRefinement

/-! Composition of the low-first-bit obstruction with the unchanged SAME
actual refined frame. Every old field remains in previous. -/
namespace Actual196EighteenThirteenFiveForcedReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196EighteenFourThirteenGrowingRefinement
open Actual196EighteenFourFiveFourObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure EighteenThirteenFiveForcedFrame
    (t K v : Nat) (e : Nat → Nat) : Prop where
  previous : EighteenFourThirteenRefinedFrame t K v e
  «prefix» : wordPrefix (columnSum e K) 6=[18,13,5,4,9,16+v]
  earlier : EighteenThirteenFiveGrowingEarlierHistory t K v e

theorem refine_eighteen_thirteen_five_forced_frame
    (t K v : Nat) (e : Nat → Nat)
    (old : EighteenFourThirteenRefinedFrame t K v e) :
    EighteenThirteenFiveForcedFrame t K v e := by
  obtain ⟨a,b,_m,ha,_hb,_hm,hprefix,_ports⟩ := old.previous.ports
  have h2 : columnSum e K 2=5+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hb0 : b=0 := by
    have hthird := old.third
    omega
  have ha1 : a=1 := by
    by_cases ha0 : a=0
    · have hp4 := congrArg (fun xs : List Nat => xs.take 4) hprefix
      change wordPrefix (columnSum e K) 4=[18,4+9*a,5+9*b,4] at hp4
      have hpLow : wordPrefix (columnSum e K) 4=[18,4,5,4] := by
        simpa only [ha0,hb0,Nat.mul_zero,Nat.add_zero] using hp4
      exact False.elim (actual_eighteen_four_five_four_impossible
        t K e (by have hwide := old.width; omega) old.actual hpLow)
    · omega
  have hpHigh : wordPrefix (columnSum e K) 6=[18,13,5,4,9,16+v] := by
    simpa only [ha1,hb0,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hprefix
  have hfirst : columnSum e K 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hpHigh
  exact ⟨old,hpHigh,old.high_return hfirst⟩

theorem eighteen_thirteen_five_forced_preserves
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenThirteenFiveForcedFrame t K v e) :
    EighteenFourThirteenRefinedFrame t K v e := h.previous

theorem eighteen_thirteen_five_forced_earlier
    (t K v : Nat) (e : Nat → Nat)
    (h : EighteenThirteenFiveForcedFrame t K v e) :
    EighteenThirteenFiveGrowingEarlierHistory t K v e := h.earlier

#print axioms refine_eighteen_thirteen_five_forced_frame
#print axioms eighteen_thirteen_five_forced_preserves
#print axioms eighteen_thirteen_five_forced_earlier

end Actual196EighteenThirteenFiveForcedReturn
