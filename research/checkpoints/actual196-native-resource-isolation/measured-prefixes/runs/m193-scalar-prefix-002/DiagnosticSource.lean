import P196.Actual196TwoFourteenPZeroWidthBoundary

/-! A supplied actual [1,10,18,U] history is refined on its original two predecessors.
The CP152/153 selections and their proofs are imported unchanged. -/
namespace P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAZero
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open Actual196TwoFourteenPZeroWidthBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def SelectedFourth (U : Nat) : Prop :=
  U=11 ∨ U=12 ∨ U=13 ∨ U=17 ∨ U=18

def IncomingFourthCases (U a y v : Nat) : Prop :=
  (U=11 ∧ a=0 ∧ y=1 ∧ v=0) ∨
  (U=11 ∧ a=1 ∧ y=5 ∧ v=1) ∨
  (U=12 ∧ a=0 ∧ y=1 ∧ v=1) ∨
  (U=12 ∧ a=1 ∧ y=6 ∧ v=0) ∨
  (U=13 ∧ a=0 ∧ y=2 ∧ v=0) ∨
  (U=13 ∧ a=1 ∧ y=6 ∧ v=1) ∨
  (U=17 ∧ a=0 ∧ y=4 ∧ v=0) ∨
  (U=17 ∧ a=1 ∧ y=8 ∧ v=1) ∨
  (U=18 ∧ a=1 ∧ y=9 ∧ v=0)

/- Resource isolation: this arithmetic lemma has only ordinary Nat
parameters. The original physical proof supplies its exact SAME-row equation. -/
private theorem growing_fourth_scalar
    (x n U : Nat) (hx : x≤18) (hn : n≤1) (hU : 11≤U)
    (emission : U=(x+1)%10+(18+(x+n)/10)%10) :
    (x+1)/10=(x+n)/10 ∧ x+9=U+9*((x+1)/10) := by
  revert emission
  by_cases small : x≤8
  · have low : (x+1)/10=0 := by omega
    have high : (x+n)/10=0 := by omega
    have digit : (x+1)%10=x+1 := by omega
    intro emission
    rw [high,digit] at emission
    change U=x+1+8 at emission
    refine ⟨by rw [low,high],?_⟩
    rw [low]
    omega
  · by_cases nine : x=9
    · subst x
      intro emission
      have bound : (18+(9+n)/10)%10<10 := Nat.mod_lt _ (by decide)
      change U=0+(18+(9+n)/10)%10 at emission
      omega
    · have large : 10≤x := by omega
      have low : (x+1)/10=1 := by omega
      have high : (x+n)/10=1 := by omega
      have digit : (x+1)%10+10=x+1 := by omega
      intro emission
      rw [high] at emission
      change U=(x+1)%10+9 at emission
      refine ⟨by rw [low,high],?_⟩
      rw [low]
      omega

#check growing_fourth_scalar

end P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
