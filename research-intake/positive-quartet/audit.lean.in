import P196.Direct196Nongrowth.KFourPositiveQuartetCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveQuartetCore
set_option autoImplicit false
set_option Elab.async false

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hBl : carry B i=1) (hBb : backCarry B U i=1)
    (hGprev : G (i-1)=11) (hGl : carry G i=1)
    (hGb : backCarry G U (i-1)=1)
    (hReset : ResetGuard E (U+1) (i-1)) (hEprev : E (i-1)=2) :
    (4≤E i ∧ E i≠5 ∧ E i≠6) ∧ FifteenOneNext B G E U i  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.fifteen_one_following B G E U i hC hi0 hi hBl hBb hGprev hGl hGb hReset hEprev

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.fifteen_one_following

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hBl : carry B i=1) (hBb : backCarry B U i=0)
    (hGprev : G (i-1)=12) (hGl : carry G i=1)
    (hGb : backCarry G U (i-1)=1)
    (hReset : ResetGuard E (U+1) (i-1)) (hEprev : E (i-1)=3) :
    E i≠9 ∧ SixteenNext B G E U i  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.sixteen_following B G E U i hC hi0 hi hBl hBb hGprev hGl hGb hReset hEprev

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.sixteen_following

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : MiddleNineCut G U i) (h9 : G i=9) :
    MiddleNineCut G U (i+1) ∧ E i=0 ∧
      SourcePhaseCell (carry B i) (backCarry B U i) (B i)
        (carry B (i+1)) (backCarry B U (i+1))  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_continue B G E U i hC hi0 hi hs h9

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_continue

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : MiddleNineCut G U i) (hne : G i≠9) : MiddleNineExit B G E U i  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_depart B G E U i hC hi0 hi hs hne

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_depart

example (B G E : Nat → Nat) (U a n : Nat)
    (hC : SameEdges B G E U) (ha : 0<a) (hs : MiddleNineCut G U a)
    (hroom : a+n≤U) (hband : ∀ k, a≤k → k<a+n → G k=9) :
    MiddleNineCut G U (a+n) ∧
      (∀ k, a≤k → k<a+n → E k=0 ∧
        SourcePhaseCell (carry B k) (backCarry B U k) (B k)
          (carry B (k+1)) (backCarry B U (k+1)))  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_walk B G E U a n hC ha hs hroom hband

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.middle_nine_walk

example (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hG0 : G 0=10)
    (hs : MiddleNineCut G U 2) (haE : Admissible (U+1) E)
    (hE0 : E 0=1) (hE1 : E 1=1)
    (hhigh : ∃ i, i<U+1 ∧ 10≤E i) : MiddleNineDepartureBeforeHigh B G E U  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.first_middle_departure_before_high B G E U hC hU hG0 hs haE hE0 hE1 hhigh

#print axioms Direct196Nongrowth.KFourPositiveQuartetCore.first_middle_departure_before_high

example (B G E : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.StepPorts B G E U i

example (b r g a l v : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.FifteenOneCases b r g a l v

example (B G E : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.FifteenOneNext B G E U i

example (b r g s a bl gl v : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.SixteenCases b r g s a bl gl v

example (B G E : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.SixteenNext B G E U i

example (G : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.MiddleNineCut G U i

example (a b x an bn : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.SourcePhaseCell a b x an bn

example (a b x an bn g : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.SourcePhaseExit a b x an bn g

example (B G E : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.MiddleNineExit B G E U i

example (B G E : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveQuartetCore.MiddleNineDepartureBeforeHigh B G E U

