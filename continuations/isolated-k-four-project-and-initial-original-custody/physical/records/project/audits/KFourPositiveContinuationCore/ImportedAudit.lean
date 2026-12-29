import P196.Direct196Nongrowth.KFourPositiveContinuationCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
set_option autoImplicit false
set_option Elab.async false

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : NineCut B G U i) (h9 : B i=9) :
    NineCut B G U (i+1) ∧ G i=9 ∧ E i=0  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.nine_cut_continue B G E U i hC hi0 hi hs h9

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.nine_cut_continue

example (B G E : Nat → Nat) (U i : Nat)
    (hC : SameEdges B G E U) (hi0 : 0<i) (hi : i<U)
    (hs : NineCut B G U i) (hne : B i≠9) : NineExit B G E U i  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.nine_cut_depart B G E U i hC hi0 hi hs hne

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.nine_cut_depart

example (B G E : Nat → Nat) (U a n : Nat)
    (hC : SameEdges B G E U) (ha : 0<a) (hs : NineCut B G U a)
    (hroom : a+n≤U) (hband : ∀ k, a≤k → k<a+n → B k=9) :
    NineCut B G U (a+n) ∧ (∀ k, a≤k → k<a+n → E k=0)  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.nine_band_walk B G E U a n hC ha hs hroom hband

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.nine_band_walk

example (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hB0 : B 0=5)
    (hB2 : B 2=9) (hs : NineCut B G U 2) :
    ∃ j, 3≤j ∧ j<U ∧ (∀ k, 2≤k → k<j → B k=9) ∧
      (∀ k, 2≤k → k<j → E k=0) ∧ NineCut B G U j ∧ NineExit B G E U j  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.first_nine_departure B G E U hC hU hB0 hB2 hs

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.first_nine_departure

example (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 3≤U) (hB0 : B 0=5)
    (hB2 : B 2=9) (hs : NineCut B G U 2)
    (haE : Admissible (U+1) E) (hE0 : E 0=1) (hE1 : E 1=1)
    (hhigh : ∃ i, i<U+1 ∧ 10≤E i) :
    ∃ j k, 3≤j ∧ j<U ∧ 2*j+2≤U ∧
      (∀ r, 2≤r → r<j → B r=9) ∧
      (∀ r, 2≤r → r<j → E r=0) ∧
      NineCut B G U j ∧ NineExit B G E U j ∧
      j+1≤k ∧ k<U+1 ∧ 2*k<U+1 ∧ 10≤E k  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.first_nine_departure_before_high B G E U hC hU hB0 hB2 hs haE hE0 hE1 hhigh

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.first_nine_departure_before_high

example (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hroom : i+1<L)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0)
    (hql : carry q i=0) (hqb : backCarry q L i=0)
    (hfl : carry (row1 q L) i=0) (hfb : backCarry (row1 q L) L i=0)
    (hhl : carry (row2 q L) i=0) (h1 : q i=1)
    (hfinal : ∀ j, j<L → row3 q L j≤9) : q (i+1)≤3  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.one_reset_next_small q L i ha hroom hc0 hc1 hc2 hql hqb hfl hfb hhl h1 hfinal

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.one_reset_next_small

example (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 4≤U)
    (hBl : carry B 3=1) (hBb : backCarry B U 3=1)
    (hG2 : G 2=9) (hGl : carry G 3=1)
    (hGb : backCarry G U 2=1) : FourteenNext B G E U  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.fourteen_next B G E U hC hU hBl hBb hG2 hGl hGb

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.fourteen_next

example (B G E : Nat → Nat) (U : Nat)
    (hC : SameEdges B G E U) (hU : 4≤U)
    (hBl : carry B 3=1) (hBb : backCarry B U 3=0)
    (hG2 : G 2=10) (hGl : carry G 3=1)
    (hGb : backCarry G U 2=1) (hE : E 3≤3) : FifteenZeroNext B G E U  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.fifteen_zero_next B G E U hC hU hBl hBb hG2 hGl hGb hE

#print axioms Direct196Nongrowth.KFourPositiveContinuationCore.fifteen_zero_next


open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
set_option autoImplicit false
set_option Elab.async false

example (B G E : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.SameEdges B G E U

example (B G : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.NineCut B G U i

example (B G E : Nat → Nat) (U i : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.NineExit B G E U i

example (B G E : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.FourteenNext B G E U

example (B G E : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveContinuationCore.FifteenZeroNext B G E U

