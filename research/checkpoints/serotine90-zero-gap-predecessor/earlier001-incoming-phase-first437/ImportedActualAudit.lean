import P196.Direct196Nongrowth.Earlier001ActualIncomingPhases

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier001SecondColumn
open P196.Direct196Nongrowth.Earlier001NineThirdColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T-6)) p L)
    (hg : Canonical (orbit 196 (T-3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 2)
    (hcU : carry (columnSum p L) L = 0)
    (hcV : carry (nextColumns (columnSum p L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 1)
    (hG0 : columnSum g W 0 = 10)
    (hG1 : columnSum g W 1 = 9)
    (hG2 : columnSum g W 2 = 9) :
    (
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    (
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v L
    let gRaw := nextColumns r L
    ((
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (gRaw 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
    ) ∧
    ThirdEquations u v r gRaw L ∧ r 1=9 ∧
    carry v (L-2)=1 ∧ carry r (L-2)=1 ∧ gRaw 2≤9 ∧
    ((u 1=4 ∧ v 1=9 ∧ carry v 2=0 ∧ carry u (L-2)=1 ∧
        FourThirdProfiles (u 2) (v 2) (r 2) (gRaw 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=9 ∨ u 2=14 ∨ u 2=17 ∨ u 2=18) ∧ (gRaw 2≤5 ∨ gRaw 2=9)) ∨
     (u 1=7 ∧ v 1=14 ∧ carry v 2=1 ∧ carry u (L-2)=0 ∧
        SevenThirdProfiles (u 2) (v 2) (r 2) (gRaw 2)
          (carry u (L-3)) (carry v (L-3)) (carry r (L-3)) ∧
        (u 2=7 ∨ u 2=8 ∨ u 2=9)))) ∧
    r 2=9 ∧ carry r (L-3)=1 ∧
    ((u 1=4 ∧ u 2=9 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=14 ∧ v 2=9 ∧ carry u (L-3)=1 ∧ carry v (L-3)=1) ∨
     (u 1=4 ∧ u 2=17 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=1) ∨
     (u 1=7 ∧ u 2=7 ∧ v 2=14 ∧ carry u (L-3)=0 ∧ carry v (L-3)=0))
    ) ∧
    (
    let u := columnSum p L
    ∃ a N,
      Canonical (orbit 196 (T-7)) a N ∧
      nextWidth (columnSum a N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum a N) N i = u i) ∧
      ((u 1 = 7 ∧ u 2 = 7) →
        carry (columnSum a N) N = 1 ∧ L = N+1) ∧
      ((u 1 = 4 ∧ (u 2 = 14 ∨ u 2 = 17)) →
        carry (columnSum a N) N = 0 ∧ L = N)
    ) := by
  exact P196.Direct196Nongrowth.Earlier001ActualIncomingPhases.actual196001_nine_nine_incoming_phases
    T L W p g hT hp hg hL hu0 hcU hcV hcR hG0 hG1 hG2

#print axioms P196.Direct196Nongrowth.Earlier001ActualIncomingPhases.actual196001_nine_nine_incoming_phases
