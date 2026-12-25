import P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hUL : carry u i = 1) (hUB : carry u (L-i) = 0)
    (hTL : carry (nextColumns u L) i = 0)
    (hTB : carry (nextColumns u L) (L-i) = 1)
    (hui : u i ≤ 5 ∨ u i = 9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u i = 4 ∨ u i = 5 ∨ u i = 9) ∧
    (u i = 9 →
      eta = 0 ∧ T i = 9 ∧ theta = 1 ∧ R i = 9 ∧
      carry R (L-i) = phi ∧ carry u (i+1) = 1 ∧ carry T (i+1) = 0) ∧
    (u i = 4 → eta = 0 →
      T i = 9 ∧ R i = 9 ∧ theta = 1 ∧ carry R (L-i) = phi ∧
      carry u (i+1) = 0 ∧ carry T (i+1) = 0) ∧
    (u i = 4 → eta = 1 →
      T i = 10 ∧ R i = theta ∧ carry R (L-i) = 0 ∧
      carry u (i+1) = 0 ∧ carry T (i+1) = 1) ∧
    (u i = 5 →
      T i = 11+eta ∧ R i = 2+2*eta+theta ∧ R i ≤ 5 ∧
      carry R (L-i) = 0 ∧ carry u (i+1) = 0 ∧ carry T (i+1) = 1) :=
  P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport u L i hu hi hU0 hT0 hUL hUB hTL hTB hui

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport.physical_reflected_five_nine_transport
