import P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hp : [u 0,u 1,u 2,u 3,u 4,u 5] = [1,7,15,11,6,14])
    (hback : carry u (L-6) = 0) :
    ([nextColumns (nextColumns (nextColumns u L) L) L 0,nextColumns (nextColumns (nextColumns u L) L) L 1,nextColumns (nextColumns (nextColumns u L) L) L 2,nextColumns (nextColumns (nextColumns u L) L) L 3,nextColumns (nextColumns (nextColumns u L) L) L 4] =
      [11,2,7,16,17]) ∧
    carry u (L-6) = 0 ∧ carry u (L-5) = 1 ∧
    carry (nextColumns u L) 5 = 1 ∧ carry (nextColumns u L) 6 = 0 ∧
    carry (nextColumns u L) (L-5) = 0 ∧
    carry (nextColumns (nextColumns u L) L) 5 = 0 ∧ carry (nextColumns (nextColumns u L) L) 6 = 1 ∧
    carry (nextColumns (nextColumns u L) L) (L-5) = 1 ∧
    nextColumns u L 5 = 8 ∧
    nextColumns (nextColumns u L) L 5 = 17 + carry (nextColumns u L) (L-6) ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 =
      14 + 2 * carry (nextColumns u L) (L-6) + carry (nextColumns (nextColumns u L) L) (L-6) ∧
    carry (nextColumns u L) (L-6) ≤ 1 ∧ carry (nextColumns (nextColumns u L) L) (L-6) ≤ 1 ∧
    14 ≤ nextColumns (nextColumns (nextColumns u L) L) L 5 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 ≤ 17 := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling.three_nongrowths_sixth_identity
    u L hu hL hcU hcT hcR hp hback

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0) :
    ([nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 0,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 1,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 2,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 3,nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 4] =
        [11,2,7,16,17]) ∧
    carry (columnSum d L) (L-6) = 0 ∧ carry (columnSum d L) (L-5) = 1 ∧
    carry (nextColumns (columnSum d L) L) 5 = 1 ∧ carry (nextColumns (columnSum d L) L) 6 = 0 ∧
    carry (nextColumns (columnSum d L) L) (L-5) = 0 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) 5 = 0 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) 6 = 1 ∧
    carry (nextColumns (nextColumns (columnSum d L) L) L) (L-5) = 1 ∧
    nextColumns (columnSum d L) L 5 = 8 ∧
    nextColumns (nextColumns (columnSum d L) L) L 5 = 17 + carry (nextColumns (columnSum d L) L) (L-6) ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 =
      14 + 2 * carry (nextColumns (columnSum d L) L) (L-6) + carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ∧
    carry (nextColumns (columnSum d L) L) (L-6) ≤ 1 ∧ carry (nextColumns (nextColumns (columnSum d L) L) L) (L-6) ≤ 1 ∧
    14 ≤ nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ∧
    nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L 5 ≤ 17 := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
    t d L hd hL hp hcU hcT hcR

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling.three_nongrowths_sixth_identity
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth
