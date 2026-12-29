import P196.Direct196Nongrowth.Earlier000NineThirteenSixteenSixObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000NineThirteenSixteenSixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a p z r : Nat) (hp : p ≤ 1) (hz : z ≤ 1)
    (hReverse : z = (a + r) / 10)
    (hValue : 6 = (a + p) % 10 + (7 + 9 * p + z) % 10) :
    p = 1 ∧ a = 9 ∧ z = 0 ∧ r = 0 ∧ (a + p) / 10 = 1 := by
  exact seven_six_nine_seed a p z r hp hz hReverse hValue

example
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hH : 6 ≤ H) (hJH : J = H + 1)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hB4 : b 4 = 7 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 6) (hBackS6 : carry s (J - 6) = 0) :
    False := by
  exact physical_seven_six_zero_reverse_impossible b s H J hb hs hH hJH hPrior hMap hB4 hLow5 hS5 hBackS6

example
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hH : 6 ≤ H) (hJH : J = H + 1)
    (hPrior : (carry (b) (H) = 1 ∧ nextWidth (b) (H) = (H) + 1 ∧
      (b) 0 = 14 ∧ carry (b) 1 = 1 ∧
      (((b) 1 = 2 ∧ carry (b) 2 = 0 ∧ carry (b) ((H) - 1) = 0) ∨
       ((b) 1 = 11 ∧ carry (b) 2 = 1 ∧ carry (b) ((H) - 1) = 1)) ∧
      (((b) 2 = 2 ∧ carry (b) 3 = 0 ∧ carry (b) ((H) - 2) = 0) ∨
       ((b) 2 = 11 ∧ carry (b) 3 = 1 ∧ carry (b) ((H) - 2) = 1)) ∧
      carry (b) ((H) - 3) ≤ 1))
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hB4 : b 4 = 7 + 9 * carry b (H - 4))
    (hLow5 : carry b 5 = carry b (H - 4))
    (hS5 : s 5 = 6) (hBackS6 : carry s (J - 6) = 0) :
    False := by
  exact physical_seven_six_zero_reverse_impossible b s H J hb hs hH hJH hPrior hMap hB4 hLow5 hS5 hBackS6

#print axioms seven_six_nine_seed
#print axioms physical_seven_six_zero_reverse_impossible
