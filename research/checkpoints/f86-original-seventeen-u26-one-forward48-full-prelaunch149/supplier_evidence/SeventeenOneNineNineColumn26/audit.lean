import SeventeenOneNineNineColumn26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneNineNineColumn26
set_option autoImplicit false
set_option Elab.async false

example
    (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : (u + a) / 10 = 0)
    (htHigh : (t + b) / 10 = 0)
    (hrHigh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 2 ∧ t = 6 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 3 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) := nine_nine_correlated26_rows u t r q a b c ha hb hc huHigh htHigh hrHigh ht hr hq hValues

#print axioms nine_nine_correlated26_rows

example
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hL : 27 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) :
    (U 26 = 1 ∧ T U L 26 = 4 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 2 ∧ T U L 26 = 6 ∧ R U L 26 = 14 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 1 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 17 ∧ Q U L 26 = 14 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 0) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 17 ∧ Q U L 26 = 15 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 18 ∧ Q U L 26 = 16 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 1 ∧ carry (R U L) (L - 27) = 0) ∨
    (U 26 = 4 ∧ T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 9 ∧ T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) := same_nine_nine_forward26_seven_rows U L hU hT hR hQ hB hL hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26

#print axioms same_nine_nine_forward26_seven_rows

