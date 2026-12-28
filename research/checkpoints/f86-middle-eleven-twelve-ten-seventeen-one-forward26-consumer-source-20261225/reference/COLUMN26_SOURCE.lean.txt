import SeventeenOneNineNineFuture26
import SeventeenOneHistory24

namespace P196.Research.SeventeenOneNineNineColumn26
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineFuture26 P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

theorem nine_nine_correlated26_rows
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
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
      u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases huCases with h | h | h | h | h | h | h | h | h | h <;>
    rcases haCases with haCase | haCase <;>
    rcases hbCases with hbCase | hbCase <;>
    rcases hcCases with hcCase | hcCase <;>
    subst u a b c t r q <;> simp_all

theorem same_nine_nine_forward26_seven_rows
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
    (U 26 = 9 ∧ T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) := by
  have values := one_nine_nine_future26_four_values (Q U L) L hQ hB hL hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
  have hUl25 : carry U 25 = 1 := by
    have hb := row_bit U L 24 hU (by omega)
    rw [row_low U 24, hU24]
    omega
  have hUl26 : carry U 26 = 1 := by rw [row_low U 25, hU25, hUl25]
  have hTl25 : carry (T U L) 25 = 1 := by
    have hb := row_bit (T U L) L 24 hT (by omega)
    rw [row_low (T U L) 24, hT24]
    omega
  have hTl26 : carry (T U L) 26 = 1 := by rw [row_low (T U L) 25, hT25, hTl25]
  have hRl24 : carry (R U L) 24 = 0 := by
    have hb := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]
    omega
  have hRl25 : carry (R U L) 25 = 0 := by rw [row_low (R U L) 24, hR24, hRl24]
  have hRl26 : carry (R U L) 26 = 0 := by rw [row_low (R U L) 25, hR25, hRl25]
  have eu : (U 26 + carry U (L - 27)) / 10 = 0 := by
    have he : carry U (L - 26) = (U 26 + carry U (L - 27)) / 10 := row_high U L 26 hU (by omega)
    rw [hUh26] at he
    exact he.symm
  have et : (T U L 26 + carry (T U L) (L - 27)) / 10 = 0 := by
    have he : carry (T U L) (L - 26) = (T U L 26 + carry (T U L) (L - 27)) / 10 := row_high (T U L) L 26 hT (by omega)
    rw [hTh26] at he
    exact he.symm
  have er : (R U L 26 + carry (R U L) (L - 27)) / 10 = 1 := by
    have he : carry (R U L) (L - 26) = (R U L 26 + carry (R U L) (L - 27)) / 10 := row_high (R U L) L 26 hR (by omega)
    rw [hRh26] at he
    exact he.symm
  have emitT : T U L 26 = (U 26 + 1) % 10 + (U 26 + carry U (L - 27)) % 10 := by
    simpa only [T, hUl26] using row_ng U L 26 hU (by omega) hcU
  have emitR : R U L 26 = (T U L 26 + 1) % 10 + (T U L 26 + carry (T U L) (L - 27)) % 10 := by
    simpa only [R, hTl26] using row_ng (T U L) L 26 hT (by omega) hcT
  have emitQ : Q U L 26 = R U L 26 % 10 + (R U L 26 + carry (R U L) (L - 27)) % 10 := by
    simpa only [Q, hRl26, Nat.add_zero] using row_ng (R U L) L 26 hR (by omega) hcR
  exact nine_nine_correlated26_rows (U 26) (T U L 26) (R U L 26) (Q U L 26)
    (carry U (L - 27)) (carry (T U L) (L - 27)) (carry (R U L) (L - 27))
    (row_bit U L (L - 27) hU (Nat.sub_le L 27))
    (row_bit (T U L) L (L - 27) hT (Nat.sub_le L 27))
    (row_bit (R U L) L (L - 27) hR (Nat.sub_le L 27)) eu et er emitT emitR emitQ values

#print axioms nine_nine_correlated26_rows
#print axioms same_nine_nine_forward26_seven_rows
end P196.Research.SeventeenOneNineNineColumn26
