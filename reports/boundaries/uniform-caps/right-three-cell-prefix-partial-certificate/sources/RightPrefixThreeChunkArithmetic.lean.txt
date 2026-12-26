import Std
namespace N76RightPrefixThree.Table
set_option Elab.async false

/-- Extracting a base-B digit from its containing block is exact. -/
theorem packed_digit_chunk (n B m q i : Nat) (hi : i < m) :
    ((n / B^(m*q) % B^m) / B^i) % B =
      (n / B^(m*q+i)) % B := by
  have hp : B^m = B^i * B^(m-i) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hd : B ∣ B^(m-i) := by
    have h : B^1 ∣ B^(m-i) := Nat.pow_dvd_pow B (by omega)
    simpa using h
  calc
    ((n / B^(m*q) % B^m) / B^i) % B =
        (n / B^(m*q) / B^i % B^(m-i)) % B := by
          rw [hp, Nat.mod_mul_right_div_self]
    _ = (n / B^(m*q) / B^i) % B := Nat.mod_mod_of_dvd _ hd
    _ = (n / B^(m*q+i)) % B := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- The exact 19-by-19 block used by the three-cell six-bit rank table. -/
theorem table_digit_chunk (n a b q : Nat) (ha : a < 19) (hb : b < 19) :
    ((n / 64^(361*q) % 64^361) / 64^(a+19*b)) % 64 =
      (n / 2^(6*(a+19*b+361*q))) % 64 := by
  have hi : a+19*b < 361 := by omega
  calc
    ((n / 64^(361*q) % 64^361) / 64^(a+19*b)) % 64 =
        (n / 64^(361*q+(a+19*b))) % 64 :=
      packed_digit_chunk n 64 361 q (a+19*b) hi
    _ = (n / 2^(6*(a+19*b+361*q))) % 64 := by
      rw [Nat.add_comm (361*q) (a+19*b)]
      have hp : 64^(a+19*b+361*q) = 2^(6*(a+19*b+361*q)) := by
        rw [Nat.pow_mul]
      rw [hp]

#print axioms packed_digit_chunk
#print axioms table_digit_chunk
end N76RightPrefixThree.Table

