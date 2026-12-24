import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

/-!
# Soundness of the K1 normalization masks

The definitions below are the unbounded-natural-number version of `norm` in
`calculation/decimal_frontier/lattice_formats/agent4_mask_soundness/kinkdfs_mask.cpp`
at source commit `20e0cb35872ba24074577f4fdc81810820782273`, Git blob
`e84723cbd3d0d0c4321701227a2d623895af86e6`.

The implementation uses the actual bitwise masks, shifts, nonzero guards, and
unions.  The theorem proves retention of each represented normalized value.
Correspondence with bounded C++ word operations is a separate obligation.
-/

namespace P196.K1MaskNormalization

set_option autoImplicit false
set_option Elab.async false

/-- The low part `p & ((1 << n) - 1)` of the literal implementation. -/
def lowPart (p n : Nat) : Nat := p &&& ((1 <<< n) - 1)

/-- The high part `p >> n` of the literal implementation. -/
def highPart (p n : Nat) : Nat := p >>> n

/-- The implementation's `(lo ? 1 : 0) | (hi ? 2 : 0)`. -/
def carryBits (lo hi : Nat) : Nat :=
  (if lo ≠ 0 then 1 else 0) ||| (if hi ≠ 0 then 2 else 0)

/-- The literal digit-mask result, including both original carry-mask guards. -/
def normDigits (b p cm : Nat) : Nat :=
  (if cm &&& 1 ≠ 0 then lowPart p b ||| highPart p b else 0) |||
  (if cm &&& 2 ≠ 0 then
    (lowPart p (b - 1) <<< 1) ||| highPart p (b - 1) else 0)

/-- The literal outgoing-carry mask, including both original carry-mask guards. -/
def normCarry (b p cm : Nat) : Nat :=
  (if cm &&& 1 ≠ 0 then carryBits (lowPart p b) (highPart p b) else 0) |||
  (if cm &&& 2 ≠ 0 then
    carryBits (lowPart p (b - 1)) (highPart p (b - 1)) else 0)

/-- The two result fields of `norm`, with digit mask first. -/
def norm (b p cm : Nat) : Nat × Nat := (normDigits b p cm, normCarry b p cm)

private theorem nonzero_of_bit {n i : Nat} (h : n.testBit i = true) : n ≠ 0 := by
  intro hz
  subst n
  simp at h

private theorem bit_or_left {a z i : Nat} (h : a.testBit i = true) :
    (a ||| z).testBit i = true := by
  simp only [Nat.testBit_or, h, Bool.true_or]

private theorem bit_or_right {a z i : Nat} (h : z.testBit i = true) :
    (a ||| z).testBit i = true := by
  simp only [Nat.testBit_or, h, Bool.or_true]

private theorem lowPart_retains {p n x : Nat}
    (hp : p.testBit x = true) (hx : x < n) :
    (lowPart p n).testBit x = true := by
  simp [lowPart, Nat.shiftLeft_eq, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, hp, hx]

private theorem highPart_retains {p n x : Nat}
    (hp : p.testBit x = true) (hx : n ≤ x) :
    (highPart p n).testBit (x - n) = true := by
  have heq : n + (x - n) = x := by omega
  simpa only [highPart, Nat.testBit_shiftRight, heq] using hp

private theorem carryBits_low {lo hi : Nat} (h : lo ≠ 0) :
    (carryBits lo hi).testBit 0 = true := by
  apply bit_or_left
  simp only [if_pos h, Nat.testBit_one_zero]

private theorem carryBits_high {lo hi : Nat} (h : hi ≠ 0) :
    (carryBits lo hi).testBit 1 = true := by
  apply bit_or_right
  simpa only [if_pos h] using (show (2 : Nat).testBit 1 = true by decide)

private theorem zero_guard {cm : Nat} (h : cm.testBit 0 = true) :
    cm &&& 1 ≠ 0 := by
  apply nonzero_of_bit (i := 0)
  simp only [Nat.testBit_and, h, Nat.testBit_one_zero, Bool.true_and]

private theorem one_guard {cm : Nat} (h : cm.testBit 1 = true) :
    cm &&& 2 ≠ 0 := by
  apply nonzero_of_bit (i := 1)
  have ht : (2 : Nat).testBit 1 = true := by decide
  simp only [Nat.testBit_and, h, ht, Bool.true_and]

private theorem digit_zero_branch {b p cm i : Nat}
    (hcm : cm.testBit 0 = true)
    (hd : (lowPart p b ||| highPart p b).testBit i = true) :
    (normDigits b p cm).testBit i = true := by
  unfold normDigits
  apply bit_or_left
  simpa only [if_pos (zero_guard hcm)] using hd

private theorem digit_one_branch {b p cm i : Nat}
    (hcm : cm.testBit 1 = true)
    (hd : ((lowPart p (b - 1) <<< 1) ||| highPart p (b - 1)).testBit i = true) :
    (normDigits b p cm).testBit i = true := by
  unfold normDigits
  apply bit_or_right
  simpa only [if_pos (one_guard hcm)] using hd

private theorem carry_zero_branch {b p cm i : Nat}
    (hcm : cm.testBit 0 = true)
    (hc : (carryBits (lowPart p b) (highPart p b)).testBit i = true) :
    (normCarry b p cm).testBit i = true := by
  unfold normCarry
  apply bit_or_left
  simpa only [if_pos (zero_guard hcm)] using hc

private theorem carry_one_branch {b p cm i : Nat}
    (hcm : cm.testBit 1 = true)
    (hc : (carryBits (lowPart p (b - 1)) (highPart p (b - 1))).testBit i = true) :
    (normCarry b p cm).testBit i = true := by
  unfold normCarry
  apply bit_or_right
  simpa only [if_pos (one_guard hcm)] using hc

/-- Every represented legal coefficient and incoming carry survives the actual
normalization formulas in both the digit and outgoing-carry result masks. -/
theorem norm_sound {b p cm x c : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (hc : c ≤ 1)
    (hp : p.testBit x = true) (hcm : cm.testBit c = true) :
    (normDigits b p cm).testBit ((x + c) % b) = true ∧
    (normCarry b p cm).testBit ((x + c) / b) = true := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · by_cases hxb : x < b
    · have hlo := lowPart_retains hp hxb
      have hd : (normDigits b p cm).testBit x = true :=
        digit_zero_branch hcm (bit_or_left hlo)
      have hout : (normCarry b p cm).testBit 0 = true :=
        carry_zero_branch hcm (carryBits_low (nonzero_of_bit hlo))
      simpa only [Nat.add_zero, Nat.mod_eq_of_lt hxb, Nat.div_eq_of_lt hxb]
        using And.intro hd hout
    · have hbx : b ≤ x := by omega
      have hhi := highPart_retains hp hbx
      have hmod : x % b = x - b := by
        rw [Nat.mod_eq_sub_mod hbx, Nat.mod_eq_of_lt (by omega : x - b < b)]
      have hdiv : x / b = 1 :=
        Nat.div_eq_of_lt_le (by omega : 1 * b ≤ x)
          (by omega : x < (1 + 1) * b)
      have hd : (normDigits b p cm).testBit (x - b) = true :=
        digit_zero_branch hcm (bit_or_right hhi)
      have hout : (normCarry b p cm).testBit 1 = true :=
        carry_zero_branch hcm (carryBits_high (nonzero_of_bit hhi))
      simpa only [Nat.add_zero, hmod, hdiv] using And.intro hd hout
  · by_cases hxb : x < b - 1
    · have hlo := lowPart_retains hp hxb
      have hshift : (lowPart p (b - 1) <<< 1).testBit (x + 1) = true := by
        simp [Nat.testBit_shiftLeft, hlo]
      have hlt : x + 1 < b := by omega
      have hd : (normDigits b p cm).testBit (x + 1) = true :=
        digit_one_branch hcm (bit_or_left hshift)
      have hout : (normCarry b p cm).testBit 0 = true :=
        carry_one_branch hcm (carryBits_low (nonzero_of_bit hlo))
      simpa only [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt] using And.intro hd hout
    · have hbx : b - 1 ≤ x := by omega
      have hhi := highPart_retains hp hbx
      have hge : b ≤ x + 1 := by omega
      have hmod : (x + 1) % b = x - (b - 1) := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : x + 1 - b < b)]
        omega
      have hdiv : (x + 1) / b = 1 :=
        Nat.div_eq_of_lt_le (by omega : 1 * b ≤ x + 1)
          (by omega : x + 1 < (1 + 1) * b)
      have hd : (normDigits b p cm).testBit (x - (b - 1)) = true :=
        digit_one_branch hcm (bit_or_right hhi)
      have hout : (normCarry b p cm).testBit 1 = true :=
        carry_one_branch hcm (carryBits_high (nonzero_of_bit hhi))
      simpa only [hmod, hdiv] using And.intro hd hout

/-- Digit-result projection of `norm_sound`. -/
theorem normDigits_sound {b p cm x c : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (hc : c ≤ 1)
    (hp : p.testBit x = true) (hcm : cm.testBit c = true) :
    (normDigits b p cm).testBit ((x + c) % b) = true :=
  (norm_sound hb hx hc hp hcm).1

/-- Carry-result projection of `norm_sound`. -/
theorem normCarry_sound {b p cm x c : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (hc : c ≤ 1)
    (hp : p.testBit x = true) (hcm : cm.testBit c = true) :
    (normCarry b p cm).testBit ((x + c) / b) = true :=
  (norm_sound hb hx hc hp hcm).2

#print axioms norm_sound
#print axioms normDigits_sound
#print axioms normCarry_sound

end P196.K1MaskNormalization
