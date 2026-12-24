import P196.K1MaskNormalization.Norm

/-!
SOURCE-ONLY DRAFT. No compilation, replay, or endpoint acceptance is claimed.
Complete scans from Search::feasible, kinkdfs_mask.cpp Git blob
e84723cbd3d0d0c4321701227a2d623895af86e6. Primitive norm formulas are imported.
Arrays are total functions; every consumed index is bounded in the proofs.
-/
namespace P196.K1WindowRetention
open P196.K1MaskNormalization
set_option autoImplicit false
set_option Elab.async false

abbrev Row := Nat → Nat
abbrev Has (mask value : Nat) : Prop := mask.testBit value = true

def singleton (x : Nat) : Nat := 1 <<< x

theorem singleton_has (x : Nat) : Has (singleton x) x := by
  simp [Has, singleton, Nat.testBit_shiftLeft]

theorem has_and {a b x : Nat} (ha : Has a x) (hb : Has b x) :
    Has (a &&& b) x := by
  simp only [Has, Nat.testBit_and, ha, hb, Bool.true_and]

theorem nonzero_of_has {a x : Nat} (ha : Has a x) : a ≠ 0 := by
  intro hz
  subst a
  simp [Has] at ha

def Represents (K : Nat) (S X : Row) : Prop :=
  ∀ i, i < K → Has (S i) (X i)

def LegalRow (b K : Nat) (X : Row) : Prop :=
  ∀ i, i < K → X i ≤ 2 * b - 2

def upMaskCarry (b : Nat) (S : Row) (cm : Nat) : Nat → Nat
  | 0 => cm
  | i + 1 => normCarry b (S i) (upMaskCarry b S cm i)

def upMaskDigit (b : Nat) (S : Row) (cm i : Nat) : Nat :=
  normDigits b (S i) (upMaskCarry b S cm i)

def upCarry (b : Nat) (X : Row) (c : Nat) : Nat → Nat
  | 0 => c
  | i + 1 => (X i + upCarry b X c i) / b

def upDigit (b : Nat) (X : Row) (c i : Nat) : Nat :=
  (X i + upCarry b X c i) % b

theorem scalar_carry_bound {b x c : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (hc : c ≤ 1) :
    (x + c) / b ≤ 1 := by
  have hlt : (x + c) / b < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 (by omega)
  omega

theorem upCarry_retains {b K c cm : Nat} {S X : Row}
    (hb : 2 ≤ b) (hX : LegalRow b K X) (hS : Represents K S X)
    (hc : c ≤ 1) (hcm : Has cm c) :
    ∀ i, i ≤ K → upCarry b X c i ≤ 1 ∧
      Has (upMaskCarry b S cm i) (upCarry b X c i) := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨hc, hcm⟩
  | succ i ih =>
      intro hi
      have hiK : i < K := by omega
      obtain ⟨hcarry, hbit⟩ := ih (by omega)
      have hn := norm_sound hb (hX i hiK) hcarry (hS i hiK) hbit
      exact ⟨scalar_carry_bound hb (hX i hiK) hcarry, hn.2⟩

theorem upDigit_retains {b K c cm i : Nat} {S X : Row}
    (hb : 2 ≤ b) (hX : LegalRow b K X) (hS : Represents K S X)
    (hc : c ≤ 1) (hcm : Has cm c) (hi : i < K) :
    Has (upMaskDigit b S cm i) (upDigit b X c i) := by
  obtain ⟨hcarry, hbit⟩ := upCarry_retains hb hX hS hc hcm i (by omega)
  exact normDigits_sound hb (hX i hi) hcarry (hS i hi) hbit

def downCount (K : Nat) (odd : Bool) : Nat :=
  if odd then K - 1 else K

def reversedPrefix (count : Nat) (X : Row) : Row :=
  fun j => X (count - 1 - j)

def downMaskDigit (b K : Nat) (odd : Bool) (S : Row) (cm i : Nat) : Nat :=
  if odd = true ∧ i = K - 1 then upMaskDigit b S cm i
  else upMaskDigit b (reversedPrefix (downCount K odd) S)
    (upMaskCarry b S cm K) (downCount K odd - 1 - i)

def downDigit (b K : Nat) (odd : Bool) (X : Row) (c i : Nat) : Nat :=
  if odd = true ∧ i = K - 1 then upDigit b X c i
  else upDigit b (reversedPrefix (downCount K odd) X)
    (upCarry b X c K) (downCount K odd - 1 - i)

theorem downCount_le (K : Nat) (odd : Bool) : downCount K odd ≤ K := by
  cases odd <;> simp [downCount]

theorem noncentral_lt_downCount {K i : Nat} {odd : Bool}
    (hi : i < K) (hne : ¬ (odd = true ∧ i = K - 1)) :
    i < downCount K odd := by
  cases odd <;> simp_all [downCount] <;> omega

theorem downDigit_retains {b K c cm i : Nat} {odd : Bool} {S X : Row}
    (hb : 2 ≤ b) (hX : LegalRow b K X) (hS : Represents K S X)
    (hc : c ≤ 1) (hcm : Has cm c) (hi : i < K) :
    Has (downMaskDigit b K odd S cm i) (downDigit b K odd X c i) := by
  by_cases hcentre : odd = true ∧ i = K - 1
  · simp only [downMaskDigit, downDigit, if_pos hcentre]
    exact upDigit_retains hb hX hS hc hcm hi
  · have hiD := noncentral_lt_downCount hi hcentre
    have hDK := downCount_le K odd
    have hrevX : LegalRow b (downCount K odd)
        (reversedPrefix (downCount K odd) X) := by
      intro j hj
      apply hX
      omega
    have hrevS : Represents (downCount K odd)
        (reversedPrefix (downCount K odd) S)
        (reversedPrefix (downCount K odd) X) := by
      intro j hj
      apply hS
      omega
    obtain ⟨hend, hmaskend⟩ := upCarry_retains hb hX hS hc hcm K (by omega)
    have hindex : downCount K odd - 1 - i < downCount K odd := by omega
    simp only [downMaskDigit, downDigit, if_neg hcentre]
    exact upDigit_retains hb hrevX hrevS hend hmaskend hindex

def evenMask : Nat → Nat
  | 0 => 0
  | b + 1 => evenMask b ||| singleton (2 * b)

theorem evenMask_contains {b k : Nat} (hk : k < b) :
    Has (evenMask b) (2 * k) := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases hkb : k < b
      · have h := ih hkb
        simp only [evenMask, Has, Nat.testBit_or, h, Bool.true_or]
      · have heq : k = b := by omega
        subst k
        have h := singleton_has (2 * b)
        simp only [evenMask, Has, Nat.testBit_or, h, Bool.or_true]

theorem evenMask_retains {b x : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) (heven : x % 2 = 0) :
    Has (evenMask b) x := by
  have hk : x / 2 < b := by omega
  have heq : 2 * (x / 2) = x := by omega
  simpa only [heq] using evenMask_contains hk

#print axioms upCarry_retains
#print axioms upDigit_retains
#print axioms downDigit_retains
#print axioms evenMask_retains
end P196.K1WindowRetention
