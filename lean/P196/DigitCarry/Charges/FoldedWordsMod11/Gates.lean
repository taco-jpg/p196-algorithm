import P196.DigitCarry.Charges.FoldedWordsMod11.Words

namespace PaperMod11

open Agent2Exterior

def oddGate (j u c s : Int) (k : Nat) : Int :=
  2 * j + s * (if k % 2 = 0 then c else 2 * u - c)

def evenGate (j u c s : Int) (k : Nat) : Int :=
  (2 * j + s * c) + (k : Int) * (2 * s * u)

theorem odd_all_iff (j u c s : Int) (hs : s = 1 ∨ s = -1) :
    (∀ k : Nat, oddGate j u c s k % 11 = 0) ↔
      (u - c) % 11 = 0 ∧ (2 * j + s * c) % 11 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [oddGate] at h0 h1
    rcases hs with hs | hs <;> subst s <;> simp_all <;> omega
  · rintro ⟨hu, hb⟩ k
    unfold oddGate
    split
    · exact hb
    · rcases hs with hs | hs <;> subst s <;> simp_all <;> omega

theorem linear_all_iff (a v : Int) :
    (∀ n : Nat, (a + (n : Int) * v) % 11 = 0) ↔
      a % 11 = 0 ∧ v % 11 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.one_mul,
      Int.add_zero] at h0 h1
    omega
  · rintro ⟨ha, hv⟩ n
    have hm : ((n : Int) * v) % 11 = 0 := by
      rw [Int.mul_emod, hv]
      simp
    omega

theorem even_all_iff (j u c s : Int) (hs : s = 1 ∨ s = -1) :
    (∀ k : Nat, evenGate j u c s k % 11 = 0) ↔
      u % 11 = 0 ∧ (2 * j + s * c) % 11 = 0 := by
  unfold evenGate
  rw [linear_all_iff]
  rcases hs with hs | hs <;> subst s <;> simp only [Int.one_mul, Int.mul_one,
    Int.mul_neg, Int.neg_mul] <;> omega

theorem evenGate_expansion (j u c s : Int) (k : Nat) :
    evenGate j u c s k = 2 * j + s * (2 * ((k : Int) * u) + c) := by
  simp only [evenGate, Int.mul_add]
  ac_rfl

theorem odd_progression_even_iff (j u c s : Int) (k0 d : Nat)
    (hd : d % 2 = 0) :
    (∀ n : Nat, oddGate j u c s (k0 + d * n) % 11 = 0) ↔
      oddGate j u c s k0 % 11 = 0 := by
  constructor
  · intro h
    simpa using h 0
  · intro h n
    have hm : (k0 + d * n) % 2 = k0 % 2 := by
      simp [Nat.add_mod, Nat.mul_mod, hd]
    simpa [oddGate, hm] using h

theorem odd_progression_odd_iff (j u c s : Int) (hs : s = 1 ∨ s = -1)
    (k0 d : Nat) (hd : d % 2 = 1) :
    (∀ n : Nat, oddGate j u c s (k0 + d * n) % 11 = 0) ↔
      (u - c) % 11 = 0 ∧ (2 * j + s * c) % 11 = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
    apply (odd_all_iff j u c s hs).mp
    intro k
    have hb := Nat.mod_lt k0 (by decide : 0 < 2)
    by_cases hk0 : k0 % 2 = 0
    · have hk1 : (k0 + d) % 2 ≠ 0 := by omega
      by_cases hk : k % 2 = 0
      · simpa [oddGate, hk, hk0] using h0
      · simpa [oddGate, hk, hk1] using h1
    · have hk1 : (k0 + d) % 2 = 0 := by omega
      by_cases hk : k % 2 = 0
      · simpa [oddGate, hk, hk1] using h1
      · simpa [oddGate, hk, hk0] using h0
  · intro h n
    exact (odd_all_iff j u c s hs).mpr h (k0 + d * n)

theorem evenGate_progression (j u c s : Int) (k0 d n : Nat) :
    evenGate j u c s (k0 + d * n) =
      evenGate j u c s k0 + (n : Int) * ((d : Int) * (2 * s * u)) := by
  simp only [evenGate, Int.natCast_add, Int.natCast_mul, Int.add_mul]
  ac_rfl

theorem even_progression_iff (j u c s : Int) (hs : s = 1 ∨ s = -1)
    (k0 d : Nat) :
    (∀ n : Nat, evenGate j u c s (k0 + d * n) % 11 = 0) ↔
      evenGate j u c s k0 % 11 = 0 ∧ (2 * (d : Int) * u) % 11 = 0 := by
  simp only [evenGate_progression]
  rw [linear_all_iff]
  rcases hs with hs | hs <;> subst s
  · simp only [Int.mul_one]
    have hm : (d : Int) * (2 * u) = 2 * (d : Int) * u := by ac_rfl
    rw [hm]
  · simp only [Int.mul_neg, Int.mul_one, Int.neg_mul]
    have hm : (d : Int) * (2 * u) = 2 * (d : Int) * u := by ac_rfl
    rw [hm]
    omega

/-- S42's even-band exception: an increment divisible by 11 permits nonzero charge. -/
theorem increment_multiple_eleven (j u c s : Int) (k0 d : Nat)
    (hd : d % 11 = 0) (hs : s = 1 ∨ s = -1) :
    (∀ n : Nat, evenGate j u c s (k0 + d * n) % 11 = 0) ↔
      evenGate j u c s k0 % 11 = 0 := by
  rw [even_progression_iff j u c s hs]
  have hd' : (d : Int) % 11 = 0 := by omega
  have hmul : (2 * (d : Int) * u) % 11 = 0 := by
    simp [Int.mul_emod, hd']
  simp [hmul]

theorem slope_zero_iff (d : Nat) (u : Int) (hd : d % 11 ≠ 0) :
    (2 * (d : Int) * u) % 11 = 0 ↔ u % 11 = 0 := by
  constructor
  · intro h
    have hb : 0 ≤ (d : Int) % 11 ∧ (d : Int) % 11 < 11 := by omega
    have hn : (d : Int) % 11 ≠ 0 := by omega
    have hc : (d : Int) % 11 = 1 ∨ (d : Int) % 11 = 2 ∨
        (d : Int) % 11 = 3 ∨ (d : Int) % 11 = 4 ∨
        (d : Int) % 11 = 5 ∨ (d : Int) % 11 = 6 ∨
        (d : Int) % 11 = 7 ∨ (d : Int) % 11 = 8 ∨
        (d : Int) % 11 = 9 ∨ (d : Int) % 11 = 10 := by omega
    rw [Int.mul_emod, Int.mul_emod 2 (d : Int)] at h
    rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
      rw [hc] at h <;> simp at h <;> omega
  · intro h
    rw [Int.mul_emod, h]
    simp

/-- S42: if the mode increment is nonzero modulo 11, the band charge must vanish. -/
theorem increment_nonmultiple_eleven (j u c s : Int) (k0 d : Nat)
    (hd : d % 11 ≠ 0) (hs : s = 1 ∨ s = -1) :
    (∀ n : Nat, evenGate j u c s (k0 + d * n) % 11 = 0) ↔
      evenGate j u c s k0 % 11 = 0 ∧ u % 11 = 0 := by
  rw [even_progression_iff j u c s hs, slope_zero_iff d u hd]

end PaperMod11
