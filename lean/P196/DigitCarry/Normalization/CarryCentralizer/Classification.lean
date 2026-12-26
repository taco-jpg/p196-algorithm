import Std

/-!
# Universal carry-column relabelings

Formalizes the all-base classification in
`calculation/digit-carry/carries/automorphisms-and-root-rigidity/proof.md`.  The equation below is the actual
quotient/remainder equation for a schoolbook carry column.  In fact the
classification needs only digit bounds and an injective carry relabeling;
injectivity of the other two relabelings follows from the conclusion.
-/

namespace P196.PaperCarryCentralizer

private theorem eq_zero_or_one {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega

/-- A universal letterwise intertwining of the radix-b column normalizer. -/
structure Intertwines (b : Nat) (a d k : Nat → Nat) : Prop where
  digit_bound : ∀ r, r < b → d r < b
  carry_bound : ∀ c, c ≤ 1 → k c ≤ 1
  carry_distinct : k 0 ≠ k 1
  equation : ∀ p, p ≤ 2 * b - 2 → ∀ c, c ≤ 1 →
    a p + k c = d ((p + c) % b) + b * k ((p + c) / b)

theorem carry_cases {b : Nat} {a d k : Nat → Nat}
    (h : Intertwines b a d k) :
    (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 1 ∧ k 1 = 0) := by
  have h0 := h.carry_bound 0 (by omega)
  have h1 := h.carry_bound 1 (by omega)
  have hn := h.carry_distinct
  omega

private theorem increasing_digits {b : Nat} (hb : 2 ≤ b) (d : Nat → Nat)
    (hbound : ∀ r, r < b → d r < b)
    (hstep : ∀ r, r + 1 < b → d (r + 1) = d r + 1) :
    ∀ r, r < b → d r = r := by
  have hi : ∀ r, r < b → d r = d 0 + r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      rw [hstep r hr, ih (by omega)]
      omega
  have ht := hi (b - 1) (by omega)
  have hbnd := hbound (b - 1) (by omega)
  have hz : d 0 = 0 := by omega
  intro r hr
  rw [hi r hr, hz]
  simp

private theorem decreasing_digits {b : Nat} (hb : 2 ≤ b) (d : Nat → Nat)
    (hbound : ∀ r, r < b → d r < b)
    (hstep : ∀ r, r + 1 < b → d r = d (r + 1) + 1) :
    ∀ r, r < b → d r = b - 1 - r := by
  have hi : ∀ r, r < b → d r + r = d 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have hs := hstep r hr
      have hprev := ih (by omega)
      omega
  have ht := hi (b - 1) (by omega)
  have hbnd := hbound 0 (by omega)
  have hz : d 0 = b - 1 := by omega
  intro r hr
  have hi' := hi r hr
  omega

/-- A carry-preserving universal relabeling is the identity on both alphabets. -/
theorem identity_of_carry_identity {b : Nat} (hb : 2 ≤ b)
    {a d k : Nat → Nat} (h : Intertwines b a d k)
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) :
    (∀ r, r < b → d r = r) ∧ (∀ p, p ≤ 2 * b - 2 → a p = p) := by
  have hd : ∀ r, r < b → d r = r := by
    apply increasing_digits hb d h.digit_bound
    intro r hr
    have h0 := h.equation r (by omega) 0 (by omega)
    have h1 := h.equation r (by omega) 1 (by omega)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt (show r < b by omega),
      Nat.div_eq_of_lt (show r < b by omega), hk0, Nat.mul_zero,
      Nat.add_zero] at h0
    simp only [Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hk0, hk1,
      Nat.mul_zero, Nat.add_zero] at h1
    omega
  refine ⟨hd, ?_⟩
  intro p hp
  have hq : p / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have he := h.equation p hp 0 (by omega)
  have hm := Nat.mod_add_div p b
  have hdr := hd (p % b) (Nat.mod_lt p (by omega))
  rcases eq_zero_or_one hq with hq0 | hq1
  · simp only [Nat.add_zero, hk0, hdr, hq0, Nat.mul_zero, Nat.add_zero] at he
    simp only [hq0, Nat.mul_zero, Nat.add_zero] at hm
    omega
  · simp only [Nat.add_zero, hk0, hdr, hq1, hk1, Nat.mul_one] at he
    simp only [hq1, Nat.mul_one] at hm
    omega

/-- A carry-flipping universal relabeling is coefficient and digit complement. -/
theorem complement_of_carry_flip {b : Nat} (hb : 2 ≤ b)
    {a d k : Nat → Nat} (h : Intertwines b a d k)
    (hk0 : k 0 = 1) (hk1 : k 1 = 0) :
    (∀ r, r < b → d r = b - 1 - r) ∧
    (∀ p, p ≤ 2 * b - 2 → a p = 2 * b - 2 - p) := by
  have hd : ∀ r, r < b → d r = b - 1 - r := by
    apply decreasing_digits hb d h.digit_bound
    intro r hr
    have h0 := h.equation r (by omega) 0 (by omega)
    have h1 := h.equation r (by omega) 1 (by omega)
    simp only [Nat.add_zero, Nat.mod_eq_of_lt (show r < b by omega),
      Nat.div_eq_of_lt (show r < b by omega), hk0, Nat.mul_one] at h0
    simp only [Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, hk0, hk1,
      Nat.mul_one, Nat.add_zero] at h1
    omega
  refine ⟨hd, ?_⟩
  intro p hp
  have hq : p / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have hr : p % b < b := Nat.mod_lt p (by omega)
  have he := h.equation p hp 0 (by omega)
  have hm := Nat.mod_add_div p b
  have hdr := hd (p % b) hr
  rcases eq_zero_or_one hq with hq0 | hq1
  · simp only [Nat.add_zero, hk0, hdr, hq0, Nat.mul_one] at he
    simp only [hq0, Nat.mul_zero, Nat.add_zero] at hm
    omega
  · simp only [Nat.add_zero, hk0, hdr, hq1, hk1, Nat.mul_zero,
      Nat.add_zero] at he
    simp only [hq1, Nat.mul_one] at hm
    omega

/-- Exhaustive classification, for every radix at least two. -/
theorem classification {b : Nat} (hb : 2 ≤ b) {a d k : Nat → Nat}
    (h : Intertwines b a d k) :
    ((∀ p, p ≤ 2 * b - 2 → a p = p) ∧
      (∀ r, r < b → d r = r) ∧ (∀ c, c ≤ 1 → k c = c)) ∨
    ((∀ p, p ≤ 2 * b - 2 → a p = 2 * b - 2 - p) ∧
      (∀ r, r < b → d r = b - 1 - r) ∧
      (∀ c, c ≤ 1 → k c = 1 - c)) := by
  rcases carry_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨hd, ha⟩ := identity_of_carry_identity hb h h0 h1
    refine Or.inl ⟨ha, hd, ?_⟩
    intro c hc
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega
  · obtain ⟨hd, ha⟩ := complement_of_carry_flip hb h h0 h1
    refine Or.inr ⟨ha, hd, ?_⟩
    intro c hc
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> omega

theorem identity_intertwines (b : Nat) : Intertwines b id id id := by
  constructor
  · intro r hr; exact hr
  · intro c hc; exact hc
  · decide
  · intro p _ c _
    exact (Nat.mod_add_div (p + c) b).symm

/-- The explicit complementary triple really preserves the column equation. -/
theorem complement_intertwines {b : Nat} (hb : 2 ≤ b) :
    Intertwines b (fun p => 2 * b - 2 - p)
      (fun r => b - 1 - r) (fun c => 1 - c) := by
  constructor
  · intro r hr; omega
  · intro c hc; omega
  · decide
  · intro p hp c hc
    have hq : (p + c) / b < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hr : (p + c) % b < b := Nat.mod_lt _ (by omega)
    have hm := Nat.mod_add_div (p + c) b
    rcases eq_zero_or_one hq with h0 | h1
    · simp only [h0, Nat.mul_zero, Nat.add_zero] at hm
      simp only [h0, Nat.sub_zero, Nat.mul_one]
      omega
    · simp only [h1, Nat.mul_one] at hm
      simp only [h1, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      omega

/-- A universal symmetry preserving the physical zero carry is trivial. -/
theorem rooted_intertwining_is_identity {b : Nat} (hb : 2 ≤ b)
    {a d k : Nat → Nat} (h : Intertwines b a d k) (hroot : k 0 = 0) :
    (∀ p, p ≤ 2 * b - 2 → a p = p) ∧ (∀ r, r < b → d r = r) := by
  rcases carry_cases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · obtain ⟨hd, ha⟩ := identity_of_carry_identity hb h h0 h1
    exact ⟨ha, hd⟩
  · omega

end P196.PaperCarryCentralizer
