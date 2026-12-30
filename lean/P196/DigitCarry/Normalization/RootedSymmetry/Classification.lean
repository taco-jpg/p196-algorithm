import P196.DigitCarry.Normalization.RootedSymmetry.Local

/-!
# Classification of state-conditioned carry-preserving local symmetries

Q09 rigidity_proof.md, the extended local symmetry class. For a permutation
of the ten output digits, a lift exists precisely when zero and nine are
fixed. The coefficient maps are automatically permutations of 0..18, and
their values are uniquely determined on that alphabet for carries 0 and 1.
-/

namespace PaperRootedSymmetry

structure DigitPermutation (π : Nat → Nat) : Prop where
  bound : ∀ d, d < 10 → π d < 10
  injective : ∀ d e, d < 10 → e < 10 → π d = π e → d = e
  surjective : ∀ d, d < 10 → ∃ e, e < 10 ∧ π e = d

structure CoefficientPermutation (f : Nat → Nat) : Prop where
  bound : ∀ p, p ≤ 18 → f p ≤ 18
  injective : ∀ p q, p ≤ 18 → q ≤ 18 → f p = f q → p = q
  surjective : ∀ q, q ≤ 18 → ∃ p, p ≤ 18 ∧ f p = q

theorem digitPermutation {π a} (h : LocalLift π a) : DigitPermutation π :=
  ⟨h.digit_bound, h.digit_injective, h.digit_surjective⟩

/-- Unique possible coefficient value on the admissible local domain. -/
def canonicalLift (π : Nat → Nat) (c p : Nat) : Nat :=
  π ((p + c) % 10) + 10 * ((p + c) / 10) - c

theorem lift_formula {π a} (h : LocalLift π a) (c p : Nat)
    (hc : c ≤ 1) (hp : p ≤ 18) :
    a c p = canonicalLift π c p := by
  have he := h.intertwines c p hc hp
  unfold canonicalLift
  omega

theorem lift_unique {π a b} (ha : LocalLift π a) (hb : LocalLift π b) :
    ∀ c p, c ≤ 1 → p ≤ 18 → a c p = b c p := by
  intro c p hc hp
  rw [lift_formula ha c p hc hp, lift_formula hb c p hc hp]

/-- The two missing digit/carry pairs are the only range obstructions. -/
private theorem encoded_range (c p d : Nat) (hc : c ≤ 1) (hp : p ≤ 18)
    (hd : d < 10)
    (hz : (p + c) % 10 ≠ 0 → d ≠ 0)
    (hn : (p + c) % 10 ≠ 9 → d ≠ 9) :
    c ≤ d + 10 * ((p + c) / 10) ∧
      d + 10 * ((p + c) / 10) ≤ 18 + c := by
  have hk : (p + c) / 10 ≤ 1 := by omega
  have hr := Nat.mod_add_div (p + c) 10
  have hm := Nat.mod_lt (p + c) (by decide : 0 < 10)
  by_cases hc0 : c = 0
  · by_cases hk0 : (p + c) / 10 = 0
    · omega
    · have hr9 : (p + c) % 10 ≠ 9 := by omega
      have hd9 := hn hr9
      omega
  · by_cases hk0 : (p + c) / 10 = 0
    · have hr0 : (p + c) % 10 ≠ 0 := by omega
      have hd0 := hz hr0
      omega
    · omega

theorem canonicalLift_range (π : Nat → Nat) (hπ : DigitPermutation π)
    (hzero : π 0 = 0) (hnine : π 9 = 9) (c p : Nat)
    (hc : c ≤ 1) (hp : p ≤ 18) :
    c ≤ π ((p + c) % 10) + 10 * ((p + c) / 10) ∧
      π ((p + c) % 10) + 10 * ((p + c) / 10) ≤ 18 + c := by
  have hd : (p + c) % 10 < 10 := Nat.mod_lt _ (by decide)
  apply encoded_range c p _ hc hp (hπ.bound _ hd)
  · intro hne heq
    exact hne (hπ.injective _ 0 hd (by decide) (heq.trans hzero.symm))
  · intro hne heq
    exact hne (hπ.injective _ 9 hd (by decide) (heq.trans hnine.symm))

/-- Fixing both missing-pair digits suffices, including at the coefficient
alphabet boundaries where natural subtraction could otherwise truncate. -/
theorem canonicalLift_local (π : Nat → Nat) (hπ : DigitPermutation π)
    (hzero : π 0 = 0) (hnine : π 9 = 9) : LocalLift π (canonicalLift π) := by
  refine ⟨hπ.bound, hπ.injective, hπ.surjective, ?_, ?_⟩
  · intro c p hc hp
    have hr := canonicalLift_range π hπ hzero hnine c p hc hp
    unfold canonicalLift
    omega
  · intro c p hc hp
    have hr := canonicalLift_range π hπ hzero hnine c p hc hp
    unfold canonicalLift
    omega

theorem lift_exists_iff (π : Nat → Nat) (hπ : DigitPermutation π) :
    (∃ a, LocalLift π a) ↔ π 0 = 0 ∧ π 9 = 9 := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨fixes_zero ha, fixes_nine ha⟩
  · rintro ⟨hzero, hnine⟩
    exact ⟨canonicalLift π, canonicalLift_local π hπ hzero hnine⟩

/-- Exact characterization of every lift on the local coefficient domain. -/
theorem localLift_iff_formula (π : Nat → Nat) (a : Nat → Nat → Nat)
    (hπ : DigitPermutation π) :
    LocalLift π a ↔
      π 0 = 0 ∧ π 9 = 9 ∧
        ∀ c p, c ≤ 1 → p ≤ 18 → a c p = canonicalLift π c p := by
  constructor
  · intro h
    exact ⟨fixes_zero h, fixes_nine h, lift_formula h⟩
  · rintro ⟨hzero, hnine, hformula⟩
    have h := canonicalLift_local π hπ hzero hnine
    refine ⟨hπ.bound, hπ.injective, hπ.surjective, ?_, ?_⟩
    · intro c p hc hp
      rw [hformula c p hc hp]
      exact h.coefficient_bound c p hc hp
    · intro c p hc hp
      rw [hformula c p hc hp]
      exact h.intertwines c p hc hp

theorem coefficient_injective {π a} (h : LocalLift π a) (c : Nat) (hc : c ≤ 1)
    (p q : Nat) (hp : p ≤ 18) (hq : q ≤ 18) (heq : a c p = a c q) : p = q := by
  have he1 := h.intertwines c p hc hp
  have he2 := h.intertwines c q hc hq
  have hpmod : (p + c) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hqmod : (q + c) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hpb := h.digit_bound _ hpmod
  have hqb := h.digit_bound _ hqmod
  have hdigit : π ((p + c) % 10) = π ((q + c) % 10) := by omega
  have hcarry : (p + c) / 10 = (q + c) / 10 := by omega
  have hmod := h.digit_injective _ _ hpmod hqmod hdigit
  have hpdiv := Nat.mod_add_div (p + c) 10
  have hqdiv := Nat.mod_add_div (q + c) 10
  omega

/-- Construct a coefficient preimage from a digit preimage, retaining the
desired outgoing carry and proving both boundary exclusions explicitly. -/
theorem coefficient_surjective {π a} (h : LocalLift π a) (c : Nat) (hc : c ≤ 1)
    (q : Nat) (hq : q ≤ 18) : ∃ p, p ≤ 18 ∧ a c p = q := by
  obtain ⟨d, hd, hpre⟩ := h.digit_surjective ((q + c) % 10) (Nat.mod_lt _ (by decide))
  have hz := fixes_zero h
  have hn := fixes_nine h
  have hr := encoded_range c q d hc hq hd
    (fun hne hd0 => hne (by simpa only [hd0, hz] using hpre.symm))
    (fun hne hd9 => hne (by simpa only [hd9, hn] using hpre.symm))
  let p := d + 10 * ((q + c) / 10) - c
  have hp : p ≤ 18 := by dsimp [p]; omega
  have he : p + c = d + 10 * ((q + c) / 10) := by dsimp [p]; omega
  have hm : (p + c) % 10 = d := by rw [he]; omega
  have hk : (p + c) / 10 = (q + c) / 10 := by rw [he]; omega
  have hout := h.intertwines c p hc hp
  rw [hm, hk, hpre] at hout
  have hqdiv := Nat.mod_add_div (q + c) 10
  exact ⟨p, hp, by omega⟩

/-- The weaker bounded/intertwining LocalLift definition already implies
the two coefficient bijections demanded by the paper's symmetry class. -/
theorem coefficient_permutation {π a} (h : LocalLift π a) (c : Nat) (hc : c ≤ 1) :
    CoefficientPermutation (a c) :=
  ⟨fun p hp => h.coefficient_bound c p hc hp,
    fun p q hp hq heq => coefficient_injective h c hc p q hp hq heq,
    fun q hq => coefficient_surjective h c hc q hq⟩

theorem bijective_lift_exists_iff (π : Nat → Nat) (hπ : DigitPermutation π) :
    (∃ a, LocalLift π a ∧ ∀ c, c ≤ 1 → CoefficientPermutation (a c)) ↔
      π 0 = 0 ∧ π 9 = 9 := by
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨fixes_zero ha, fixes_nine ha⟩
  · rintro ⟨hzero, hnine⟩
    have h := canonicalLift_local π hπ hzero hnine
    exact ⟨canonicalLift π, h, fun c hc => coefficient_permutation h c hc⟩

end PaperRootedSymmetry
