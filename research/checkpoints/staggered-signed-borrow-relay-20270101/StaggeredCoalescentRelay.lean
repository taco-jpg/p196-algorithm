import P196.Foundations.LychrelDigitSums

/- Research draft: not compiler-checked. No physical macro witness is asserted. -/
namespace P196.StaggeredCoalescentRelay
open Lychrel196

private theorem orbit_add_local (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Nat.add_succ, orbit, ih]

private theorem orbit_succ_congr_local {n m : Nat} (h : step n = step m)
    (k : Nat) : orbit n (k + 1) = orbit m (k + 1) := by
  induction k with
  | zero => simpa [orbit] using h
  | succ k ih =>
    change step (orbit n (k + 1)) = step (orbit m (k + 1))
    rw [ih]

private theorem orbit_pos_congr_local {n m k : Nat}
    (h : step n = step m) (hk : 0 < k) : orbit n k = orbit m k := by
  cases k with
  | zero => omega
  | succ k => exact orbit_succ_congr_local h k

private theorem macro_safe {S : Nat → Prop}
    (h : ∀ n, S n → ∃ t : Nat, 0 < t ∧ S (orbit n t) ∧
      ∀ j : Nat, j < t → ¬ Palindrome (orbit n j)) :
    ∀ n, S n → IsLychrel n := by
  have all : ∀ k n : Nat, S n → ¬ Palindrome (orbit n k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n hn
      obtain ⟨t, ht, hn', hs⟩ := h n hn
      by_cases hk : k < t
      · exact hs k hk
      · have hk' : k - t < k := by omega
        have he : t + (k - t) = k := by omega
        rw [← he, orbit_add_local]
        exact ih (k - t) hk' (orbit n t) hn'
  intro n hn k
  exact all k n hn

theorem exchange_orthant_iff (a b l r : Int) :
    (∃ L R : Int, l ≤ L ∧ r ≤ R ∧ L ≤ R + a ∧ R ≤ L + b) ↔
      0 ≤ a + b := by
  constructor
  · rintro ⟨L, R, _, _, hL, hR⟩
    omega
  · intro h
    by_cases hr : r ≤ l - a
    · exact ⟨l, l - a, by omega, by omega, by omega, by omega⟩
    · exact ⟨r + a, r, by omega, by omega, by omega, by omega⟩

private theorem common_bound (a b : Int) : ∃ c : Int, a ≤ c ∧ b ≤ c := by
  by_cases h : a ≤ b
  · exact ⟨b, h, by omega⟩
  · exact ⟨a, by omega, by omega⟩

theorem two_phase_bounds (a b c d l0 r0 l1 r1 : Int)
    (hg : 0 ≤ a + b + c + d) :
    ∃ L0 R0 L1 R1 : Int,
      l0 ≤ L0 ∧ r0 ≤ R0 ∧ l1 ≤ L1 ∧ r1 ≤ R1 ∧
      L1 ≤ R0 + a ∧ R1 ≤ L0 + b ∧ L0 ≤ L1 + c ∧ R0 ≤ R1 + d := by
  obtain ⟨l, hl0, hl1⟩ := common_bound l0 (r1 - b)
  obtain ⟨r, hr0, hr1⟩ := common_bound r0 (l1 - a)
  have hg' : 0 ≤ (a + c) + (b + d) := by omega
  obtain ⟨L, R, hL, hR, heL, heR⟩ :=
    (exchange_orthant_iff (a + c) (b + d) l r).2 hg'
  exact ⟨L, R, R + a, L + b, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega⟩

private theorem transfer_macro {n s t : Nat} (he : step n = step s)
    (hn : ¬ Palindrome n) (ht : 0 < t)
    (hs : ∀ j : Nat, j ≤ t → ¬ Palindrome (orbit s j)) :
    orbit n t = orbit s t ∧ ∀ j : Nat, j ≤ t → ¬ Palindrome (orbit n j) := by
  constructor
  · exact orbit_pos_congr_local he ht
  · intro j hj
    by_cases hz : j = 0
    · subst j
      simpa [orbit] using hn
    · rw [orbit_pos_congr_local he (by omega : 0 < j)]
      exact hs j hj

/-- Actual numeric macro, with a safe coalescent endpoint, not literal
    equality of padded words. The macro length may depend on both scales. -/
def Macro (S T : Int → Int → Nat) (f g : Int → Int → Int)
    (l r : Int) : Prop :=
  ∀ x y : Int, l ≤ x → r ≤ y → ∃ t : Nat, 0 < t ∧
    step (orbit (S x y) t) = step (T (f x y) (g x y)) ∧
    ∀ j : Nat, j ≤ t → ¬ Palindrome (orbit (S x y) j)

theorem two_phase_original_existence
    (S0 S1 : Int → Int → Nat) (a b c d l0 r0 l1 r1 : Int)
    (hg : 0 ≤ a + b + c + d)
    (h0 : Macro S0 S1 (fun _ y => y + a) (fun x _ => x + b) l0 r0)
    (h1 : Macro S1 S0 (fun x _ => x + c) (fun _ y => y + d) l1 r1) :
    ∃ n : Nat, 0 < n ∧ IsLychrel n := by
  obtain ⟨L0, R0, L1, R1, hL0, hR0, hL1, hR1, h01L, h01R, h10L, h10R⟩ :=
    two_phase_bounds a b c d l0 r0 l1 r1 hg
  let I : Nat → Prop := fun n => ¬ Palindrome n ∧
    ((∃ x y : Int, L0 ≤ x ∧ R0 ≤ y ∧ step n = step (S0 x y)) ∨
     (∃ x y : Int, L1 ≤ x ∧ R1 ≤ y ∧ step n = step (S1 x y)))
  have closed : ∀ n, I n → ∃ t : Nat, 0 < t ∧ I (orbit n t) ∧
      ∀ j : Nat, j < t → ¬ Palindrome (orbit n j) := by
    intro n hn
    change ¬ Palindrome n ∧ _ at hn
    rcases hn with ⟨hn, ⟨x, y, hx, hy, he⟩ | ⟨x, y, hx, hy, he⟩⟩
    · obtain ⟨t, ht, hnext, hs⟩ := h0 x y (by omega) (by omega)
      obtain ⟨he', hs'⟩ := transfer_macro he hn ht hs
      refine ⟨t, ht, ?_, fun j hj => hs' j (by omega)⟩
      change ¬ Palindrome (orbit n t) ∧ _
      refine ⟨hs' t (by omega), Or.inr ⟨y + a, x + b, by omega, by omega, ?_⟩⟩
      rw [he']
      exact hnext
    · obtain ⟨t, ht, hnext, hs⟩ := h1 x y (by omega) (by omega)
      obtain ⟨he', hs'⟩ := transfer_macro he hn ht hs
      refine ⟨t, ht, ?_, fun j hj => hs' j (by omega)⟩
      change ¬ Palindrome (orbit n t) ∧ _
      refine ⟨hs' t (by omega), Or.inl ⟨x + c, y + d, by omega, by omega, ?_⟩⟩
      rw [he']
      exact hnext
  obtain ⟨t, ht, _, hs⟩ := h0 L0 R0 hL0 hR0
  have hs0 : ¬ Palindrome (S0 L0 R0) := by
    simpa [orbit] using hs 0 (by omega : 0 ≤ t)
  have hp : 0 < S0 L0 R0 := by
    by_cases hz : S0 L0 R0 = 0
    · have hp0 : Palindrome (S0 L0 R0) := by
        rw [hz]
        decide
      exact False.elim (hs0 hp0)
    · omega
  have hi : I (S0 L0 R0) :=
    ⟨hs0, Or.inl ⟨L0, R0, by omega, by omega, rfl⟩⟩
  exact ⟨S0 L0 R0, hp, macro_safe closed _ hi⟩

/- Centered-boundary arithmetic. The actual numeric run-boundary bridge
   remains a paper proof, not a formalized endpoint of this draft. -/
def NearSigned (r x y : Int) : Prop :=
  (y - r ≤ x ∧ x ≤ y + r) ∨ (-y - r ≤ x ∧ x ≤ -y + r)

theorem signed_near_comp {a b x y z : Int}
    (hxy : NearSigned a x y) (hyz : NearSigned b y z) :
    NearSigned (a + b) x z := by
  unfold NearSigned at *
  rcases hxy with h | h <;> rcases hyz with h' | h'
  · left; omega
  · right; omega
  · right; omega
  · left; omega

theorem homogeneous_carry_stable (s c : Nat) (hs : s ≤ 18) (hc : c ≤ 1) :
    (s + (s + c) / 10) / 10 = (s + c) / 10 := by omega

theorem centered_column_move (b L δ e : Int)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) :
    NearSigned 2 (2 * (b + e) - (L + δ)) (2 * b - L) ∧
    NearSigned 2 (2 * (L - b + e) - (L + δ)) (2 * b - L) := by
  constructor
  · left; omega
  · right; omega

theorem transport_all_clocks (B : Nat → Int → Prop)
    (hstep : ∀ t z, B (t + 1) z → ∃ w, B t w ∧ NearSigned 2 z w) :
    ∀ t z, B t z → ∃ w, B 0 w ∧ NearSigned (2 * (t : Int)) z w := by
  intro t
  induction t with
  | zero =>
    intro z hz
    exact ⟨z, hz, Or.inl ⟨by omega, by omega⟩⟩
  | succ t ih =>
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hstep t z hz
    obtain ⟨v, hv, hwv⟩ := ih w hw
    refine ⟨v, hv, ?_⟩
    have h := signed_near_comp hzw hwv
    have he : (2 : Int) + 2 * (t : Int) = 2 * ((t + 1 : Nat) : Int) := by omega
    rw [he] at h
    exact h

end P196.StaggeredCoalescentRelay
