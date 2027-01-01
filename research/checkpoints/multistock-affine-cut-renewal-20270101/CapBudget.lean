import Std

/-!
Abstract arithmetic consumers for the multi-stock exterior renewal obstruction.
UNCOMPILED: no Lean 4.19 executable in authoring environment.
These are not an executable-reversal bridge or a Lychrel witness.
-/
namespace MultiStockRenewal

def Envelope (L : Nat) (S : Nat → Prop) (i : Nat) : Prop :=
  S i ∨ ∃ j, S j ∧ j ≤ L ∧ i = L - j

theorem envelope_mirror (L : Nat) (S : Nat → Prop) (i : Nat)
    (hi : i ≤ L) (hs : Envelope L S i) : Envelope L S (L - i) := by
  rcases hs with hs | ⟨j, hj, hjL, heq⟩
  · exact Or.inr ⟨i, hs, hi, rfl⟩
  · apply Or.inl
    have h : L - i = j := by omega
    rw [h]
    exact hj

theorem support_in_envelope (L : Nat) (S : Nat → Prop)
    (support : Nat → Nat → Prop)
    (initial : ∀ i, support 0 i → S i)
    (step : ∀ t i, support (t + 1) i →
      support t i ∨ ∃ j, support t j ∧ j ≤ L ∧ i = L - j) :
    ∀ t i, support t i → Envelope L S i := by
  intro t
  induction t with
  | zero =>
    intro i hi
    exact Or.inl (initial i hi)
  | succ t ih =>
    intro i hi
    rcases step t i hi with h | ⟨j, hj, hjL, heq⟩
    · exact ih i h
    · rw [heq]
      exact envelope_mirror L S j hjL (ih j hj)

theorem cap_free_charge_bound (M T : Nat) (s : Nat → Int)
    (initial : s 0 ≤ 0) (terminal : -(M : Int) ≤ s T)
    (drop : ∀ t, t < T → s (t + 1) ≤ s t - 1) : T ≤ M := by
  have bound : ∀ k, k ≤ T → s k ≤ s 0 - (k : Int) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ T := by omega
      have ht : k < T := by omega
      have h1 := ih hk'
      have h2 := drop k ht
      omega
  have hb := bound T (Nat.le_refl T)
  omega

def clockSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => clockSum f n + f n

theorem max_eq_add_gap (a b : Nat) : max a b = a + (b - a) := by
  by_cases hab : a ≤ b
  · rw [Nat.max_eq_right hab]
    omega
  · have hba : b ≤ a := by omega
    rw [Nat.max_eq_left hba]
    omega

theorem cap_budget (h l g c : Nat → Nat)
    (step : ∀ t, h (t+1) + c t = max (h t) (l t) + g t) :
    ∀ T, h T + clockSum c T =
      h 0 + clockSum g T + clockSum (fun t => l t - h t) T := by
  intro T
  induction T with
  | zero => simp [clockSum]
  | succ T ih =>
    have ht := step T
    rw [max_eq_add_gap] at ht
    simp only [clockSum]
    omega

theorem recurrent_cap_budget (h l g c : Nat → Nat) (T : Nat)
    (step : ∀ t, h (t+1) + c t = max (h t) (l t) + g t)
    (returns : h T = h 0) :
    clockSum c T = clockSum g T + clockSum (fun t => l t - h t) T := by
  have hb := cap_budget h l g c step T
  omega

end MultiStockRenewal

#print axioms MultiStockRenewal.support_in_envelope
#print axioms MultiStockRenewal.cap_free_charge_bound
#print axioms MultiStockRenewal.recurrent_cap_budget
