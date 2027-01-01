import P196.Foundations.LychrelDigitSums

/- Research-only draft: not built in this environment. -/
namespace P196AffineContact
open Lychrel196

theorem orbit_add (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step (orbit n (a + b)) = step (orbit (orbit n a) b)
    rw [ih]

theorem variable_time_return
    (W T R : Nat → Nat) (M : Nat)
    (hpositive : 0 < W M)
    (htime : ∀ m, M ≤ m → 0 < T m)
    (hclosed : ∀ m, M ≤ m → M ≤ R m)
    (hreturn : ∀ m, M ≤ m → orbit (W m) (T m) = W (R m))
    (hsafe : ∀ m, M ≤ m → ∀ k, k < T m → ¬ Palindrome (orbit (W m) k)) :
    ∃ n, 0 < n ∧ IsLychrel n := by
  refine ⟨W M, hpositive, ?_⟩
  have hall : ∀ k : Nat, ∀ m : Nat, M ≤ m → ¬ Palindrome (orbit (W m) k) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro m hm
      by_cases hk : k < T m
      · exact hsafe m hm k hk
      · have hp := htime m hm
        have hd : T m + (k - T m) = k := by omega
        have hlt : k - T m < k := by omega
        rw [← hd, orbit_add, hreturn m hm]
        exact ih (k - T m) hlt (R m) (hclosed m hm)
  exact fun k => hall k M (Nat.le_refl M)

theorem variable_time_existence
    (W T R : Nat → Nat) (M : Nat)
    (hpositive : 0 < W M)
    (htime : ∀ m, M ≤ m → 0 < T m)
    (hclosed : ∀ m, M ≤ m → M ≤ R m)
    (hreturn : ∀ m, M ≤ m → orbit (W m) (T m) = W (R m))
    (hsafe : ∀ m, M ≤ m → ∀ k, k < T m → ¬ Palindrome (orbit (W m) k)) :
    DecimalLychrelExistence := by
  obtain ⟨n, _, hn⟩ := variable_time_return W T R M hpositive htime hclosed hreturn hsafe
  exact ⟨n, hn⟩

#print axioms variable_time_return
#print axioms variable_time_existence
end P196AffineContact
