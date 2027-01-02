import P196.Foundations.LychrelDigitSums

namespace SafeComponent

/-- An actual finite nonpalindromic path ending at its first palindrome. -/
inductive FirstHit (f : Nat → Nat) (pal : Nat → Prop) (p : Nat) :
    Nat → Prop where
  | stop : pal p → FirstHit f pal p p
  | step {n : Nat} : ¬ pal n → FirstHit f pal p (f n) → FirstHit f pal p n

/-- The undirected component using only outgoing edges of nonpalindromes. -/
inductive Connected (f : Nat → Nat) (pal : Nat → Prop) (root : Nat) :
    Nat → Prop where
  | refl : Connected f pal root root
  | forward {n : Nat} : Connected f pal root n → ¬ pal n →
      Connected f pal root (f n)
  | backward {n : Nat} : Connected f pal root (f n) → ¬ pal n →
      Connected f pal root n

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => iterate f k (f n)

theorem iterate_succ_right (f : Nat → Nat) (k n : Nat) :
    iterate f (k+1) n = f (iterate f k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change iterate f (k+1) (f n) = f (iterate f k (f n))
    exact ih (f n)

theorem firstHit_next {f : Nat → Nat} {pal : Nat → Prop} {p n : Nat}
    (hn : ¬ pal n) (h : FirstHit f pal p n) : FirstHit f pal p (f n) := by
  cases h with
  | stop hp => exact False.elim (hn hp)
  | step _ hnext => exact hnext

theorem firstHit_le {f : Nat → Nat} {pal : Nat → Prop} {p n : Nat}
    (hf : ∀ x, x ≤ f x) (h : FirstHit f pal p n) : n ≤ p := by
  induction h with
  | stop _ => exact Nat.le_refl p
  | step _ _ ih => exact Nat.le_trans (hf _) ih

theorem firstHit_of_iterate {f : Nat → Nat} {pal : Nat → Prop}
    [DecidablePred pal] {t n : Nat} (h : pal (iterate f t n)) :
    ∃ p, FirstHit f pal p n := by
  induction t generalizing n with
  | zero => exact ⟨n, FirstHit.stop h⟩
  | succ t ih =>
    by_cases hn : pal n
    · exact ⟨n, FirstHit.stop hn⟩
    · obtain ⟨p, hp⟩ := ih (n := f n) (by simpa [iterate] using h)
      exact ⟨p, FirstHit.step hn hp⟩

theorem connected_firstHit {f : Nat → Nat} {pal : Nat → Prop}
    {p root n : Nat} (hroot : FirstHit f pal p root)
    (h : Connected f pal root n) : FirstHit f pal p n := by
  induction h with
  | refl => exact hroot
  | forward _ hn ih => exact firstHit_next hn ih
  | backward _ hn ih => exact FirstHit.step hn ih

/-- A nondecreasing numeric map and an unbounded actual safe component
    certify that the specified finite root never reaches a palindrome. -/
theorem unbounded_component {f : Nat → Nat} {pal : Nat → Prop}
    [DecidablePred pal] {root : Nat} (hf : ∀ x, x ≤ f x)
    (hunb : ∀ B : Nat, ∃ n, Connected f pal root n ∧ B < n) :
    ∀ t : Nat, ¬ pal (iterate f t root) := by
  intro t hit
  obtain ⟨p, hp⟩ := firstHit_of_iterate hit
  obtain ⟨n, hn, gt⟩ := hunb p
  have bound : n ≤ p := firstHit_le hf (connected_firstHit hp hn)
  exact (Nat.not_lt_of_ge bound) gt

/-- The generic iterator agrees with the original repository's numeric orbit. -/
theorem original_iterate_eq (n t : Nat) :
    iterate Lychrel196.step t n = Lychrel196.orbit n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_right, ih]
    rfl

/-- Original-definition adapter, with no extra assumption about the map. -/
theorem original_lychrel_of_unbounded_component (root : Nat)
    (hunb : ∀ B : Nat, ∃ n,
      Connected Lychrel196.step Lychrel196.Palindrome root n ∧ B < n) :
    Lychrel196.IsLychrel root := by
  letI : DecidablePred Lychrel196.Palindrome := fun n => inferInstance
  have hf : ∀ x, x ≤ Lychrel196.step x := by
    intro x
    unfold Lychrel196.step
    omega
  have safe := unbounded_component hf hunb
  intro t
  rw [← original_iterate_eq root t]
  exact safe t

theorem original_positive_existence_of_unbounded_component (root : Nat)
    (hunb : ∀ B : Nat, ∃ n,
      Connected Lychrel196.step Lychrel196.Palindrome root n ∧ B < n) :
    ∃ n : Nat, 0 < n ∧ Lychrel196.IsLychrel n := by
  have hs := original_lychrel_of_unbounded_component root hunb
  have hp : 0 < root := by
    cases root with
    | zero => exact False.elim (hs 0 (by decide))
    | succ n => exact Nat.zero_lt_succ n
  exact ⟨root, hp, hs⟩

end SafeComponent
