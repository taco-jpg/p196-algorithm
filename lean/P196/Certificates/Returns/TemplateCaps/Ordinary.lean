import P196.DigitCarry.Centres.ThreeRun.Folds
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility

/-! The literal counterexample family is realized by canonical positive
ordinary integers with exactly n decimal digits, all 5. Normalization and
folding are derived from the actual carry map and ordinary step bridge. -/

namespace PaperTemplateCaps

open Agent109 PaperThreeRun

def tenWord (n : Nat) : Word := List.replicate n 10
def successorWord (n : Nat) : Word := three 1 2 1 (n-1)
def fiveDigits (n : Nat) : Word := List.replicate n 5
def seed (n : Nat) : Nat := evalL (fiveDigits n)

theorem fiveDigits_canonical (n : Nat) : Canon (fiveDigits n) := by
  apply (canon_iff _).mpr
  constructor
  · intro y hy
    have he := (List.mem_replicate.mp hy).2
    omega
  · intro x hx
    by_cases hn : n = 0
    · simp only [fiveDigits, hn, List.replicate_zero, List.getLast?_nil] at hx
      contradiction
    · simp only [fiveDigits, List.getLast?_replicate, hn, if_false, Option.some.injEq] at hx
      omega

theorem seed_positive (n : Nat) (hn : 0 < n) : 0 < seed n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [seed, fiveDigits, List.replicate_succ, evalL]
    omega

theorem seed_digits (n : Nat) : digits (seed n) = List.replicate n 5 :=
  digits_evalL _ (fiveDigits_canonical n)

theorem seed_width (n : Nat) : (digits (seed n)).length = n := by
  rw [seed_digits, List.length_replicate]

theorem seed_injective (n m : Nat) (he : seed n = seed m) : n = m := by
  have hh := congrArg (fun x => (digits x).length) he
  simpa only [seed_width] using hh

theorem seed_profile (n : Nat) : pairWord (seed n) = tenWord n := by
  rw [pairWord, seed_digits, pair_replicate]
  rfl

theorem tenWord_valid (n : Nat) : Bounded (tenWord n) ∧ (tenWord n).reverse = tenWord n := by
  constructor
  · intro a ha
    have he := (List.mem_replicate.mp ha).2
    omega
  · exact List.reverse_replicate

theorem normalize_tenWord (n : Nat) (hn : 0 < n) :
    normalize (tenWord n) 0 = [0] ++ List.replicate (n-1) 1 ++ [1] := by
  have he : n-1+1=n := by omega
  simpa only [Nat.reduceAdd, Nat.reduceSub, he, tenWord] using
    normalize_one_high 1 (n-1) (by decide) (by decide)

theorem fold_tenWord (n : Nat) (hn : 0 < n) : stepWord (tenWord n) = successorWord n := by
  have he : n-1+1=n := by omega
  simpa only [Nat.reduceAdd, Nat.reduceMul, he, tenWord, successorWord] using
    fold_one_high 1 (n-1) (by decide) (by decide)

theorem seed_successor_profile (n : Nat) (hn : 0 < n) :
    pairWord (Lychrel196.step (seed n)) = successorWord n := by
  rw [Compat.step_eq, pairWord_step, seed_profile, fold_tenWord n hn]

theorem successor_literal (n : Nat) :
    successorWord n = [1] ++ List.replicate (n-1) 2 ++ [1] := by
  simp only [successorWord, three, List.replicate_one]

theorem successor_length (n : Nat) (hn : 0 < n) : (successorWord n).length = n+1 := by
  rw [successorWord, three_length]
  omega

theorem successor_normalization (n : Nat) :
    normalize (successorWord n) 0 = successorWord n :=
  normalize_three_low 1 2 1 (n-1) (by decide) (by decide)

theorem successor_symmetric (n : Nat) : (successorWord n).reverse = successorWord n :=
  three_reverse 1 2 1 (n-1)

theorem seed_second_step_palindrome (n : Nat) (hn : 0 < n) :
    Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step (seed n))) := by
  apply (Compat.palindrome_eq _).mpr
  rw [Compat.step_eq]
  apply (step_palindrome_iff _).mpr
  rw [seed_successor_profile n hn, successor_normalization, successor_symmetric]

theorem seed_orbit_two_palindrome (n : Nat) (hn : 0 < n) :
    Lychrel196.Palindrome (Lychrel196.orbit (seed n) 2) :=
  seed_second_step_palindrome n hn

end PaperTemplateCaps
