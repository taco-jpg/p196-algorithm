import P196.Foundations.LychrelDigitSums

/-!
One literal first-palindrome-at-eight control for the surviving 17159 row.
The seed is 9300050082990931, not 196. Every digit function and terminal
carry below belongs to the SAME ordinary orbit stated in the conclusion.
Status: complete excluded proof source; native verification pending.
The small canonical helper follows the inspected Foundation-only pattern
in researcher92's frozen318956a1 control source. No owner92 endpoint is used.
-/
namespace P196.Direct196Nongrowth.OuterOne17159LiteralControl

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def digits (n i : Nat) : Nat := (n / 10 ^ i) % 10

private theorem digits_bounded (n i : Nat) : digits n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  unfold digits
  omega

private theorem canonical_of_certificate (n L : Nat)
    (h : 0 < L ∧ 0 < digits n (L - 1) ∧ value (digits n) L = n) :
    Canonical n (digits n) L := by
  exact ⟨h.1, fun i _ => digits_bounded n i, h.2.1, h.2.2⟩

/-- Literal orbit, nine actual canonical rows, eight actual terminal carries,
first palindrome at time8, exact source/U/Q pair words, and both residues. -/
theorem literal_control_first_hit_eight :
  0 < 9300050082990931 ∧
  (List.range 9).map (orbit 9300050082990931) =
    [9300050082990931,
     10691042883490970,
     18600481707510571,
     36102052425911252,
     61314004850931415,
     112727910690972731,
     250007006710699942,
     500003024311399994,
     999996137731699999] ∧
  (Canonical (orbit 9300050082990931 0) (digits (orbit 9300050082990931 0)) 16 ∧
   Canonical (orbit 9300050082990931 1) (digits (orbit 9300050082990931 1)) 17 ∧
   Canonical (orbit 9300050082990931 2) (digits (orbit 9300050082990931 2)) 17 ∧
   Canonical (orbit 9300050082990931 3) (digits (orbit 9300050082990931 3)) 17 ∧
   Canonical (orbit 9300050082990931 4) (digits (orbit 9300050082990931 4)) 17 ∧
   Canonical (orbit 9300050082990931 5) (digits (orbit 9300050082990931 5)) 18 ∧
   Canonical (orbit 9300050082990931 6) (digits (orbit 9300050082990931 6)) 18 ∧
   Canonical (orbit 9300050082990931 7) (digits (orbit 9300050082990931 7)) 18 ∧
   Canonical (orbit 9300050082990931 8) (digits (orbit 9300050082990931 8)) 18) ∧
  [carry (columnSum (digits (orbit 9300050082990931 0)) 16) 16,
   carry (columnSum (digits (orbit 9300050082990931 1)) 17) 17,
   carry (columnSum (digits (orbit 9300050082990931 2)) 17) 17,
   carry (columnSum (digits (orbit 9300050082990931 3)) 17) 17,
   carry (columnSum (digits (orbit 9300050082990931 4)) 17) 17,
   carry (columnSum (digits (orbit 9300050082990931 5)) 18) 18,
   carry (columnSum (digits (orbit 9300050082990931 6)) 18) 18,
   carry (columnSum (digits (orbit 9300050082990931 7)) 18) 18] = [1,0,0,0,1,0,0,0] ∧
  (Palindrome (orbit 9300050082990931 8) ∧
    ∀ t : Nat, t < 8 → ¬ Palindrome (orbit 9300050082990931 t)) ∧
  (List.range 16).map
      (fun i => columnSum (digits (orbit 9300050082990931 0)) 16 i) =
    [10,6,9,0,9,14,2,8,8,2,14,9,0,9,6,10] ∧
  (List.range 17).map
      (fun i => columnSum (digits (orbit 9300050082990931 1)) 17 i) =
    [1,7,15,9,10,4,7,10,16,10,7,4,10,9,15,7,1] ∧
  (List.range 17).map
      (fun i => columnSum (digits (orbit 9300050082990931 4)) 17 i) =
    [11,2,7,2,7,9,0,9,16,9,0,9,7,2,7,2,11] ∧
  (∀ t : Nat, t ≤ 8 →
    orbit 9300050082990931 t % 3 ≠ 0 ∧ orbit 9300050082990931 t % 11 = 0) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      apply canonical_of_certificate
      decide
  · decide
  · constructor
    · decide
    · have h : ∀ t : Fin 8, ¬ Palindrome (orbit 9300050082990931 t.val) := by decide
      intro t ht
      exact h ⟨t, ht⟩
  · decide
  · decide
  · decide
  · have h : ∀ t : Fin 9,
        orbit 9300050082990931 t.val % 3 ≠ 0 ∧ orbit 9300050082990931 t.val % 11 = 0 := by decide
    intro t ht
    exact h ⟨t, by omega⟩

#print axioms literal_control_first_hit_eight

end P196.Direct196Nongrowth.OuterOne17159LiteralControl
