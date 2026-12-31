import P196.Automata.FoldedTransducer.ArithmeticGuard.Numeric

/-! Exact arithmetic profiles for the collared-nine words arising in the
odd-width near-full18 predecessor analysis. These are guard classifications,
not an orbit-entry theorem or a universal future-safety conclusion. -/
namespace P196.OriginalArithmeticGuard.CollaredNine

open P196.OriginalArithmeticGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def collarWord (a b c n : Nat) : Word :=
  ⟨([a] ++ List.replicate n 9) ++ [b], some c⟩

theorem prefix_nine_residue (a n : Nat) (ha : a < 33) :
    pairMod33 ([a] ++ List.replicate n 9) =
      if n % 2 = 0 then a else (10 * a + 9) % 33 := by
  induction n with
  | zero => simp [pairMod33, Nat.mod_eq_of_lt ha]
  | succ n ih =>
      rw [List.replicate_succ', ← List.append_assoc, pairMod33_append, ih]
      by_cases he : n % 2 = 0
      · have ho : (n + 1) % 2 ≠ 0 := by omega
        simp only [if_pos he, if_neg ho]
      · have he' : (n + 1) % 2 = 0 := by omega
        simp only [if_neg he, if_pos he']
        omega

theorem collar_residue (a b c n : Nat) (ha : a < 33) :
    foldedResidue33 (collarWord a b c n) =
      if n % 2 = 0
      then (2 * a + 20 * b + c) % 33
      else (2 * a + 2 * b + 15 + 10 * c) % 33 := by
  have hp : pairMod33 (([a] ++ List.replicate n 9) ++ [b]) =
      (10 * (if n % 2 = 0 then a else (10 * a + 9) % 33) + b) % 33 := by
    rw [pairMod33_append, prefix_nine_residue a n ha]
  have hl : (([a] ++ List.replicate n 9) ++ [b]).length = n + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    omega
  change (if (([a] ++ List.replicate n 9) ++ [b]).length % 2 = 0
    then (20 * pairMod33 (([a] ++ List.replicate n 9) ++ [b]) + c) % 33
    else (2 * pairMod33 (([a] ++ List.replicate n 9) ++ [b]) + 10 * c) % 33) = _
  rw [hl]
  by_cases he : n % 2 = 0
  · have he' : (n + 2) % 2 = 0 := by omega
    simp only [if_pos he', if_pos he, hp]
    omega
  · have he' : (n + 2) % 2 ≠ 0 := by omega
    simp only [if_neg he', if_neg he, hp]
    omega

private theorem collar_ne_singleton (a b c n k d : Nat) :
    collarWord a b c n ≠ (⟨[k], some d⟩ : Word) := by
  intro h
  have hl := congrArg (fun w : Word => w.pairs.length) h
  simp only [collarWord, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate] at hl
  omega

theorem G_collar_iff (a b c n : Nat) (ha : a < 33) :
    G (collarWord a b c n) ↔
      if n % 2 = 0
      then ((2 * a + 20 * b + c) % 33 = 11 ∨
        (2 * a + 20 * b + c) % 33 = 22)
      else ((2 * a + 2 * b + 15 + 10 * c) % 33 = 11 ∨
        (2 * a + 2 * b + 15 + 10 * c) % 33 = 22) := by
  have h0 := collar_ne_singleton a b c n 7 18
  have h1 := collar_ne_singleton a b c n 15 16
  rw [G_iff_foldedResidue33]
  by_cases he : n % 2 = 0
  · simp only [h0, h1, false_or, collar_residue a b c n ha, if_pos he]
  · simp only [h0, h1, false_or, collar_residue a b c n ha, if_neg he]

theorem odd_guarded_profiles (a b c n : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 8)
    (hc0 : 10 ≤ c) (hc18 : c ≤ 18) (hce : c % 2 = 0)
    (hn : n % 2 = 1) :
    G (collarWord a b c n) ↔
      (a + b = 3 ∧ c = 10) ∨
      (a + b = 4 ∧ c = 12) ∨
      (a + b = 6 ∧ c = 16) ∨
      (a + b = 7 ∧ c = 18) ∨
      (a + b = 14 ∧ c = 10) ∨
      (a + b = 16 ∧ c = 14) ∨
      (a + b = 17 ∧ c = 16) := by
  rw [G_collar_iff a b c n (by omega), if_neg (by omega)]
  have hc : c = 10 ∨ c = 12 ∨ c = 14 ∨ c = 16 ∨ c = 18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

theorem even_guarded_profiles (a b c n : Nat)
    (ha0 : 1 ≤ a) (ha9 : a ≤ 9) (hb : b ≤ 8)
    (hc0 : 10 ≤ c) (hc18 : c ≤ 18) (hce : c % 2 = 0)
    (hn : n % 2 = 0) :
    G (collarWord a b c n) ↔
      (c + 2 * a = 2 * b ∧ b % 3 ≠ 0) ∨
      (c + 2 * a = 2 * b + 22 ∧ b % 3 ≠ 2) := by
  rw [G_collar_iff a b c n (by omega), if_pos hn]
  omega

#print axioms prefix_nine_residue
#print axioms collar_residue
#print axioms G_collar_iff
#print axioms odd_guarded_profiles
#print axioms even_guarded_profiles

end P196.OriginalArithmeticGuard.CollaredNine
