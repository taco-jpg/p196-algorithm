import P196.OriginalArithmeticGuard.Product
import P196.OriginalArithmeticGuard.Numeric

namespace P196.OriginalArithmeticGuard
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def arithmeticStep (s : Fin 66) (q : Nat) : Fin 66 :=
  ⟨(10 * (s.val % 33) + q) % 33 + (if s.val < 33 then 33 else 0), by
    have hr := Nat.mod_lt (10 * (s.val % 33) + q) (by decide : 0 < 33)
    split <;> omega⟩

def stateResidue33 (s : Fin 66) (c : Option Nat) : Nat :=
  match c with
  | none => (11 * (s.val % 33)) % 33
  | some x => if s.val < 33 then (20 * (s.val % 33) + x) % 33
      else (2 * (s.val % 33) + 10 * x) % 33

def arithmeticDFA : DFA 66 where
  positive := by decide
  step := arithmeticStep
  final s c := decide (stateResidue33 s c = 11 ∨ stateResidue33 s c = 22)

theorem arithmeticStep_remainder (s : Fin 66) (q : Nat) :
    (arithmeticStep s q).val % 33 = (10 * (s.val % 33) + q) % 33 := by
  change ((10 * (s.val % 33) + q) % 33 + (if s.val < 33 then 33 else 0)) % 33 = _
  by_cases hs : s.val < 33
  · simp [hs, Nat.add_mod]
  · simp [hs]

theorem arithmeticStep_parity (s : Fin 66) (q : Nat) :
    (arithmeticStep s q).val / 33 = (s.val / 33 + 1) % 2 := by
  have hb := s.isLt
  have hr := Nat.mod_lt (10 * (s.val % 33) + q) (by decide : 0 < 33)
  change ((10 * (s.val % 33) + q) % 33 + (if s.val < 33 then 33 else 0)) / 33 = _
  split <;> omega

theorem arithmetic_run_remainder (s : Fin 66) (xs : List Nat) :
    (arithmeticDFA.run s xs).val % 33 =
      xs.foldl (fun a q => (10 * a + q) % 33) (s.val % 33) := by
  induction xs generalizing s with
  | nil => rfl
  | cons q qs ih =>
      rw [DFA.run_cons, ih]
      change qs.foldl (fun a q => (10 * a + q) % 33) ((arithmeticStep s q).val % 33) =
        qs.foldl (fun a q => (10 * a + q) % 33) ((10 * (s.val % 33) + q) % 33)
      rw [arithmeticStep_remainder]

theorem arithmetic_run_parity (s : Fin 66) (xs : List Nat) :
    (arithmeticDFA.run s xs).val / 33 = (s.val / 33 + xs.length) % 2 := by
  induction xs generalizing s with
  | nil =>
      have hb := s.isLt
      change s.val / 33 = (s.val / 33 + 0) % 2
      omega
  | cons q qs ih =>
      rw [DFA.run_cons, ih]
      change ((arithmeticStep s q).val / 33 + qs.length) % 2 =
        (s.val / 33 + (q :: qs).length) % 2
      rw [arithmeticStep_parity]
      simp only [List.length_cons]
      omega

theorem arithmetic_accepts (w : Word) :
    arithmeticDFA.accepts w ↔ foldedResidue33 w = 11 ∨ foldedResidue33 w = 22 := by
  let s := arithmeticDFA.run arithmeticDFA.start w.pairs
  have hr : s.val % 33 = pairMod33 w.pairs := by
    simpa only [s, pairMod33, DFA.start, Nat.zero_mod]
      using arithmetic_run_remainder arithmeticDFA.start w.pairs
  have hp : s.val / 33 = w.pairs.length % 2 := by
    simpa only [s, DFA.start, Nat.zero_div, Nat.zero_add]
      using arithmetic_run_parity arithmeticDFA.start w.pairs
  have he : stateResidue33 s w.center = foldedResidue33 w := by
    cases hc : w.center with
    | none => simp [stateResidue33, foldedResidue33, hc, hr]
    | some c =>
        by_cases hz : w.pairs.length % 2 = 0
        · have hs : s.val < 33 := by have hb := s.isLt; omega
          simp [stateResidue33, foldedResidue33, hc, hz, hs, hr]
        · have hs : ¬ s.val < 33 := by have hb := s.isLt; omega
          simp [stateResidue33, foldedResidue33, hc, hz, hs, hr]
  change decide (stateResidue33 s w.center = 11 ∨ stateResidue33 s w.center = 22) = true ↔ _
  rw [decide_eq_true_eq, he]

def exceptionStep (s : Fin 4) (q : Nat) : Fin 4 :=
  if s.val = 0 then if q = 7 then 1 else if q = 15 then 2 else 3 else 3

def exceptionDFA : DFA 4 where
  positive := by decide
  step := exceptionStep
  final s c := decide ((s.val = 1 ∧ c = some 18) ∨ (s.val = 2 ∧ c = some 16))

def ExceptionWords (w : Word) : Prop :=
  (w.pairs = [7] ∧ w.center = some 18) ∨ (w.pairs = [15] ∧ w.center = some 16)

private theorem exception_dead_state_val : (3 : Fin 4).val = 3 := rfl
attribute [local simp] exception_dead_state_val

theorem exceptionStep_nonzero (s : Fin 4) (q : Nat) :
    (exceptionStep s q).val ≠ 0 := by
  by_cases hs : s.val = 0
  · by_cases h7 : q = 7
    · simp [exceptionStep, hs, h7]
    · by_cases h15 : q = 15
      · simp [exceptionStep, hs, h7, h15]
      · simp [exceptionStep, hs, h7, h15]
  · simp [exceptionStep, hs]

theorem exceptionStep_dead (s : Fin 4) (q : Nat) (hs : s.val ≠ 0) :
    exceptionStep s q = 3 := by
  simp [exceptionStep, hs]

theorem exception_run_dead (xs : List Nat) :
    exceptionDFA.run (3 : Fin 4) xs = 3 := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
      simpa [DFA.run_cons, exceptionDFA, exceptionStep] using ih

theorem exception_accepts (w : Word) :
    exceptionDFA.accepts w ↔ ExceptionWords w := by
  rcases w with ⟨ps, c⟩
  cases ps with
  | nil => simp [DFA.accepts, DFA.run, DFA.start, exceptionDFA, ExceptionWords]
  | cons q qs =>
      cases qs with
      | nil =>
          by_cases h7 : q = 7
          · subst q
            simp [DFA.accepts, DFA.run, DFA.start, exceptionDFA, exceptionStep, ExceptionWords]
          · by_cases h15 : q = 15
            · subst q
              simp [DFA.accepts, DFA.run, DFA.start, exceptionDFA, exceptionStep, ExceptionWords]
            · simp [DFA.accepts, DFA.run, DFA.start, exceptionDFA, exceptionStep, ExceptionWords, h7, h15]
      | cons r rs =>
          change exceptionDFA.final
            (exceptionDFA.run (exceptionStep (exceptionStep (0 : Fin 4) q) r) rs) c = true ↔ _
          rw [exceptionStep_dead _ _ (exceptionStep_nonzero _ _), exception_run_dead]
          simp [exceptionDFA, ExceptionWords]

theorem exceptionWords_iff (w : Word) :
    ExceptionWords w ↔ w = ⟨[7], some 18⟩ ∨ w = ⟨[15], some 16⟩ := by
  rcases w with ⟨ps, c⟩
  constructor
  · rintro (⟨hp, hc⟩ | ⟨hp, hc⟩)
    · exact Or.inl (by cases hp; cases hc; rfl)
    · exact Or.inr (by cases hp; cases hc; rfl)
  · rintro (h | h)
    · cases h
      exact Or.inl ⟨rfl, rfl⟩
    · cases h
      exact Or.inr ⟨rfl, rfl⟩

def guardRecognizer : DFA 264 := union arithmeticDFA exceptionDFA

theorem guardRecognizer_accepts (w : Word) :
    guardRecognizer.accepts w ↔
      (foldedResidue33 w = 11 ∨ foldedResidue33 w = 22) ∨
      (w = ⟨[7], some 18⟩ ∨ w = ⟨[15], some 16⟩) := by
  change (union arithmeticDFA exceptionDFA).accepts w ↔ _
  rw [union_accepts, arithmetic_accepts, exception_accepts, exceptionWords_iff]

#print axioms arithmeticStep_remainder
#print axioms arithmeticStep_parity
#print axioms arithmetic_run_remainder
#print axioms arithmetic_run_parity
#print axioms arithmetic_accepts
#print axioms exceptionStep_nonzero
#print axioms exceptionStep_dead
#print axioms exception_run_dead
#print axioms exception_accepts
#print axioms exceptionWords_iff
#print axioms guardRecognizer_accepts
end P196.OriginalArithmeticGuard
