import P196.FoldedCarryTransducer.Definitions

/-! Exact rank-two Pal5 inverse-language exclusion for the odd-Pal4
defect relay endpoint Q. Uses the original physical column predicates.
This does not assert an unbounded component or Lychrel existence. -/
namespace OddPal4RankTwoInverse
open Agent107.FoldedTransducer

structure Cut where
  a : Nat
  b : Nat
  f : State
  g : State
  deriving DecidableEq, Repr

def init : Cut := ⟨0, 0, initial 0, initial 1⟩

/-- A legal ordinary source digit z, from the lag-two palindrome code
q=a+z, is passed through actual F and G carry transitions. At the final
ordinary column of an even source the central palindrome reflection
forces z=b. -/
def nexts (s : Cut) (out : Nat) (last : Bool := false) : List Cut :=
  (List.range 10).flatMap fun z =>
    (List.range 2).flatMap fun hf =>
      let q := s.a + z
      let fs := nextState s.f q hf
      let u := emit s.f q hf
      (List.range 2).filterMap fun hg =>
        let gs := nextState s.g u hg
        if (last = true → z = s.b) ∧
            Transition s.f q fs ∧ Transition s.g u gs ∧
            emit s.g u hg = out then
          some ⟨s.b,z,fs,gs⟩
        else none

def advance (ss : List Cut) (q : Nat) : List Cut :=
  ss.flatMap fun s => nexts s q false

def lastAdvance (ss : List Cut) (q : Nat) : List Cut :=
  ss.flatMap fun s => nexts s q true

def walk : List Cut → List Nat → List Cut
  | ss, [] => ss
  | ss, q::qs => walk (advance ss q) qs

/-- Even-width source; F has no center, G emits the new true center. -/
def acceptsOdd (ss : List Cut) (c : Nat) : Bool :=
  ss.any fun s => decide
    (Terminal s.f none ∧ Terminal s.g none ∧
      terminalCenter s.g none = some c)

/-- Odd-width source; its true doubled center for the lag-two
palindromic code is 2*a, not 2*b. The actual F terminal center is fed
into the actual G terminal-extra emission. -/
def acceptsEven (ss : List Cut) (q : Nat) : Bool :=
  ss.any fun s =>
    let c := some (2*s.a)
    let u := terminalCenter s.f c
    decide (Terminal s.f c ∧ Terminal s.g u ∧
      terminalExtra s.g u = some q)

def stock0 : List Cut := walk [init] [1,9,17]
def stock1 : List Cut := walk stock0 [18,18]

def phase : Nat → List Cut
  | 0 => stock0
  | k+1 => walk (phase k) [18,18]

theorem stock_cycle : walk stock1 [18,18] = stock0 := by decide

theorem phase_two (k : Nat) : phase k = stock0 ∨ phase k = stock1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    cases ih with
    | inl h => exact Or.inr (by simp only [phase, h, stock1])
    | inr h =>
      exact Or.inl (by simp only [phase, h, stock_cycle])

/-- These three terminal cases exhaust ell=5,6,7; every longer
central stock must consume ordinary 17 and already dies there. -/
def rejected (ss : List Cut) : Prop :=
  let pre := walk ss [15,8,6]
  let mid := advance pre 12
  acceptsOdd (lastAdvance pre 12) 16 = false ∧
  acceptsEven mid 17 = false ∧
  acceptsOdd (lastAdvance mid 17) 18 = false ∧
  advance mid 17 = []

instance (ss : List Cut) : Decidable (rejected ss) := by
  unfold rejected
  infer_instance

theorem stock0_rejected : rejected stock0 := by decide
theorem stock1_rejected : rejected stock1 := by decide

theorem every_outer_stock_rejected (k : Nat) : rejected (phase k) := by
  cases phase_two k with
  | inl h => rw [h]; exact stock0_rejected
  | inr h => rw [h]; exact stock1_rejected

theorem empty_walk (qs : List Nat) : walk [] qs = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simpa [walk, advance] using ih

theorem longer_central_stock_rejected (k : Nat) (tail : List Nat) :
    walk (advance (walk (phase k) [15,8,6,12]) 17) tail = [] := by
  have h := every_outer_stock_rejected k
  change acceptsOdd (lastAdvance (walk (phase k) [15,8,6]) 12) 16 = false ∧
    acceptsEven (advance (walk (phase k) [15,8,6]) 12) 17 = false ∧
    acceptsOdd (lastAdvance (advance (walk (phase k) [15,8,6]) 12) 17) 18 = false ∧
    advance (advance (walk (phase k) [15,8,6]) 12) 17 = [] at h
  have e : advance (walk (phase k) [15,8,6,12]) 17 = [] := by
    simpa only [walk, advance] using h.2.2.2
  rw [e, empty_walk]

#print axioms stock_cycle
#print axioms phase_two
#print axioms every_outer_stock_rejected
#print axioms longer_central_stock_rejected

end OddPal4RankTwoInverse
