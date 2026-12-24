import P196.K1WindowRetention.Step

/-!
SOURCE-ONLY DRAFT. Original initial-prefix masks and finite-H iteration.
Program supplies lattice functions at the original signed coordinates.
Instantiation by the concrete periodic tables, the constructor-length formula,
and ordinary-word carry extraction remain separate proof obligations.
No periodicity, truth about orbit196, or lattice certificate is inferred merely
from loading a table. ConcreteStep and PrefixFits retain the continuation
requirements explicitly.
-/
namespace P196.K1WindowRetention
set_option autoImplicit false
set_option Elab.async false

structure Program where
  base : Nat
  freeWidth : Nat
  initialLength : Nat
  growth : Nat → Nat
  cell : Nat → Int → Nat
  carry : Nat → Int → Nat

def window (E : Program) : Nat := E.freeWidth + 10

def lengthAt (E : Program) : Nat → Nat
  | 0 => E.initialLength
  | t + 1 => lengthAt E t + E.growth t

def anchor (E : Program) (t : Nat) : Int :=
  (halfLength (lengthAt E t) : Int) - (window E : Int)

def currentCell (E : Program) (t j : Nat) : Nat :=
  E.cell t (anchor E t + (j : Int))

def frame (E : Program) (t : Nat) : Frame where
  base := E.base
  width := window E
  length := lengthAt E t
  growth := E.growth t
  incoming := E.carry t (anchor E t)
  required := currentCell E (t + 1)

def run (E : Program) (t : Nat) : Nat → Row → Option Row
  | 0, S => some S
  | H + 1, S =>
      match oneStep (frame E t) S with
      | none => none
      | some Q => run E (t + 1) H Q

/-- Iteration uses the complete oneStep theorem, not a presumed inclusion
relation. Each hypothesis describes the SAME successive scalar windows. -/
theorem run_retains {E : Program} {H t : Nat} {S : Row} {X : Nat → Row}
    (hlegal : ∀ k, k < H → FrameLegal (frame E (t + k)))
    (hstep : ∀ k, k < H →
      ConcreteStep (frame E (t + k)) (X (t + k)) (X (t + k + 1)))
    (hS : Represents (window E) S (X t)) :
    ∃ Q, run E t H S = some Q ∧ Represents (window E) Q (X (t + H)) := by
  induction H generalizing t S with
  | zero =>
      exact ⟨S, rfl, by simpa using hS⟩
  | succ H ih =>
      have hf : FrameLegal (frame E t) := by
        simpa using hlegal 0 (by omega)
      have hx : ConcreteStep (frame E t) (X t) (X (t + 1)) := by
        simpa using hstep 0 (by omega)
      obtain ⟨hone, hrep⟩ := oneStep_retains hf hx hS
      have hlegal' : ∀ k, k < H → FrameLegal (frame E ((t + 1) + k)) := by
        intro k hk
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hlegal (k + 1) (by omega)
      have hstep' : ∀ k, k < H →
          ConcreteStep (frame E ((t + 1) + k))
            (X ((t + 1) + k)) (X ((t + 1) + k + 1)) := by
        intro k hk
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using hstep (k + 1) (by omega)
      obtain ⟨Q, hrun, hQ⟩ := ih hlegal' hstep' hrep
      refine ⟨Q, ?_, ?_⟩
      · simpa only [run, hone] using hrun
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hQ

def fullMask (b : Nat) : Nat := (1 <<< (2 * b - 1)) - 1

theorem fullMask_retains {b x : Nat}
    (hb : 2 ≤ b) (hx : x ≤ 2 * b - 2) : Has (fullMask b) x := by
  have hlt : x < 2 * b - 1 := by omega
  simp [Has, fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hlt]

def initialRaw (E : Program) (assigned : Nat) (digits : Row) (j : Nat) : Nat :=
  if j < 10 then singleton (currentCell E 0 j)
  else if j - 10 < assigned then singleton (digits (j - 10))
  else fullMask E.base

def initialMask (E : Program) (assigned : Nat) (digits : Row) (j : Nat) : Nat :=
  if isOdd E.initialLength = true ∧ j = window E - 1 then
    initialRaw E assigned digits j &&& evenMask E.base
  else initialRaw E assigned digits j

structure PrefixFits (E : Program) (assigned : Nat) (digits X : Row) : Prop where
  assignedBound : assigned ≤ E.freeWidth
  values : LegalRow E.base (window E) X
  frozen : ∀ j, j < 10 → X j = currentCell E 0 j
  fixed : ∀ i, i < assigned → X (10 + i) = digits i
  centreEven : isOdd E.initialLength = true → X (window E - 1) % 2 = 0

theorem initialRaw_retains {E : Program} {assigned : Nat} {digits X : Row}
    (hb : 2 ≤ E.base) (hfit : PrefixFits E assigned digits X) :
    Represents (window E) (initialRaw E assigned digits) X := by
  intro j hj
  by_cases hlow : j < 10
  · rw [initialRaw, if_pos hlow, hfit.frozen j hlow]
    exact singleton_has _
  · by_cases hfixed : j - 10 < assigned
    · have heq : 10 + (j - 10) = j := by omega
      have hx : X j = digits (j - 10) := by
        simpa only [heq] using hfit.fixed (j - 10) hfixed
      rw [initialRaw, if_neg hlow, if_pos hfixed, hx]
      exact singleton_has _
    · rw [initialRaw, if_neg hlow, if_neg hfixed]
      exact fullMask_retains hb (hfit.values j hj)

theorem initialMask_retains {E : Program} {assigned : Nat} {digits X : Row}
    (hb : 2 ≤ E.base) (hfit : PrefixFits E assigned digits X) :
    Represents (window E) (initialMask E assigned digits) X := by
  intro j hj
  have hraw := initialRaw_retains hb hfit j hj
  by_cases hc : isOdd E.initialLength = true ∧ j = window E - 1
  · rw [initialMask, if_pos hc]
    apply has_and hraw
    apply evenMask_retains hb (hfit.values j hj)
    rw [hc.2]
    exact hfit.centreEven hc.1
  · simpa only [initialMask, if_neg hc] using hraw

/-- Initial parity rejection, followed by the original H complete updates. -/
def feasible (E : Program) (assigned H : Nat) (digits : Row) : Bool :=
  let S := initialMask E assigned digits
  if isOdd E.initialLength = true ∧ S (window E - 1) = 0 then false
  else (run E 0 H S).isSome

/-- Every original scalar H-step continuation satisfying its specified lattice,
actual boundary carry, growth schedule, prefix and centre guards survives the
complete mask feasibility test. This says nothing about unsearched widths,
the existence of a continuation, or membership in the orbit of 196. -/
theorem feasible_of_concrete_continuation
    {E : Program} {assigned H : Nat} {digits : Row} {X : Nat → Row}
    (_hH : 1 ≤ H)
    (hfirst : FrameLegal (frame E 0))
    (hfit : PrefixFits E assigned digits (X 0))
    (hlegal : ∀ k, k < H → FrameLegal (frame E k))
    (hstep : ∀ k, k < H → ConcreteStep (frame E k) (X k) (X (k + 1))) :
    feasible E assigned H digits = true ∧
      ∃ Q, run E 0 H (initialMask E assigned digits) = some Q ∧
        Represents (window E) Q (X H) := by
  have hinit := initialMask_retains hfirst.baseLower hfit
  have hlast : window E - 1 < window E := by
    have hk := hfirst.widthLower
    change 11 ≤ window E at hk
    omega
  have hnon := nonzero_of_has (hinit (window E - 1) hlast)
  have hlegal' : ∀ k, k < H → FrameLegal (frame E (0 + k)) := by
    simpa only [Nat.zero_add] using hlegal
  have hstep' : ∀ k, k < H →
      ConcreteStep (frame E (0 + k)) (X (0 + k)) (X (0 + k + 1)) := by
    simpa only [Nat.zero_add] using hstep
  obtain ⟨Q, hrun, hQ⟩ := run_retains hlegal' hstep' hinit
  constructor
  · simp [feasible, hnon, hrun]
  · exact ⟨Q, hrun, by simpa only [Nat.zero_add] using hQ⟩

#print axioms run_retains
#print axioms initialMask_retains
#print axioms feasible_of_concrete_continuation
end P196.K1WindowRetention
