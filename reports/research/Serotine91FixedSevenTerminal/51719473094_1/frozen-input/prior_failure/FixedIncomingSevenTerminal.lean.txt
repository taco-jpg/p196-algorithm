import Lean
import P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts

/-! Public term aliases for the already accepted private walk proof and its
initial-extension fact. The local syntax macros only construct exact identifier
syntax with Lean4.19's official private-name function. They do not inspect or
modify the environment and contain no proof computation. -/
namespace P196.Direct196Nongrowth.FixedIncomingSevenTerminal
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false

local macro "r91AcceptedSevenWalk" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.walk_contains_numeric)).raw⟩

local macro "r91AcceptedSevenInitial" : term =>
  pure ⟨(Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts
    `P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts.prefix_in_extensions)).raw⟩

/-- The exact accepted private theorem, exported at its complete original type. -/
theorem walk_contains_numeric
    (ps : List Word) (states : List Word) (n t : Nat)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i ≤ ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i ≤ ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d (i+1)) (W (i+1))) 6 = ps[i]!)
    (hs : wordPrefix (columnSum (d 0) (W 0)) 7 ∈ states) :
    wordPrefix (columnSum (d ps.length) (W ps.length)) 7 ∈ walk states ps :=
  r91AcceptedSevenWalk ps states n t d W hc hw hp hs

private theorem initial_membership
    (q : Nat → Nat) (h : q 6 < 19) :
    wordPrefix q 7 ∈ extensions (wordPrefix q 6) :=
  r91AcceptedSevenInitial q h

/-- The same canonical row functions yield membership in the existing full
seven-coordinate dynamic program at the last index of any nonempty history. -/
theorem numeric_terminal_membership
    (n t : Nat) (ps : List Word) (hne : ps ≠ [])
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!) :
    wordPrefix (columnSum (d (ps.length-1)) (W (ps.length-1))) 7 ∈ lifted ps := by
  cases ps with
  | nil => exact False.elim (hne rfl)
  | cons p ps =>
      have hc0 := hc 0 (by simp)
      have hw0 := hw 0 (by simp)
      have ha := NormalizationBridge.canonical_admissible
        (orbit n (t+0)) (d 0) (W 0) hc0
      have hbound := ha.2.2.1 6 (by omega)
      have hfirst : wordPrefix (columnSum (d 0) (W 0)) 6 = p := by
        simpa using hp 0 (by simp)
      have hs := initial_membership (columnSum (d 0) (W 0)) (by omega)
      rw [hfirst] at hs
      have hcs : ∀ i : Nat, i ≤ ps.length →
          Canonical (orbit n (t+i)) (d i) (W i) := by
        intro i hi
        exact hc i (by simp only [List.length_cons]; omega)
      have hws : ∀ i : Nat, i ≤ ps.length → 7 ≤ W i := by
        intro i hi
        exact hw i (by simp only [List.length_cons]; omega)
      have hps : ∀ i : Nat, i < ps.length →
          wordPrefix (columnSum (d (i+1)) (W (i+1))) 6 = ps[i]! := by
        intro i hi
        simpa using hp (i+1) (by simp only [List.length_cons]; omega)
      change wordPrefix (columnSum (d ps.length) (W ps.length)) 7 ∈
        walk (extensions p) ps
      exact walk_contains_numeric ps (extensions p) n t d W hcs hws hps hs

#print axioms walk_contains_numeric
#print axioms numeric_terminal_membership
end P196.Direct196Nongrowth.FixedIncomingSevenTerminal
