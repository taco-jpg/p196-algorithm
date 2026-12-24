import Lean
import P196.NeutralNineBoundaryClock.NonSaturation

/-!
Exact nineteen-tail literal domain: every word `x :: replicate 19 9`,
with `x < 19`, at each of the 76 literal phases. The predicate below
uses the original accepted `NonSaturation.follows` definition directly.
Consequently each surviving edge retains its original `Accept` guards,
carry calculation, frame window, and crop. No transition arithmetic is
reimplemented here.
-/
namespace NeutralNineBoundaryClock.NineteenLiteral

set_option Elab.async false

/-- Transparent reference to the original accepted transition predicate.
The generated identifier preserves its numeric private-name component. -/
abbrev originalFollows : Nat → Nat → List Nat → Bool := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- All 19 × 76 literal starting pairs, ordered by digit and then phase. -/
def literalStarts : List (Nat × Nat) :=
  (List.range 19).flatMap fun x => (List.range 76).map fun t => (x, t)

/-- Starts retaining every original guard for 228 consecutive edges. -/
def survivors : List (Nat × Nat) :=
  literalStarts.filter fun xt =>
    originalFollows 228 xt.2 (xt.1 :: List.replicate 19 9)

/-- Symbolic extraction of any start from an empty survivor certificate. -/
theorem rejects_of_survivors_nil (hempty : survivors = [])
    (x t : Nat) (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false := by
  cases hf : originalFollows 228 t (x :: List.replicate 19 9) with
  | false => rfl
  | true =>
    have hstart : (x, t) ∈ literalStarts := by
      exact List.mem_flatMap.mpr
        ⟨x, List.mem_range.mpr hx,
          List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩
    have hsurvive : (x, t) ∈ survivors := by
      exact List.mem_filter.mpr ⟨hstart, hf⟩
    rw [hempty] at hsurvive
    exact False.elim (List.not_mem_nil hsurvive)

#print axioms rejects_of_survivors_nil

end NeutralNineBoundaryClock.NineteenLiteral
