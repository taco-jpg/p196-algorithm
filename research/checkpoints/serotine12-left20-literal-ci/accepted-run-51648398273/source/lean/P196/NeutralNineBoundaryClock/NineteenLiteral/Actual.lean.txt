import P196.NeutralNineBoundaryClock.NineteenLiteral.Domain
import P196.NeutralNineBoundaryClock.PredecessorTrace.Data

/-!
Physical consumer of an exact original-trajectory rejection certificate.
The finite emptiness premise is explicit here. No numerical rejection is
asserted by this module: it is supplied only by a separately checked
certificate. Every physical row remains indexed modulo 228, while only
its exterior frame phase is reduced modulo 76.
-/
namespace NeutralNineBoundaryClock.NineteenLiteral

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget
open NeutralNineBoundaryClock.PredecessorTrace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Exact reuse of the accepted original physical trace theorem. -/
private theorem physical_follows :
    ∀ (P : Nat → List Nat)
      (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
      (n t : Nat), originalFollows n (t % 76) (P (t % 228)) = true := by
  unfold originalFollows
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.actual_follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- Empty exact survivor domain excludes every literal nineteen-nine row
in an actual complete LEFT20 cap, with no extra carry-clock hypothesis. -/
theorem no_literal_row_of_empty (hempty : survivors = [])
    (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) (x : Nat) :
    P t ≠ x :: List.replicate 19 9 := by
  intro hrow
  have hxb : x ≤ 18 := (hL t ht).1 x (by rw [hrow]; simp)
  have hx : x < 19 := by omega
  have hactual := physical_follows P hw hL 228 t
  rw [Nat.mod_eq_of_lt ht, hrow] at hactual
  have hreject := rejects_of_survivors_nil hempty x (t % 76) hx
    (Nat.mod_lt _ (by decide))
  rw [hactual] at hreject
  cases hreject

/-- The certificate removes the only remaining maximal tail length. -/
theorem tail_at_most_eighteen_of_empty (hempty : survivors = [])
    (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) : tailNines (P t) ≤ 18 := by
  have hb := NonSaturation.tail_at_most_nineteen P hw hL t ht
  by_cases he : tailNines (P t) = 19
  · rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hrow⟩
    · have hl := congrArg List.length hall
      simp only [hw t ht, he, List.length_replicate] at hl
      omega
    · have hl := congrArg List.length hrow
      simp only [hw t ht, he, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate] at hl
      have hlen : A.length = 0 := by omega
      have hA : A = [] := List.length_eq_zero_iff.mp hlen
      have hword : P t = x :: List.replicate 19 9 := by
        simpa only [hA, he, List.nil_append, List.cons_append] using hrow
      exact False.elim (no_literal_row_of_empty hempty P hw hL t ht x hword)
  · omega

/-- Every supplied actual predecessor state has a coefficient. This
uses the SAME boundary realization and does not choose a replacement. -/
theorem predecessor_ne_none_of_empty (hempty : survivors = [])
    (P : Nat → List Nat)
    (hw : ∀ t, t < 228 → (P t).length = 20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t < 228) (s : BoundaryState) (p : PredecessorState)
    (hgood : GoodPredecessor t s p) (hreal : RealizesBoundary P t s) :
    p.previous ≠ none := by
  intro hp
  have hnone : s.run = 19 ∧ p.inlet = (tableFrame (t % 76)).lowIn := by
    simpa only [hp] using hgood.2.1
  have hr := hnone.1
  have hb := tail_at_most_eighteen_of_empty hempty P hw hL t ht
  have he := hreal.1
  omega

#print axioms no_literal_row_of_empty
#print axioms tail_at_most_eighteen_of_empty
#print axioms predecessor_ne_none_of_empty

end NeutralNineBoundaryClock.NineteenLiteral
