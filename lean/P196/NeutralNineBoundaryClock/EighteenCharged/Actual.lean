import P196.NeutralNineBoundaryClock.EighteenCharged.Certificate
import P196.NeutralNineBoundaryClock.NineteenLiteral.Exclusion

/-! The physical hypotheses are exactly the original LEFT20 width and
closed228-edge acceptance. The charge is DERIVED from those hypotheses.
No odd carry-clock premise or projected-cycle converse is inserted.
Source-only until strict compile, official replay and imported audit. -/
namespace NeutralNineBoundaryClock.EighteenCharged
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem physical_follows :
    ∀ (P : Nat → List Nat)
      (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
      (n t : Nat),
      NineteenLiteral.originalFollows n (t%76) (P (t%228))=true := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NineteenLiteral.Actual
      `NeutralNineBoundaryClock.NineteenLiteral.physical_follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem no_literal_row (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (a b : Nat) :
    P t≠[a,b]++List.replicate 18 9 := by
  intro hrow
  have ha : a≤18 := (hL t ht).1 a (by rw [hrow]; simp)
  have hb : b≤18 := (hL t ht).1 b (by rw [hrow]; simp)
  have hc := left20_charge_rows P hw hL t ht
  rw [hrow,literal_charge] at hc
  have hc' : ((a : Int)-(b : Int))%11=rho (t%76) := by
    simpa only [rho,Nat.mod_mod] using hc
  have hactual := physical_follows P hw hL 228 t
  rw [Nat.mod_eq_of_lt ht,hrow] at hactual
  have hreject := charged_follows_eq_false a b (t%76)
    (by omega) (by omega) (Nat.mod_lt _ (by decide)) hc'
  rw [hactual] at hreject
  cases hreject

theorem tail_at_most_seventeen (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) : tailNines (P t)≤17 := by
  have hb := NineteenLiteral.tail_at_most_eighteen P hw hL t ht
  by_cases he : tailNines (P t)=18
  · rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hrow⟩
    · have hl := congrArg List.length hall
      simp only [hw t ht,he,List.length_replicate] at hl
      omega
    · have hl := congrArg List.length hrow
      simp only [hw t ht,he,List.length_append,List.length_cons,
        List.length_nil,List.length_replicate] at hl
      have hlen : A.length=1 := by omega
      obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp hlen
      have hword : P t=[a,x]++List.replicate 18 9 := by
        simpa only [ha,he,List.append_assoc,List.cons_append,
          List.nil_append] using hrow
      exact False.elim (no_literal_row P hw hL t ht a x hword)
  · omega

#print axioms no_literal_row
#print axioms tail_at_most_seventeen
end NeutralNineBoundaryClock.EighteenCharged
