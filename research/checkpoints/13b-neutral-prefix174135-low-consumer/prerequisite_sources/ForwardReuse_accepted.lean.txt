import P196.NeutralNineBoundaryClock.NonSaturation
import Lean

/-! Exact public consumers of the existing private forward engine.
The accepted NonSaturation source and proof bodies remain unchanged. -/
namespace NeutralNineForwardSearch
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def nextFree : Nat → List Nat → List Nat := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.nextFree
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

def checkEdge : Nat → List Nat → Bool := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.checkEdge
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

def follows : Nat → Nat → List Nat → Bool := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem nextFree_of_accept :
    ∀ (t : Nat) (P P' : List Nat), P'.length=20 →
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      nextFree t P=P' := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.accepted_next
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem cap_edge_at :
    ∀ (P : Nat → List Nat), LeftCaps228 P → ∀ t : Nat,
      Accept (leftFrameAt (t%76) (leftCarry (P (t%228)) (t%76)))
        (P (t%228)++[9,9]) (P ((t+1)%228)++[9,9]) := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.caps_at
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem follows_of_cap :
    ∀ (P : Nat → List Nat), (∀ t, t<228 → (P t).length=20) →
      LeftCaps228 P → ∀ n t : Nat, follows n (t%76) (P (t%228))=true := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.NonSaturation
      `NeutralNineBoundaryClock.NonSaturation.actual_follows
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem follows_succ (n t : Nat) (P : List Nat) :
    follows (n+1) t P =
      (checkEdge t P && follows n ((t+1)%76) (nextFree t P)) := rfl

def advance : Nat → Nat → List Nat → List Nat
  | 0, _, P => P
  | n+1, t, P => advance n ((t+1)%76) (nextFree t P)

theorem advance_of_cap (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (n t : Nat) : advance n (t%76) (P (t%228))=P ((t+n)%228) := by
  induction n generalizing t with
  | zero => simp only [advance,Nat.add_zero]
  | succ n ih =>
    have hn := nextFree_of_accept (t%76) (P (t%228)) (P ((t+1)%228))
      (hw _ (Nat.mod_lt _ (by decide))) (cap_edge_at P hL t)
    rw [advance,hn]
    have he : t+1+n=t+(n+1) := by omega
    simpa only [Nat.mod_add_mod,he] using ih (t+1)

def returns228 (P : List Nat) : Bool :=
  follows 228 0 P && decide (advance 228 0 P=P)

/-- Every actual LEFT20 cap passes all228 physical edges and returns
to its actual starting free row. -/
theorem returns228_of_cap (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P) :
    returns228 (P 0)=true := by
  unfold returns228
  have hf : follows 228 0 (P 0)=true := by
    simpa only [Nat.zero_mod] using follows_of_cap P hw hL 228 0
  rw [hf,Bool.true_and]
  apply decide_eq_true
  simpa only [Nat.zero_mod,Nat.zero_add,Nat.mod_self] using
    advance_of_cap P hw hL 228 0

#print axioms nextFree_of_accept
#print axioms cap_edge_at
#print axioms follows_of_cap
#print axioms follows_succ
#print axioms advance_of_cap
#print axioms returns228_of_cap
end NeutralNineForwardSearch
