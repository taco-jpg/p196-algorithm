import P196.NeutralNineBoundaryClock.FourStepNeighbor
import P196.NeutralNineBoundaryClock.UnitGainState
import Lean

/-! A finite predecessor field attached to the SAME actual boundary state.
The optional coefficient is absent exactly when only the last defect
precedes the nineteen trailing nines. The inlet belongs to the actual
prefix before that coefficient; it is never an independently chosen
normalization input. No graph or state-space enumeration is used. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

structure PredecessorState where
  previous : Option Nat
  inlet : Nat
  deriving DecidableEq, Repr

def previousWord : Option Nat → List Nat
  | none => []
  | some w => [w]

def intoDefect (p : PredecessorState) : Nat :=
  match p.previous with
  | none => p.inlet
  | some w => (w+p.inlet)/10

def RealizesPredecessor (P : List Nat) (t : Nat)
    (s : BoundaryState) (p : PredecessorState) : Prop :=
  ∃ E : List Nat,
    P=E++previousWord p.previous++[s.defect]++List.replicate s.run 9 ∧
    (p.previous=none → E=[]) ∧
    p.inlet=exitCarry E (tableFrame (t%76)).lowIn

def GoodPredecessor (t : Nat) (s : BoundaryState)
    (p : PredecessorState) : Prop :=
  p.inlet≤1 ∧
    (match p.previous with
     | none => s.run=19 ∧ p.inlet=(tableFrame (t%76)).lowIn
     | some w => w≤18 ∧ s.run≤18) ∧
    s.carry=(s.defect+intoDefect p)/10

/-- This uses the already proved physical four-edge pin. Its source
hypotheses remain explicit in the actual-cap theorem in Main. -/
def PinnedPredecessor (t : Nat) (s : BoundaryState)
    (p : PredecessorState) : Prop :=
  match p.previous with
  | none => True
  | some w => t%2=0 → NonabsorbingNeighbor.Selected s.defect →
      FourStepNeighbor.PredecessorPin s.defect w

/-- Exact equations for a retained predecessor. If the moving crop
removes that coefficient, its target value is absent. If a predecessor
first enters from the exterior on an even edge, this projection adds no
new equation for that exterior value. The underlying original boundary
edge is retained separately. Positive gains keep the existing necessary
boundary relation and the independently available physical Route. -/
def PredecessorEdge (t : Nat) (s z : BoundaryState)
    (p q : PredecessorState) : Prop :=
  if t%2=0 then
    match p.previous, q.previous with
    | some w, some v =>
        v=(s.defect+(w+p.inlet)/10)%10+(w+s.carry)%10
    | _, _ => True
  else if z.run=s.run+move t then
    z.defect=(s.defect+intoDefect p)%10+
        (s.defect+(1-s.carry))%10 ∧
      (match p.previous, q.previous with
       | some w, some v =>
           v=(w+p.inlet)%10+(w+(s.defect+(1-s.carry))/10)%10
       | _, _ => True)
  else True

instance (t : Nat) (s : BoundaryState) (p : PredecessorState) :
    Decidable (GoodPredecessor t s p) := by
  unfold GoodPredecessor
  cases p.previous <;> infer_instance

instance (t : Nat) (s : BoundaryState) (p : PredecessorState) :
    Decidable (PinnedPredecessor t s p) := by
  unfold PinnedPredecessor
  cases p.previous with
  | none => infer_instance
  | some w =>
      unfold NonabsorbingNeighbor.Selected FourStepNeighbor.PredecessorPin
      infer_instance

instance (t : Nat) (s z : BoundaryState) (p q : PredecessorState) :
    Decidable (PredecessorEdge t s z p q) := by
  unfold PredecessorEdge
  cases p.previous <;> cases q.previous <;> infer_instance

/-- Reuse the accepted private source-carry lemma without changing or
reproving its normalization. The private-name mechanism is the same one
used by the accepted NeutralNineForwardSearch.Reuse module. -/
private theorem source_carry :
    ∀ (P A : List Nat) (x r t : Nat),
      P=A++[x]++List.replicate r 9 → bounded (P++[9,9]) →
      let a := exitCarry A (tableFrame (t%76)).lowIn
      x≤18 ∧ a≤1 ∧ leftCarry P t=(x+a)/10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.Even
      `NeutralNineBoundaryClock.carry_at_defect
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

theorem realizes_pair (P : List Nat) (t : Nat)
    (s : BoundaryState) (p : PredecessorState) (w : Nat)
    (h : RealizesPredecessor P t s p) (hp : p.previous=some w) :
    ∃ E, P=E++[w,s.defect]++List.replicate s.run 9 ∧
      p.inlet=exitCarry E (tableFrame (t%76)).lowIn := by
  rcases h with ⟨E,hE,hNone,hIn⟩
  refine ⟨E,?_,hIn⟩
  simpa only [hp,previousWord,List.append_assoc,List.cons_append,
    List.nil_append] using hE

theorem realizes_defect_prefix (P : List Nat) (t : Nat)
    (s : BoundaryState) (p : PredecessorState)
    (h : RealizesPredecessor P t s p) :
    ∃ A, P=A++[s.defect]++List.replicate s.run 9 ∧
      exitCarry A (tableFrame (t%76)).lowIn=intoDefect p := by
  rcases h with ⟨E,hE,hNone,hIn⟩
  refine ⟨E++previousWord p.previous,hE,?_⟩
  cases hp : p.previous with
  | none =>
      simpa only [hp,previousWord,List.append_nil,intoDefect] using hIn.symm
  | some w =>
      rw [hp,previousWord,exit_append]
      change (w+exitCarry E (tableFrame (t%76)).lowIn)/10=intoDefect p
      rw [intoDefect,hp,← hIn]

/-- Each existing actual boundary state has the displayed predecessor
and the genuine carry of its own source prefix. -/
theorem predecessor_exists (P : Nat → List Nat) (t : Nat)
    (s : BoundaryState) (hw : (P t).length=20)
    (hb : bounded (P t++[9,9])) (hR : RealizesBoundary P t s) :
    ∃ p : PredecessorState,
      GoodPredecessor t s p ∧ RealizesPredecessor (P t) t s p := by
  rcases hR with ⟨hr,hc,A,hA⟩
  have hcarry := source_carry (P t) A s.defect s.run t hA hb
  dsimp only at hcarry
  cases hrev : A.reverse with
  | nil =>
      have hnil : A=[] := by simpa using congrArg List.reverse hrev
      let p : PredecessorState := ⟨none,(tableFrame (t%76)).lowIn⟩
      have hlen := congrArg List.length hA
      simp only [hw,hnil,List.nil_append,List.length_append,
        List.length_cons,List.length_nil,List.length_replicate] at hlen
      have hrun : s.run=19 := by omega
      refine ⟨p,?_,?_⟩
      · change (tableFrame (t%76)).lowIn≤1 ∧
          (s.run=19 ∧ (tableFrame (t%76)).lowIn=(tableFrame (t%76)).lowIn) ∧
          s.carry=(s.defect+(tableFrame (t%76)).lowIn)/10
        refine ⟨low_in_bound t,⟨hrun,rfl⟩,?_⟩
        rw [hc]
        simpa only [hnil,exitCarry,digits] using hcarry.2.2
      · refine ⟨[],?_,fun _ => rfl,?_⟩
        · simpa only [p,previousWord,hnil,List.nil_append] using hA
        · rfl
  | cons w R =>
      let E := R.reverse
      have hsplit : A=E++[w] := by
        simpa only [E,List.reverse_reverse,List.reverse_cons] using
          congrArg List.reverse hrev
      let p : PredecessorState := ⟨some w,exitCarry E (tableFrame (t%76)).lowIn⟩
      have hE : bounded E := by
        intro u hu
        exact hb u (by rw [hA,hsplit]; simp [hu])
      have hwB : w≤18 := hb w (by rw [hA,hsplit]; simp)
      have hi : p.inlet≤1 := exit_bound E _ (low_in_bound t) hE
      have hlen := congrArg List.length hA
      simp only [hw,hsplit,List.length_append,List.length_cons,
        List.length_nil,List.length_replicate] at hlen
      have hrun : s.run≤18 := by omega
      have hexit : exitCarry A (tableFrame (t%76)).lowIn=(w+p.inlet)/10 := by
        rw [hsplit,exit_append]
        rfl
      refine ⟨p,?_,?_⟩
      · change p.inlet≤1 ∧ (w≤18 ∧ s.run≤18) ∧
          s.carry=(s.defect+(w+p.inlet)/10)/10
        refine ⟨hi,⟨hwB,hrun⟩,?_⟩
        rw [hc]
        simpa only [hexit] using hcarry.2.2
      · refine ⟨E,?_,?_,rfl⟩
        · simpa only [p,previousWord,hsplit,List.append_assoc] using hA
        · intro hn
          cases hn

#print axioms realizes_pair
#print axioms realizes_defect_prefix
#print axioms predecessor_exists
end NeutralNineBoundaryClock.PredecessorTrace
