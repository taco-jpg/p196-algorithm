import P196.NeutralNineBoundaryClock.PredecessorTrace.Positive
import P196.NeutralNineBoundaryClock.PredecessorTrace.Entering
import P196.NeutralNineBoundaryClock.PredecessorTrace.Leaving

/-!
A necessary closed walk on the SAME boundary/predecessor pairs.
This only assembles the accepted trace and its three accepted edge
refinements. It introduces no normalization, finite census, or converse
from a projected cycle to an actual cap.
-/
namespace NeutralNineBoundaryClock.PredecessorTrace.PairCycle

open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

abbrev State := BoundaryState × PredecessorState

def next (t : Fin 228) : Fin 228 :=
  ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩

def Good (t : Nat) (a : State) : Prop :=
  RefinedGoodBoundary t a.1 ∧
  GoodPredecessor t a.1 a.2 ∧
  PinnedPredecessor t a.1 a.2

def Edge (t : Nat) (a b : State) : Prop :=
  RefinedBoundaryEdge t a.1 b.1 ∧
  PredecessorEdge t a.1 b.1 a.2 b.2 ∧
  PositivePredecessorEdge t a.1 b.1 a.2 ∧
  EnteringPredecessorEdge t a.1 b.1 a.2 b.2 ∧
  LeavingPredecessorEdge t a.1 b.1 a.2 b.2

def Realizes (P : Nat → List Nat) (t : Nat) (a : State) : Prop :=
  RealizesBoundary P t a.1 ∧
  RealizesPredecessor (P t) t a.1 a.2

def Closed (Z : Fin 228 → State) : Prop :=
  ∀ t : Fin 228, Good t.val (Z t) ∧
    Edge t.val (Z t) (Z (next t))

/-- The final edge returns to the SAME pair at phase0, including its
optional predecessor and genuine prefix inlet. -/
theorem closing_edge (Z : Fin 228 → State) (h : Closed Z) :
    Edge 227 (Z ⟨227,by decide⟩) (Z ⟨0,by decide⟩) := by
  exact (h ⟨227,by decide⟩).2

/-- Preserve the supplied actual boundary function S. A single coherent
N supplies both ends of every edge; it is never chosen independently
for the entering and leaving edges of one phase. -/
theorem extend_actual_pair_cycle (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (S : Fin 228 → BoundaryState)
    (hS : ∀ t : Fin 228,
      RefinedGoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
      RefinedBoundaryEdge t.val (S t) (S (next t))) :
    ∃ N : Fin 228 → PredecessorState,
      Closed (fun t => (S t,N t)) ∧
      ∀ t : Fin 228, Realizes P t.val (S t,N t) := by
  obtain ⟨N,hN⟩ := extend_actual_trace P hw hL hC S hS
  refine ⟨N,?_,?_⟩
  · intro t
    let j : Fin 228 := next t
    refine ⟨?_,?_⟩
    · change RefinedGoodBoundary t.val (S t) ∧
        GoodPredecessor t.val (S t) (N t) ∧
        PinnedPredecessor t.val (S t) (N t)
      exact ⟨(hS t).1,(hN t).1,(hN t).2.1⟩
    · change RefinedBoundaryEdge t.val (S t) (S j) ∧
        PredecessorEdge t.val (S t) (S j) (N t) (N j) ∧
        PositivePredecessorEdge t.val (S t) (S j) (N t) ∧
        EnteringPredecessorEdge t.val (S t) (S j) (N t) (N j) ∧
        LeavingPredecessorEdge t.val (S t) (S j) (N t) (N j)
      refine ⟨(hS t).2.2,(hN t).2.2.2,?_,?_,?_⟩
      · exact actual_positive_predecessor P hw hL t.val t.isLt
          (S t) (S j) (N t)
          (hS t).2.1 (hS j).2.1 (hS t).2.2
          (hN t).1 (hN t).2.2.1
      · exact actual_entering_predecessor P hw hL t.val t.isLt
          (S t) (S j) (N t) (N j)
          (hS t).2.1 (hS t).2.2 (hN t).1 (hN j).1
          (hN t).2.2.1 (hN j).2.2.1
      · exact actual_leaving_predecessor P hw hL t.val t.isLt
          (S t) (S j) (N t) (N j)
          (hS t).2.1 (hN t).1 (hN j).1 (hN t).2.2.1
  · intro t
    exact ⟨(hS t).2.1,(hN t).2.2.1⟩

/-- Necessary paired-state closure for an actual228 LEFT20 return.
The odd carry-preservation premise is explicit; it is not asserted for
arbitrary physical caps or replaced by a universal fixed clock. -/
theorem left20_pair_cycle (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t) :
    ∃ Z : Fin 228 → State,
      Closed Z ∧ ∀ t : Fin 228, Realizes P t.val (Z t) := by
  obtain ⟨S,hS⟩ := left20_refined_boundary_trace P hw hL hC
  obtain ⟨N,hClosed,hReal⟩ := extend_actual_pair_cycle P hw hL hC S hS
  exact ⟨fun t => (S t,N t),hClosed,hReal⟩

#print axioms closing_edge
#print axioms extend_actual_pair_cycle
#print axioms left20_pair_cycle

end NeutralNineBoundaryClock.PredecessorTrace.PairCycle
