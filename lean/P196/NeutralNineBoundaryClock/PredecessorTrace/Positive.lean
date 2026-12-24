import P196.NeutralNineBoundaryClock.PredecessorTrace.Main

/-! Bind the already checked second-absorption port lemma to the SAME
optional predecessor state supplied by the actual trace. This adds no
new inverse language or finite census. All statements retain the
literal original228 closing edge and the source prefix inlet. -/
namespace NeutralNineBoundaryClock.PredecessorTrace

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the accepted GainTwo proof with its original actual ports. -/
private theorem second_absorbed_ports :
    ∀ (P P' D : List Nat) (w r t : Nat),
      P=(D++[w])++[4+10*leftCarry P t]++List.replicate r 9 →
      exitCarry (D++[w]) (tableFrame (t%76)).lowIn=leftCarry P t →
      t%2=1 →
      Accept (leftFrameAt t (leftCarry P t)) (P++[9,9]) (P'++[9,9]) →
      r+move t+2≤tailNines P' →
      w=4+10*leftCarry P t ∧
        exitCarry D (tableFrame (t%76)).lowIn=1-leftCarry P t := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.GainTwo
      `NeutralNineBoundaryClock.GainTwo.second_absorbed
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

def PositivePredecessorEdge (t : Nat) (s z : BoundaryState)
    (p : PredecessorState) : Prop :=
  t%2=1 → s.run+move t<z.run →
    p.previous=some (4+10*s.carry) ∧ p.inlet=1-s.carry

instance (t : Nat) (s z : BoundaryState) (p : PredecessorState) :
    Decidable (PositivePredecessorEdge t s z p) := by
  unfold PositivePredecessorEdge
  infer_instance

/-- Every supplied actual predecessor state obeys the positive-edge
ports. The no-unit premise is exactly the existing refined boundary
edge; it is never inferred from a projected witness. -/
theorem actual_positive_predecessor (P : Nat → List Nat)
    (hw : ∀ u, u<228 → (P u).length=20) (hL : LeftCaps228 P)
    (t : Nat) (ht : t<228) (s z : BoundaryState)
    (p : PredecessorState)
    (hRs : RealizesBoundary P t s)
    (hRz : RealizesBoundary P ((t+1)%228) z)
    (hBase : RefinedBoundaryEdge t s z)
    (hGood : GoodPredecessor t s p)
    (hP : RealizesPredecessor (P t) t s p) :
    PositivePredecessorEdge t s z p := by
  intro ho hg
  let j := (t+1)%228
  have hj : j<228 := Nat.mod_lt _ (by decide)
  have hsRun : s.run=tailNines (P t) := hRs.1
  have hzRun : z.run=tailNines (P j) := hRz.1
  have hsCarry : s.carry=leftCarry (P t) t := hRs.2.1
  have htwo : s.run+move t+2≤z.run := by
    have hn := hBase.2 ho
    omega
  have hzBound : z.run≤20 := by
    simpa only [hzRun,hw j hj] using tailNines_bound (P j)
  cases hp : p.previous with
  | none =>
      have hnone : s.run=19 ∧
          p.inlet=(tableFrame (t%76)).lowIn := by
        simpa only [hp] using hGood.2.1
      omega
  | some w =>
      have hA : Accept (leftFrameAt t (leftCarry (P t) t))
          (P t++[9,9]) (P j++[9,9]) := hL t ht
      have hgActual : tailNines (P t)+move t<tailNines (P j) := by
        simpa only [hsRun,hzRun] using hg
      obtain ⟨A,hPA,hLength,hCarry⟩ :=
        NeutralNineOddAbsorption.odd_positive_gain (P t) (P j) t
          (hw t ht) (hw j hj) ho hA hgActual
      obtain ⟨E,hE,hIn⟩ := realizes_pair (P t) t s p w hP hp
      have hPA' : P t=A++[4+10*leftCarry (P t) t]++
          List.replicate s.run 9 := by
        simpa only [hsRun] using hPA
      have hprefix := (List.append_left_inj (List.replicate s.run 9)).mp
        (hE.symm.trans hPA')
      have hx : s.defect=4+10*leftCarry (P t) t := by
        simpa using congrArg List.getLast? hprefix
      have hE' : P t=(E++[w])++[4+10*leftCarry (P t) t]++
          List.replicate s.run 9 := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append,hx] using hE
      have heA : E++[w]=A := by
        have hh := (List.append_left_inj (List.replicate s.run 9)).mp
          (hE'.symm.trans hPA')
        exact (List.append_left_inj [4+10*leftCarry (P t) t]).mp hh
      have hpre : exitCarry (E++[w]) (tableFrame (t%76)).lowIn=
          leftCarry (P t) t := by
        rw [heA]
        exact hCarry
      have hpins := second_absorbed_ports (P t) (P j) E w s.run t
        hE' hpre ho hA (by simpa only [hzRun] using htwo)
      refine ⟨?_,?_⟩
      · apply congrArg some
        simpa only [hsCarry] using hpins.1
      · rw [hIn,hsCarry]
        exact hpins.2

/-- Add the positive-edge conclusion to any already supplied coherent
trace. Neither S nor N is replaced or selected anew. -/
theorem positive_edges_of_trace (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (S : Fin 228 → BoundaryState) (N : Fin 228 → PredecessorState)
    (hS : ∀ t : Fin 228,
      RefinedGoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
      RefinedBoundaryEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩))
    (hN : ∀ t : Fin 228,
      GoodPredecessor t.val (S t) (N t) ∧
      RealizesPredecessor (P t.val) t.val (S t) (N t)) :
    ∀ t : Fin 228,
      PositivePredecessorEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) (N t) := by
  intro t
  let j : Fin 228 := ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩
  exact actual_positive_predecessor P hw hL t.val t.isLt (S t) (S j)
    (N t) (hS t).2.1 (hS j).2.1 (hS t).2.2 (hN t).1 (hN t).2

#print axioms actual_positive_predecessor
#print axioms positive_edges_of_trace
end NeutralNineBoundaryClock.PredecessorTrace
