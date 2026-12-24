import P196.NeutralNineBoundaryClock.GainOne

/-! Apply the accepted strict bands and unit-gain exclusion to the SAME
actual boundary trace. Original phase labels and the final227-to0 edge
are unchanged. This remains only a necessary cap projection. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def RefinedGoodBoundary (t : Nat) (s : BoundaryState) : Prop :=
  GoodBoundary t s ∧ (t%2=0 →
    (s.carry=0 ∧ 4≤s.defect ∧ s.defect≤7) ∨
    (s.carry=1 ∧ 11≤s.defect ∧ s.defect≤14))

def RefinedBoundaryEdge (t : Nat) (s z : BoundaryState) : Prop :=
  BoundaryEdge t s z ∧ (t%2=1 → z.run≠s.run+move t+1)

instance (t : Nat) (s : BoundaryState) : Decidable (RefinedGoodBoundary t s) := by
  unfold RefinedGoodBoundary
  infer_instance
instance (t : Nat) (s z : BoundaryState) : Decidable (RefinedBoundaryEdge t s z) := by
  unfold RefinedBoundaryEdge
  infer_instance

/-- Every actual neutral LEFT20 cap with same-carry odd edges has this
strengthened necessary trace on all independent228 rows. -/
theorem left20_refined_boundary_trace (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t) :
    ∃ S : Fin 228 → BoundaryState, ∀ t : Fin 228,
      RefinedGoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
      RefinedBoundaryEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) := by
  obtain ⟨S,hS⟩ := left20_boundary_trace P hw hL hC
  refine ⟨S,?_⟩
  intro t
  let j : Fin 228 := ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩
  have hs := hS t
  have ht := hS j
  rcases hs.2.1 with ⟨hr,hc,B,hpB⟩
  refine ⟨⟨hs.1,?_⟩,hs.2.1,hs.2.2,?_⟩
  · intro he
    obtain ⟨A,x,hxn,hp,hband⟩ :=
      StrictBands.left20_strict_bands P hw hL hC t.val t.isLt he
    have hpB' : P t.val=B++[(S t).defect]++List.replicate (tailNines (P t.val)) 9 := by
      simpa only [hr] using hpB
    have hprefix := (List.append_left_inj (List.replicate (tailNines (P t.val)) 9)).mp
      (hpB'.symm.trans hp)
    have hx : (S t).defect=x := by simpa using congrArg List.getLast? hprefix
    simpa only [hc,hx] using hband
  · intro ho
    have hu := GainOne.left20_no_unit_odd_gain P hw hL hC t.val t.isLt ho
    have hr' := ht.2.1.1
    change (S j).run≠(S t).run+move t.val+1
    rw [hr',hr]
    exact hu

#print axioms left20_refined_boundary_trace
end NeutralNineBoundaryClock
