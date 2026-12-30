import P196.Boundaries.V3Junctions.SourceConnection.WeakRefill
import P196.Boundaries.V3Junctions.SourceConnection.Integration

/-! A functional control for the proposed returned-head condition. Both
actual odd ports hold, but the minimal source head need not return as the
next literal U head. This does not exclude a broader correlated class. -/
namespace V3SourceConnection.OuterHeadControl
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem minimal_source_head_control :
    (U 4).headD 0=2 ∧
    leftPort 5
      (norm 10 (secondPrefix 4 [2]).reverse
        (1-exitLow 5 [2,5,4,6,5,2])).2=U 6 ∧
    leftPort 7
      (norm 10 (weakMiddle 6 (balancedPrefix 4 [2])++buffer 7).reverse
        (1-exitLow 7 [15,6,9,11,4,5])).2=U 8 ∧
    (repairedPrefix 6 (balancedPrefix 4 [2])).headD 0=18 ∧
    (U 8).headD 0=17 := by decide +kernel

/-- The same source prefix supplies all four complete original splices
for every symbolic producer and every neutral reserve q. No LEFT-port
premise remains; the literal returned-head failure is the control above. -/
theorem concrete_prefix_block (q : Nat) (m : V3RefillFibre.RefillGauge) :
    mwNextJ 10 (B 4) (U 4) (Integration.startState 4 q m [2]) (V 4) (C 4)=
      U 5 ++ (Integration.cutState 4 q [2] ++ rp (V 5) 2) ∧
    mwNextJ 10 (B 5) (U 5) (Integration.cutState 4 q [2]) (V 5) (C 5)=
      U 6 ++ Integration.attainedState 4 q [2] ∧
    mwNextJ 10 (B 6) (U 6) (Integration.attainedState 4 q [2]) (V 6) (C 6)=
      U 7 ++ (Integration.refillState 4 q [2] ++ rp (V 7) 2) ∧
    mwNextJ 10 (B 7) (U 7) (Integration.refillState 4 q [2]) (V 7) (C 7)=
      U 8 ++ (Integration.finishState 4 q [2] ++ V 8) := by
  have h := minimal_source_head_control
  apply Integration.producer_refill_block 4 q m [2] (by decide) (by simp)
  · simpa only [Cuts.shortMiddle] using h.2.1
  · simpa only [V3NineRefill.nineEntryTarget] using h.2.2.1

#print axioms minimal_source_head_control
#print axioms concrete_prefix_block
end V3SourceConnection.OuterHeadControl
