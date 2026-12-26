import P196.Boundaries.V3Junctions.SourceConnection.WeakRefill

/-! A concrete control for the second actual outer port in the complete
producer/refill block. Matching the initial band head alone is insufficient.
No statement about a broader correlated prefix domain is made. -/
namespace V3ReturnContract.OuterControl
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem initial_head_does_not_force_second_port :
    (U 4).headD 0=2 ∧
    leftPort 5
      (norm 10 (secondPrefix 4 [2,7,12]).reverse
        (1-exitLow 5 [2,5,4,6,5,2])).2=U 6 ∧
    leftPort 7
      (norm 10 (weakMiddle 6 (balancedPrefix 4 [2,7,12])++buffer 7).reverse
        (1-exitLow 7 [15,6,9,11,4,5])).2≠U 8 := by decide +kernel

#print axioms initial_head_does_not_force_second_port
end V3ReturnContract.OuterControl
