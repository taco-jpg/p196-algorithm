import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal04

/-! Shared one-cell equations copied from the fixed saved DAGs.
No recursive inverse or terminal filter is evaluated by a local equation.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage ClosingSavedEndpointRestrictionShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionLocal05

theorem localEdges_0512 :
    prefixPortTransitions 7 [] 1 1 0 0 6=[] := by
  decide

theorem localEdges_0513 :
    prefixPortTransitions 7 [] 1 1 0 1 0=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0514 :
    prefixPortTransitions 7 [] 1 1 0 1 7=[(4,0,1),(9,0,1)] := by
  decide

theorem localEdges_0515 :
    prefixPortTransitions 7 [] 1 1 1 0 6=[(9,1,0),(9,1,1)] := by
  decide

theorem localEdges_0516 :
    prefixPortTransitions 7 [] 1 1 1 1 0=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0517 :
    prefixPortTransitions 7 [] 1 1 1 1 7=[(14,0,1)] := by
  decide

theorem localEdges_0518 :
    prefixPortTransitions 8 [] 0 0 0 0 8=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0519 :
    prefixPortTransitions 8 [] 0 0 0 0 9=[] := by
  decide

theorem localEdges_0520 :
    prefixPortTransitions 8 [] 0 0 0 1 0=[(9,0,0),(9,0,1)] := by
  decide

theorem localEdges_0521 :
    prefixPortTransitions 8 [] 0 0 0 1 9=[] := by
  decide

theorem localEdges_0522 :
    prefixPortTransitions 8 [] 0 0 1 0 9=[] := by
  decide

theorem localEdges_0523 :
    prefixPortTransitions 8 [] 0 0 1 1 0=[] := by
  decide

theorem localEdges_0524 :
    prefixPortTransitions 8 [] 0 1 0 0 8=[(4,1,0)] := by
  decide

theorem localEdges_0525 :
    prefixPortTransitions 8 [] 0 1 0 1 9=[] := by
  decide

theorem localEdges_0526 :
    prefixPortTransitions 8 [] 0 1 1 0 7=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0527 :
    prefixPortTransitions 8 [] 0 1 1 0 8=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0528 :
    prefixPortTransitions 8 [] 0 1 1 1 8=[(9,1,1),(14,1,1)] := by
  decide

theorem localEdges_0529 :
    prefixPortTransitions 8 [] 0 1 1 1 9=[] := by
  decide

theorem localEdges_0530 :
    prefixPortTransitions 8 [] 1 0 0 0 8=[] := by
  decide

theorem localEdges_0531 :
    prefixPortTransitions 8 [] 1 0 0 0 9=[] := by
  decide

theorem localEdges_0532 :
    prefixPortTransitions 8 [] 1 0 0 1 0=[(8,1,0),(8,1,1)] := by
  decide

theorem localEdges_0533 :
    prefixPortTransitions 8 [] 1 0 0 1 9=[] := by
  decide

theorem localEdges_0534 :
    prefixPortTransitions 8 [] 1 0 1 0 9=[] := by
  decide

theorem localEdges_0535 :
    prefixPortTransitions 8 [] 1 0 1 1 0=[(18,1,0),(18,1,1)] := by
  decide

theorem localEdges_0536 :
    prefixPortTransitions 8 [] 1 1 1 0 7=[(9,1,0),(9,1,1)] := by
  decide

theorem localEdges_0537 :
    prefixPortTransitions 8 [] 1 1 1 0 8=[(14,0,0)] := by
  decide

theorem localEdges_0538 :
    prefixPortTransitions 8 [] 1 1 1 1 8=[(14,0,1)] := by
  decide

theorem localEdges_0539 :
    prefixPortTransitions 8 [] 1 1 1 1 9=[] := by
  decide

theorem localEdges_0540 :
    prefixPortTransitions 9 [] 0 0 0 0 3=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0541 :
    prefixPortTransitions 9 [] 0 0 0 1 0=[(4,1,1)] := by
  decide

theorem localEdges_0542 :
    prefixPortTransitions 9 [] 0 0 0 1 4=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0543 :
    prefixPortTransitions 9 [] 0 0 1 0 3=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0544 :
    prefixPortTransitions 9 [] 0 0 1 1 0=[(9,1,1),(14,1,1)] := by
  decide

theorem localEdges_0545 :
    prefixPortTransitions 9 [] 0 0 1 1 4=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0546 :
    prefixPortTransitions 9 [] 0 1 0 0 2=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0547 :
    prefixPortTransitions 9 [] 0 1 0 0 9=[(4,1,0)] := by
  decide

theorem localEdges_0548 :
    prefixPortTransitions 9 [] 0 1 0 1 3=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0549 :
    prefixPortTransitions 9 [] 0 1 1 0 2=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0550 :
    prefixPortTransitions 9 [] 0 1 1 0 9=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0551 :
    prefixPortTransitions 9 [] 0 1 1 1 3=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0552 :
    prefixPortTransitions 9 [] 1 0 0 0 3=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0553 :
    prefixPortTransitions 9 [] 1 0 0 1 0=[(4,0,1),(9,0,1)] := by
  decide

theorem localEdges_0554 :
    prefixPortTransitions 9 [] 1 0 0 1 4=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0555 :
    prefixPortTransitions 9 [] 1 0 1 0 3=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0556 :
    prefixPortTransitions 9 [] 1 0 1 1 0=[(14,0,1)] := by
  decide

theorem localEdges_0557 :
    prefixPortTransitions 9 [] 1 0 1 1 4=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0558 :
    prefixPortTransitions 9 [] 1 1 0 0 2=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0559 :
    prefixPortTransitions 9 [] 1 1 0 0 9=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0560 :
    prefixPortTransitions 9 [] 1 1 0 1 3=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0561 :
    prefixPortTransitions 9 [] 1 1 1 0 2=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0562 :
    prefixPortTransitions 9 [] 1 1 1 0 9=[(14,0,0)] := by
  decide

theorem localEdges_0563 :
    prefixPortTransitions 9 [] 1 1 1 1 3=[(17,0,0),(17,0,1)] := by
  decide

end ClosingSavedEndpointRestrictionLocal05
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0512
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0513
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0514
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0515
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0516
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0517
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0518
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0519
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0520
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0521
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0522
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0523
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0524
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0525
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0526
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0527
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0528
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0529
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0530
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0531
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0532
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0533
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0534
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0535
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0536
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0537
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0538
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0539
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0540
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0541
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0542
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0543
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0544
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0545
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0546
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0547
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0548
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0549
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0550
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0551
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0552
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0553
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0554
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0555
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0556
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0557
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0558
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0559
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0560
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0561
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0562
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0563
