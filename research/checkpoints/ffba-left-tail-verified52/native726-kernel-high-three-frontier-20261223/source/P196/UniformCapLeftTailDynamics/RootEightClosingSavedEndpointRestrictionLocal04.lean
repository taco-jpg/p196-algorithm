import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03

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
namespace ClosingSavedEndpointRestrictionLocal04

theorem localEdges_0384 :
    prefixPortTransitions 3 [] 1 1 0 1 4=[] := by
  decide

theorem localEdges_0385 :
    prefixPortTransitions 3 [] 1 1 1 0 0=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0386 :
    prefixPortTransitions 3 [] 1 1 1 0 3=[(14,0,0)] := by
  decide

theorem localEdges_0387 :
    prefixPortTransitions 3 [] 1 1 1 1 0=[(15,1,0),(15,1,1)] := by
  decide

theorem localEdges_0388 :
    prefixPortTransitions 3 [] 1 1 1 1 1=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0389 :
    prefixPortTransitions 3 [] 1 1 1 1 4=[] := by
  decide

theorem localEdges_0390 :
    prefixPortTransitions 4 [] 0 0 0 0 3=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0391 :
    prefixPortTransitions 4 [] 0 0 0 0 5=[] := by
  decide

theorem localEdges_0392 :
    prefixPortTransitions 4 [] 0 0 0 1 4=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0393 :
    prefixPortTransitions 4 [] 0 0 0 1 6=[] := by
  decide

theorem localEdges_0394 :
    prefixPortTransitions 4 [] 0 0 1 0 3=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0395 :
    prefixPortTransitions 4 [] 0 0 1 0 5=[] := by
  decide

theorem localEdges_0396 :
    prefixPortTransitions 4 [] 0 0 1 1 4=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0397 :
    prefixPortTransitions 4 [] 0 0 1 1 6=[] := by
  decide

theorem localEdges_0398 :
    prefixPortTransitions 4 [] 0 1 0 0 2=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0399 :
    prefixPortTransitions 4 [] 0 1 0 0 4=[(4,1,0)] := by
  decide

theorem localEdges_0400 :
    prefixPortTransitions 4 [] 0 1 0 1 3=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0401 :
    prefixPortTransitions 4 [] 0 1 0 1 5=[] := by
  decide

theorem localEdges_0402 :
    prefixPortTransitions 4 [] 0 1 1 0 4=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0403 :
    prefixPortTransitions 4 [] 0 1 1 1 5=[] := by
  decide

theorem localEdges_0404 :
    prefixPortTransitions 4 [] 1 0 0 0 3=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0405 :
    prefixPortTransitions 4 [] 1 0 0 0 5=[] := by
  decide

theorem localEdges_0406 :
    prefixPortTransitions 4 [] 1 0 0 1 4=[(4,1,0),(4,1,1)] := by
  decide

theorem localEdges_0407 :
    prefixPortTransitions 4 [] 1 0 0 1 6=[] := by
  decide

theorem localEdges_0408 :
    prefixPortTransitions 4 [] 1 0 1 0 3=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0409 :
    prefixPortTransitions 4 [] 1 0 1 0 5=[] := by
  decide

theorem localEdges_0410 :
    prefixPortTransitions 4 [] 1 0 1 1 4=[(14,1,0),(14,1,1)] := by
  decide

theorem localEdges_0411 :
    prefixPortTransitions 4 [] 1 0 1 1 6=[] := by
  decide

theorem localEdges_0412 :
    prefixPortTransitions 4 [] 1 1 0 0 2=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0413 :
    prefixPortTransitions 4 [] 1 1 0 0 4=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0414 :
    prefixPortTransitions 4 [] 1 1 0 1 3=[(4,1,0),(4,1,1)] := by
  decide

theorem localEdges_0415 :
    prefixPortTransitions 4 [] 1 1 0 1 5=[] := by
  decide

theorem localEdges_0416 :
    prefixPortTransitions 4 [] 1 1 1 0 2=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0417 :
    prefixPortTransitions 4 [] 1 1 1 0 4=[(14,0,0)] := by
  decide

theorem localEdges_0418 :
    prefixPortTransitions 4 [] 1 1 1 1 3=[(14,1,0),(14,1,1)] := by
  decide

theorem localEdges_0419 :
    prefixPortTransitions 4 [] 1 1 1 1 5=[] := by
  decide

theorem localEdges_0420 :
    prefixPortTransitions 5 [] 0 0 0 0 6=[] := by
  decide

theorem localEdges_0421 :
    prefixPortTransitions 5 [] 0 0 0 1 7=[] := by
  decide

theorem localEdges_0422 :
    prefixPortTransitions 5 [] 0 0 1 0 6=[] := by
  decide

theorem localEdges_0423 :
    prefixPortTransitions 5 [] 0 0 1 1 7=[] := by
  decide

theorem localEdges_0424 :
    prefixPortTransitions 5 [] 0 1 0 0 5=[(4,1,0)] := by
  decide

theorem localEdges_0425 :
    prefixPortTransitions 5 [] 0 1 0 1 6=[] := by
  decide

theorem localEdges_0426 :
    prefixPortTransitions 5 [] 0 1 1 0 5=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0427 :
    prefixPortTransitions 5 [] 0 1 1 1 6=[] := by
  decide

theorem localEdges_0428 :
    prefixPortTransitions 5 [] 1 0 0 0 6=[] := by
  decide

theorem localEdges_0429 :
    prefixPortTransitions 5 [] 1 0 0 1 7=[] := by
  decide

theorem localEdges_0430 :
    prefixPortTransitions 5 [] 1 0 1 0 6=[] := by
  decide

theorem localEdges_0431 :
    prefixPortTransitions 5 [] 1 0 1 1 7=[] := by
  decide

theorem localEdges_0432 :
    prefixPortTransitions 5 [] 1 1 0 0 5=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0433 :
    prefixPortTransitions 5 [] 1 1 0 1 6=[] := by
  decide

theorem localEdges_0434 :
    prefixPortTransitions 5 [] 1 1 1 0 5=[(14,0,0)] := by
  decide

theorem localEdges_0435 :
    prefixPortTransitions 5 [] 1 1 1 1 6=[] := by
  decide

theorem localEdges_0436 :
    prefixPortTransitions 6 [] 0 0 0 0 0=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0437 :
    prefixPortTransitions 6 [] 0 0 0 0 3=[(1,1,0),(1,1,1)] := by
  decide

theorem localEdges_0438 :
    prefixPortTransitions 6 [] 0 0 0 0 5=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0439 :
    prefixPortTransitions 6 [] 0 0 0 0 7=[] := by
  decide

theorem localEdges_0440 :
    prefixPortTransitions 6 [] 0 0 0 1 1=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0441 :
    prefixPortTransitions 6 [] 0 0 0 1 4=[(6,0,0),(6,0,1)] := by
  decide

theorem localEdges_0442 :
    prefixPortTransitions 6 [] 0 0 0 1 6=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0443 :
    prefixPortTransitions 6 [] 0 0 0 1 8=[] := by
  decide

theorem localEdges_0444 :
    prefixPortTransitions 6 [] 0 0 1 0 3=[(11,1,0),(11,1,1)] := by
  decide

theorem localEdges_0445 :
    prefixPortTransitions 6 [] 0 0 1 0 5=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0446 :
    prefixPortTransitions 6 [] 0 0 1 0 7=[] := by
  decide

theorem localEdges_0447 :
    prefixPortTransitions 6 [] 0 0 1 1 4=[(16,0,0),(16,0,1)] := by
  decide

theorem localEdges_0448 :
    prefixPortTransitions 6 [] 0 0 1 1 6=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0449 :
    prefixPortTransitions 6 [] 0 0 1 1 8=[] := by
  decide

theorem localEdges_0450 :
    prefixPortTransitions 6 [] 0 1 0 0 2=[(1,1,0),(1,1,1)] := by
  decide

theorem localEdges_0451 :
    prefixPortTransitions 6 [] 0 1 0 0 4=[(0,1,0),(0,1,1)] := by
  decide

theorem localEdges_0452 :
    prefixPortTransitions 6 [] 0 1 0 0 6=[(4,1,0)] := by
  decide

theorem localEdges_0453 :
    prefixPortTransitions 6 [] 0 1 0 1 3=[(6,0,0),(6,0,1)] := by
  decide

theorem localEdges_0454 :
    prefixPortTransitions 6 [] 0 1 0 1 5=[(5,0,0),(5,0,1)] := by
  decide

theorem localEdges_0455 :
    prefixPortTransitions 6 [] 0 1 0 1 7=[] := by
  decide

theorem localEdges_0456 :
    prefixPortTransitions 6 [] 0 1 1 0 2=[(11,1,0),(11,1,1)] := by
  decide

theorem localEdges_0457 :
    prefixPortTransitions 6 [] 0 1 1 0 4=[(10,1,0),(10,1,1)] := by
  decide

theorem localEdges_0458 :
    prefixPortTransitions 6 [] 0 1 1 0 6=[(9,1,0),(14,1,0)] := by
  decide

theorem localEdges_0459 :
    prefixPortTransitions 6 [] 0 1 1 1 0=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0460 :
    prefixPortTransitions 6 [] 0 1 1 1 3=[(16,0,0),(16,0,1)] := by
  decide

theorem localEdges_0461 :
    prefixPortTransitions 6 [] 0 1 1 1 5=[(15,0,0),(15,0,1)] := by
  decide

theorem localEdges_0462 :
    prefixPortTransitions 6 [] 0 1 1 1 7=[] := by
  decide

theorem localEdges_0463 :
    prefixPortTransitions 6 [] 1 0 0 0 0=[(2,1,0),(2,1,1)] := by
  decide

theorem localEdges_0464 :
    prefixPortTransitions 6 [] 1 0 0 0 3=[(1,0,0),(1,0,1)] := by
  decide

theorem localEdges_0465 :
    prefixPortTransitions 6 [] 1 0 0 0 5=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0466 :
    prefixPortTransitions 6 [] 1 0 0 0 7=[] := by
  decide

theorem localEdges_0467 :
    prefixPortTransitions 6 [] 1 0 0 1 1=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0468 :
    prefixPortTransitions 6 [] 1 0 0 1 4=[(5,1,0),(5,1,1)] := by
  decide

theorem localEdges_0469 :
    prefixPortTransitions 6 [] 1 0 0 1 6=[(4,1,0),(4,1,1)] := by
  decide

theorem localEdges_0470 :
    prefixPortTransitions 6 [] 1 0 0 1 8=[] := by
  decide

theorem localEdges_0471 :
    prefixPortTransitions 6 [] 1 0 1 0 0=[(12,1,0),(12,1,1)] := by
  decide

theorem localEdges_0472 :
    prefixPortTransitions 6 [] 1 0 1 0 3=[(11,0,0),(11,0,1)] := by
  decide

theorem localEdges_0473 :
    prefixPortTransitions 6 [] 1 0 1 0 5=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0474 :
    prefixPortTransitions 6 [] 1 0 1 0 7=[] := by
  decide

theorem localEdges_0475 :
    prefixPortTransitions 6 [] 1 0 1 1 1=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0476 :
    prefixPortTransitions 6 [] 1 0 1 1 4=[(15,1,0),(15,1,1)] := by
  decide

theorem localEdges_0477 :
    prefixPortTransitions 6 [] 1 0 1 1 6=[(14,1,0),(14,1,1)] := by
  decide

theorem localEdges_0478 :
    prefixPortTransitions 6 [] 1 0 1 1 8=[] := by
  decide

theorem localEdges_0479 :
    prefixPortTransitions 6 [] 1 1 0 0 2=[(1,0,0),(1,0,1)] := by
  decide

theorem localEdges_0480 :
    prefixPortTransitions 6 [] 1 1 0 0 4=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0481 :
    prefixPortTransitions 6 [] 1 1 0 0 6=[(4,0,0),(9,0,0)] := by
  decide

theorem localEdges_0482 :
    prefixPortTransitions 6 [] 1 1 0 1 0=[(7,0,0),(7,0,1)] := by
  decide

theorem localEdges_0483 :
    prefixPortTransitions 6 [] 1 1 0 1 3=[(5,1,0),(5,1,1)] := by
  decide

theorem localEdges_0484 :
    prefixPortTransitions 6 [] 1 1 0 1 5=[(4,1,0),(4,1,1)] := by
  decide

theorem localEdges_0485 :
    prefixPortTransitions 6 [] 1 1 0 1 7=[] := by
  decide

theorem localEdges_0486 :
    prefixPortTransitions 6 [] 1 1 1 0 2=[(11,0,0),(11,0,1)] := by
  decide

theorem localEdges_0487 :
    prefixPortTransitions 6 [] 1 1 1 0 4=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0488 :
    prefixPortTransitions 6 [] 1 1 1 0 6=[(14,0,0)] := by
  decide

theorem localEdges_0489 :
    prefixPortTransitions 6 [] 1 1 1 1 0=[(17,0,0),(17,0,1)] := by
  decide

theorem localEdges_0490 :
    prefixPortTransitions 6 [] 1 1 1 1 3=[(15,1,0),(15,1,1)] := by
  decide

theorem localEdges_0491 :
    prefixPortTransitions 6 [] 1 1 1 1 5=[(14,1,0),(14,1,1)] := by
  decide

theorem localEdges_0492 :
    prefixPortTransitions 6 [] 1 1 1 1 7=[] := by
  decide

theorem localEdges_0493 :
    prefixPortTransitions 7 [] 0 0 0 0 0=[(3,1,0),(3,1,1)] := by
  decide

theorem localEdges_0494 :
    prefixPortTransitions 7 [] 0 0 0 0 7=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0495 :
    prefixPortTransitions 7 [] 0 0 0 1 1=[(8,0,0),(8,0,1)] := by
  decide

theorem localEdges_0496 :
    prefixPortTransitions 7 [] 0 0 0 1 8=[] := by
  decide

theorem localEdges_0497 :
    prefixPortTransitions 7 [] 0 0 1 0 7=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0498 :
    prefixPortTransitions 7 [] 0 0 1 1 8=[] := by
  decide

theorem localEdges_0499 :
    prefixPortTransitions 7 [] 0 1 0 0 6=[(0,0,0),(0,0,1)] := by
  decide

theorem localEdges_0500 :
    prefixPortTransitions 7 [] 0 1 0 1 7=[(4,1,1)] := by
  decide

theorem localEdges_0501 :
    prefixPortTransitions 7 [] 0 1 1 0 6=[(10,0,0),(10,0,1)] := by
  decide

theorem localEdges_0502 :
    prefixPortTransitions 7 [] 0 1 1 1 0=[(18,0,0),(18,0,1)] := by
  decide

theorem localEdges_0503 :
    prefixPortTransitions 7 [] 0 1 1 1 7=[(9,1,1),(14,1,1)] := by
  decide

theorem localEdges_0504 :
    prefixPortTransitions 7 [] 1 0 0 0 0=[(3,0,0),(3,0,1)] := by
  decide

theorem localEdges_0505 :
    prefixPortTransitions 7 [] 1 0 0 0 7=[] := by
  decide

theorem localEdges_0506 :
    prefixPortTransitions 7 [] 1 0 0 1 1=[(7,1,0),(7,1,1)] := by
  decide

theorem localEdges_0507 :
    prefixPortTransitions 7 [] 1 0 0 1 8=[] := by
  decide

theorem localEdges_0508 :
    prefixPortTransitions 7 [] 1 0 1 0 0=[(13,0,0),(13,0,1)] := by
  decide

theorem localEdges_0509 :
    prefixPortTransitions 7 [] 1 0 1 0 7=[(9,1,0),(9,1,1)] := by
  decide

theorem localEdges_0510 :
    prefixPortTransitions 7 [] 1 0 1 1 1=[(17,1,0),(17,1,1)] := by
  decide

theorem localEdges_0511 :
    prefixPortTransitions 7 [] 1 0 1 1 8=[] := by
  decide

end ClosingSavedEndpointRestrictionLocal04
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0384
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0385
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0386
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0387
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0388
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0389
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0390
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0391
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0392
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0393
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0394
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0395
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0396
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0397
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0398
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0399
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0400
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0401
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0402
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0403
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0404
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0405
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0406
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0407
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0408
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0409
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0410
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0411
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0412
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0413
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0414
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0415
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0416
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0417
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0418
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0419
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0420
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0421
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0422
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0423
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0424
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0425
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0426
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0427
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0428
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0429
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0430
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0431
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0432
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0433
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0434
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0435
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0436
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0437
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0438
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0439
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0440
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0441
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0442
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0443
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0444
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0445
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0446
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0447
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0448
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0449
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0450
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0451
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0452
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0453
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0454
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0455
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0456
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0457
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0458
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0459
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0460
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0461
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0462
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0463
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0464
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0465
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0466
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0467
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0468
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0469
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0470
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0471
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0472
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0473
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0474
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0475
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0476
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0477
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0478
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0479
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0480
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0481
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0482
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0483
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0484
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0485
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0486
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0487
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0488
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0489
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0490
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0491
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0492
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0493
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0494
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0495
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0496
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0497
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0498
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0499
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0500
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0501
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0502
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0503
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0504
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0505
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0506
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0507
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0508
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0509
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0510
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal04.localEdges_0511
