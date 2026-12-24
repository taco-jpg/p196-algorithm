import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_432 : localLineCheck 432=true := by
  decide +kernel

private theorem local_row_433 : localLineCheck 433=true := by
  decide +kernel

private theorem local_row_434 : localLineCheck 434=true := by
  decide +kernel

private theorem local_row_435 : localLineCheck 435=true := by
  decide +kernel

private theorem local_row_436 : localLineCheck 436=true := by
  decide +kernel

private theorem local_row_437 : localLineCheck 437=true := by
  decide +kernel

private theorem local_row_438 : localLineCheck 438=true := by
  decide +kernel

private theorem local_row_439 : localLineCheck 439=true := by
  decide +kernel

private theorem local_row_440 : localLineCheck 440=true := by
  decide +kernel

private theorem local_row_441 : localLineCheck 441=true := by
  decide +kernel

private theorem local_row_442 : localLineCheck 442=true := by
  decide +kernel

private theorem local_row_443 : localLineCheck 443=true := by
  decide +kernel

private theorem local_row_444 : localLineCheck 444=true := by
  decide +kernel

private theorem local_row_445 : localLineCheck 445=true := by
  decide +kernel

private theorem local_row_446 : localLineCheck 446=true := by
  decide +kernel

private theorem local_row_447 : localLineCheck 447=true := by
  decide +kernel

private theorem local_row_448 : localLineCheck 448=true := by
  decide +kernel

private theorem local_row_449 : localLineCheck 449=true := by
  decide +kernel

private theorem local_row_450 : localLineCheck 450=true := by
  decide +kernel

private theorem local_row_451 : localLineCheck 451=true := by
  decide +kernel

private theorem local_row_452 : localLineCheck 452=true := by
  decide +kernel

private theorem local_row_453 : localLineCheck 453=true := by
  decide +kernel

private theorem local_row_454 : localLineCheck 454=true := by
  decide +kernel

private theorem local_row_455 : localLineCheck 455=true := by
  decide +kernel

private theorem local_row_456 : localLineCheck 456=true := by
  decide +kernel

private theorem local_row_457 : localLineCheck 457=true := by
  decide +kernel

private theorem local_row_458 : localLineCheck 458=true := by
  decide +kernel

private theorem local_row_459 : localLineCheck 459=true := by
  decide +kernel

private theorem local_row_460 : localLineCheck 460=true := by
  decide +kernel

private theorem local_row_461 : localLineCheck 461=true := by
  decide +kernel

private theorem local_row_462 : localLineCheck 462=true := by
  decide +kernel

private theorem local_row_463 : localLineCheck 463=true := by
  decide +kernel

private theorem local_row_464 : localLineCheck 464=true := by
  decide +kernel

private theorem local_row_465 : localLineCheck 465=true := by
  decide +kernel

private theorem local_row_466 : localLineCheck 466=true := by
  decide +kernel

private theorem local_row_467 : localLineCheck 467=true := by
  decide +kernel

private theorem local_row_468 : localLineCheck 468=true := by
  decide +kernel

private theorem local_row_469 : localLineCheck 469=true := by
  decide +kernel

private theorem local_row_470 : localLineCheck 470=true := by
  decide +kernel

private theorem local_row_471 : localLineCheck 471=true := by
  decide +kernel

private theorem local_row_472 : localLineCheck 472=true := by
  decide +kernel

private theorem local_row_473 : localLineCheck 473=true := by
  decide +kernel

private theorem local_row_474 : localLineCheck 474=true := by
  decide +kernel

private theorem local_row_475 : localLineCheck 475=true := by
  decide +kernel

private theorem local_row_476 : localLineCheck 476=true := by
  decide +kernel

private theorem local_row_477 : localLineCheck 477=true := by
  decide +kernel

private theorem local_row_478 : localLineCheck 478=true := by
  decide +kernel

private theorem local_row_479 : localLineCheck 479=true := by
  decide +kernel

theorem local_slice_9 : ∀ i : Nat, 432≤i → i<480 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (432+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_432
    · exact local_row_433
    · exact local_row_434
    · exact local_row_435
    · exact local_row_436
    · exact local_row_437
    · exact local_row_438
    · exact local_row_439
    · exact local_row_440
    · exact local_row_441
    · exact local_row_442
    · exact local_row_443
    · exact local_row_444
    · exact local_row_445
    · exact local_row_446
    · exact local_row_447
    · exact local_row_448
    · exact local_row_449
    · exact local_row_450
    · exact local_row_451
    · exact local_row_452
    · exact local_row_453
    · exact local_row_454
    · exact local_row_455
    · exact local_row_456
    · exact local_row_457
    · exact local_row_458
    · exact local_row_459
    · exact local_row_460
    · exact local_row_461
    · exact local_row_462
    · exact local_row_463
    · exact local_row_464
    · exact local_row_465
    · exact local_row_466
    · exact local_row_467
    · exact local_row_468
    · exact local_row_469
    · exact local_row_470
    · exact local_row_471
    · exact local_row_472
    · exact local_row_473
    · exact local_row_474
    · exact local_row_475
    · exact local_row_476
    · exact local_row_477
    · exact local_row_478
    · exact local_row_479
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    432 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (432+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_9
end X07AdaptiveZeros.CoupledRank
