import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_480 : localLineCheck 480=true := by
  decide +kernel

private theorem local_row_481 : localLineCheck 481=true := by
  decide +kernel

private theorem local_row_482 : localLineCheck 482=true := by
  decide +kernel

private theorem local_row_483 : localLineCheck 483=true := by
  decide +kernel

private theorem local_row_484 : localLineCheck 484=true := by
  decide +kernel

private theorem local_row_485 : localLineCheck 485=true := by
  decide +kernel

private theorem local_row_486 : localLineCheck 486=true := by
  decide +kernel

private theorem local_row_487 : localLineCheck 487=true := by
  decide +kernel

private theorem local_row_488 : localLineCheck 488=true := by
  decide +kernel

private theorem local_row_489 : localLineCheck 489=true := by
  decide +kernel

private theorem local_row_490 : localLineCheck 490=true := by
  decide +kernel

private theorem local_row_491 : localLineCheck 491=true := by
  decide +kernel

private theorem local_row_492 : localLineCheck 492=true := by
  decide +kernel

private theorem local_row_493 : localLineCheck 493=true := by
  decide +kernel

private theorem local_row_494 : localLineCheck 494=true := by
  decide +kernel

private theorem local_row_495 : localLineCheck 495=true := by
  decide +kernel

private theorem local_row_496 : localLineCheck 496=true := by
  decide +kernel

private theorem local_row_497 : localLineCheck 497=true := by
  decide +kernel

private theorem local_row_498 : localLineCheck 498=true := by
  decide +kernel

private theorem local_row_499 : localLineCheck 499=true := by
  decide +kernel

private theorem local_row_500 : localLineCheck 500=true := by
  decide +kernel

private theorem local_row_501 : localLineCheck 501=true := by
  decide +kernel

private theorem local_row_502 : localLineCheck 502=true := by
  decide +kernel

private theorem local_row_503 : localLineCheck 503=true := by
  decide +kernel

private theorem local_row_504 : localLineCheck 504=true := by
  decide +kernel

private theorem local_row_505 : localLineCheck 505=true := by
  decide +kernel

private theorem local_row_506 : localLineCheck 506=true := by
  decide +kernel

private theorem local_row_507 : localLineCheck 507=true := by
  decide +kernel

private theorem local_row_508 : localLineCheck 508=true := by
  decide +kernel

private theorem local_row_509 : localLineCheck 509=true := by
  decide +kernel

private theorem local_row_510 : localLineCheck 510=true := by
  decide +kernel

private theorem local_row_511 : localLineCheck 511=true := by
  decide +kernel

private theorem local_row_512 : localLineCheck 512=true := by
  decide +kernel

private theorem local_row_513 : localLineCheck 513=true := by
  decide +kernel

private theorem local_row_514 : localLineCheck 514=true := by
  decide +kernel

private theorem local_row_515 : localLineCheck 515=true := by
  decide +kernel

private theorem local_row_516 : localLineCheck 516=true := by
  decide +kernel

private theorem local_row_517 : localLineCheck 517=true := by
  decide +kernel

private theorem local_row_518 : localLineCheck 518=true := by
  decide +kernel

private theorem local_row_519 : localLineCheck 519=true := by
  decide +kernel

private theorem local_row_520 : localLineCheck 520=true := by
  decide +kernel

private theorem local_row_521 : localLineCheck 521=true := by
  decide +kernel

private theorem local_row_522 : localLineCheck 522=true := by
  decide +kernel

private theorem local_row_523 : localLineCheck 523=true := by
  decide +kernel

private theorem local_row_524 : localLineCheck 524=true := by
  decide +kernel

private theorem local_row_525 : localLineCheck 525=true := by
  decide +kernel

private theorem local_row_526 : localLineCheck 526=true := by
  decide +kernel

private theorem local_row_527 : localLineCheck 527=true := by
  decide +kernel

theorem local_slice_10 : ∀ i : Nat, 480≤i → i<528 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (480+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_480
    · exact local_row_481
    · exact local_row_482
    · exact local_row_483
    · exact local_row_484
    · exact local_row_485
    · exact local_row_486
    · exact local_row_487
    · exact local_row_488
    · exact local_row_489
    · exact local_row_490
    · exact local_row_491
    · exact local_row_492
    · exact local_row_493
    · exact local_row_494
    · exact local_row_495
    · exact local_row_496
    · exact local_row_497
    · exact local_row_498
    · exact local_row_499
    · exact local_row_500
    · exact local_row_501
    · exact local_row_502
    · exact local_row_503
    · exact local_row_504
    · exact local_row_505
    · exact local_row_506
    · exact local_row_507
    · exact local_row_508
    · exact local_row_509
    · exact local_row_510
    · exact local_row_511
    · exact local_row_512
    · exact local_row_513
    · exact local_row_514
    · exact local_row_515
    · exact local_row_516
    · exact local_row_517
    · exact local_row_518
    · exact local_row_519
    · exact local_row_520
    · exact local_row_521
    · exact local_row_522
    · exact local_row_523
    · exact local_row_524
    · exact local_row_525
    · exact local_row_526
    · exact local_row_527
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    480 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (480+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_10
end X07AdaptiveZeros.CoupledRank
