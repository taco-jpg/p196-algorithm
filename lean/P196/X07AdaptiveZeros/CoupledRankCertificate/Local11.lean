import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_528 : localLineCheck 528=true := by
  decide +kernel

private theorem local_row_529 : localLineCheck 529=true := by
  decide +kernel

private theorem local_row_530 : localLineCheck 530=true := by
  decide +kernel

private theorem local_row_531 : localLineCheck 531=true := by
  decide +kernel

private theorem local_row_532 : localLineCheck 532=true := by
  decide +kernel

private theorem local_row_533 : localLineCheck 533=true := by
  decide +kernel

private theorem local_row_534 : localLineCheck 534=true := by
  decide +kernel

private theorem local_row_535 : localLineCheck 535=true := by
  decide +kernel

private theorem local_row_536 : localLineCheck 536=true := by
  decide +kernel

private theorem local_row_537 : localLineCheck 537=true := by
  decide +kernel

private theorem local_row_538 : localLineCheck 538=true := by
  decide +kernel

private theorem local_row_539 : localLineCheck 539=true := by
  decide +kernel

private theorem local_row_540 : localLineCheck 540=true := by
  decide +kernel

private theorem local_row_541 : localLineCheck 541=true := by
  decide +kernel

private theorem local_row_542 : localLineCheck 542=true := by
  decide +kernel

private theorem local_row_543 : localLineCheck 543=true := by
  decide +kernel

private theorem local_row_544 : localLineCheck 544=true := by
  decide +kernel

private theorem local_row_545 : localLineCheck 545=true := by
  decide +kernel

private theorem local_row_546 : localLineCheck 546=true := by
  decide +kernel

private theorem local_row_547 : localLineCheck 547=true := by
  decide +kernel

private theorem local_row_548 : localLineCheck 548=true := by
  decide +kernel

private theorem local_row_549 : localLineCheck 549=true := by
  decide +kernel

private theorem local_row_550 : localLineCheck 550=true := by
  decide +kernel

private theorem local_row_551 : localLineCheck 551=true := by
  decide +kernel

private theorem local_row_552 : localLineCheck 552=true := by
  decide +kernel

private theorem local_row_553 : localLineCheck 553=true := by
  decide +kernel

private theorem local_row_554 : localLineCheck 554=true := by
  decide +kernel

private theorem local_row_555 : localLineCheck 555=true := by
  decide +kernel

private theorem local_row_556 : localLineCheck 556=true := by
  decide +kernel

private theorem local_row_557 : localLineCheck 557=true := by
  decide +kernel

private theorem local_row_558 : localLineCheck 558=true := by
  decide +kernel

private theorem local_row_559 : localLineCheck 559=true := by
  decide +kernel

private theorem local_row_560 : localLineCheck 560=true := by
  decide +kernel

private theorem local_row_561 : localLineCheck 561=true := by
  decide +kernel

private theorem local_row_562 : localLineCheck 562=true := by
  decide +kernel

private theorem local_row_563 : localLineCheck 563=true := by
  decide +kernel

private theorem local_row_564 : localLineCheck 564=true := by
  decide +kernel

private theorem local_row_565 : localLineCheck 565=true := by
  decide +kernel

private theorem local_row_566 : localLineCheck 566=true := by
  decide +kernel

private theorem local_row_567 : localLineCheck 567=true := by
  decide +kernel

private theorem local_row_568 : localLineCheck 568=true := by
  decide +kernel

private theorem local_row_569 : localLineCheck 569=true := by
  decide +kernel

private theorem local_row_570 : localLineCheck 570=true := by
  decide +kernel

private theorem local_row_571 : localLineCheck 571=true := by
  decide +kernel

private theorem local_row_572 : localLineCheck 572=true := by
  decide +kernel

private theorem local_row_573 : localLineCheck 573=true := by
  decide +kernel

private theorem local_row_574 : localLineCheck 574=true := by
  decide +kernel

private theorem local_row_575 : localLineCheck 575=true := by
  decide +kernel

theorem local_slice_11 : ∀ i : Nat, 528≤i → i<576 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (528+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_528
    · exact local_row_529
    · exact local_row_530
    · exact local_row_531
    · exact local_row_532
    · exact local_row_533
    · exact local_row_534
    · exact local_row_535
    · exact local_row_536
    · exact local_row_537
    · exact local_row_538
    · exact local_row_539
    · exact local_row_540
    · exact local_row_541
    · exact local_row_542
    · exact local_row_543
    · exact local_row_544
    · exact local_row_545
    · exact local_row_546
    · exact local_row_547
    · exact local_row_548
    · exact local_row_549
    · exact local_row_550
    · exact local_row_551
    · exact local_row_552
    · exact local_row_553
    · exact local_row_554
    · exact local_row_555
    · exact local_row_556
    · exact local_row_557
    · exact local_row_558
    · exact local_row_559
    · exact local_row_560
    · exact local_row_561
    · exact local_row_562
    · exact local_row_563
    · exact local_row_564
    · exact local_row_565
    · exact local_row_566
    · exact local_row_567
    · exact local_row_568
    · exact local_row_569
    · exact local_row_570
    · exact local_row_571
    · exact local_row_572
    · exact local_row_573
    · exact local_row_574
    · exact local_row_575
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    528 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (528+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_11
end X07AdaptiveZeros.CoupledRank
