import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_576 : localLineCheck 576=true := by
  decide +kernel

private theorem local_row_577 : localLineCheck 577=true := by
  decide +kernel

private theorem local_row_578 : localLineCheck 578=true := by
  decide +kernel

private theorem local_row_579 : localLineCheck 579=true := by
  decide +kernel

private theorem local_row_580 : localLineCheck 580=true := by
  decide +kernel

private theorem local_row_581 : localLineCheck 581=true := by
  decide +kernel

private theorem local_row_582 : localLineCheck 582=true := by
  decide +kernel

private theorem local_row_583 : localLineCheck 583=true := by
  decide +kernel

private theorem local_row_584 : localLineCheck 584=true := by
  decide +kernel

private theorem local_row_585 : localLineCheck 585=true := by
  decide +kernel

private theorem local_row_586 : localLineCheck 586=true := by
  decide +kernel

private theorem local_row_587 : localLineCheck 587=true := by
  decide +kernel

private theorem local_row_588 : localLineCheck 588=true := by
  decide +kernel

private theorem local_row_589 : localLineCheck 589=true := by
  decide +kernel

private theorem local_row_590 : localLineCheck 590=true := by
  decide +kernel

private theorem local_row_591 : localLineCheck 591=true := by
  decide +kernel

private theorem local_row_592 : localLineCheck 592=true := by
  decide +kernel

private theorem local_row_593 : localLineCheck 593=true := by
  decide +kernel

private theorem local_row_594 : localLineCheck 594=true := by
  decide +kernel

private theorem local_row_595 : localLineCheck 595=true := by
  decide +kernel

private theorem local_row_596 : localLineCheck 596=true := by
  decide +kernel

private theorem local_row_597 : localLineCheck 597=true := by
  decide +kernel

private theorem local_row_598 : localLineCheck 598=true := by
  decide +kernel

private theorem local_row_599 : localLineCheck 599=true := by
  decide +kernel

private theorem local_row_600 : localLineCheck 600=true := by
  decide +kernel

private theorem local_row_601 : localLineCheck 601=true := by
  decide +kernel

private theorem local_row_602 : localLineCheck 602=true := by
  decide +kernel

private theorem local_row_603 : localLineCheck 603=true := by
  decide +kernel

private theorem local_row_604 : localLineCheck 604=true := by
  decide +kernel

private theorem local_row_605 : localLineCheck 605=true := by
  decide +kernel

private theorem local_row_606 : localLineCheck 606=true := by
  decide +kernel

private theorem local_row_607 : localLineCheck 607=true := by
  decide +kernel

private theorem local_row_608 : localLineCheck 608=true := by
  decide +kernel

private theorem local_row_609 : localLineCheck 609=true := by
  decide +kernel

private theorem local_row_610 : localLineCheck 610=true := by
  decide +kernel

private theorem local_row_611 : localLineCheck 611=true := by
  decide +kernel

private theorem local_row_612 : localLineCheck 612=true := by
  decide +kernel

private theorem local_row_613 : localLineCheck 613=true := by
  decide +kernel

private theorem local_row_614 : localLineCheck 614=true := by
  decide +kernel

private theorem local_row_615 : localLineCheck 615=true := by
  decide +kernel

private theorem local_row_616 : localLineCheck 616=true := by
  decide +kernel

private theorem local_row_617 : localLineCheck 617=true := by
  decide +kernel

private theorem local_row_618 : localLineCheck 618=true := by
  decide +kernel

private theorem local_row_619 : localLineCheck 619=true := by
  decide +kernel

private theorem local_row_620 : localLineCheck 620=true := by
  decide +kernel

private theorem local_row_621 : localLineCheck 621=true := by
  decide +kernel

private theorem local_row_622 : localLineCheck 622=true := by
  decide +kernel

private theorem local_row_623 : localLineCheck 623=true := by
  decide +kernel

theorem local_slice_12 : ∀ i : Nat, 576≤i → i<624 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (576+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_576
    · exact local_row_577
    · exact local_row_578
    · exact local_row_579
    · exact local_row_580
    · exact local_row_581
    · exact local_row_582
    · exact local_row_583
    · exact local_row_584
    · exact local_row_585
    · exact local_row_586
    · exact local_row_587
    · exact local_row_588
    · exact local_row_589
    · exact local_row_590
    · exact local_row_591
    · exact local_row_592
    · exact local_row_593
    · exact local_row_594
    · exact local_row_595
    · exact local_row_596
    · exact local_row_597
    · exact local_row_598
    · exact local_row_599
    · exact local_row_600
    · exact local_row_601
    · exact local_row_602
    · exact local_row_603
    · exact local_row_604
    · exact local_row_605
    · exact local_row_606
    · exact local_row_607
    · exact local_row_608
    · exact local_row_609
    · exact local_row_610
    · exact local_row_611
    · exact local_row_612
    · exact local_row_613
    · exact local_row_614
    · exact local_row_615
    · exact local_row_616
    · exact local_row_617
    · exact local_row_618
    · exact local_row_619
    · exact local_row_620
    · exact local_row_621
    · exact local_row_622
    · exact local_row_623
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    576 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (576+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_12
end X07AdaptiveZeros.CoupledRank
