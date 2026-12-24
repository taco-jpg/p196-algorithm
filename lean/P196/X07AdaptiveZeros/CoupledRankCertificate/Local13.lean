import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_624 : localLineCheck 624=true := by
  decide +kernel

private theorem local_row_625 : localLineCheck 625=true := by
  decide +kernel

private theorem local_row_626 : localLineCheck 626=true := by
  decide +kernel

private theorem local_row_627 : localLineCheck 627=true := by
  decide +kernel

private theorem local_row_628 : localLineCheck 628=true := by
  decide +kernel

private theorem local_row_629 : localLineCheck 629=true := by
  decide +kernel

private theorem local_row_630 : localLineCheck 630=true := by
  decide +kernel

private theorem local_row_631 : localLineCheck 631=true := by
  decide +kernel

private theorem local_row_632 : localLineCheck 632=true := by
  decide +kernel

private theorem local_row_633 : localLineCheck 633=true := by
  decide +kernel

private theorem local_row_634 : localLineCheck 634=true := by
  decide +kernel

private theorem local_row_635 : localLineCheck 635=true := by
  decide +kernel

private theorem local_row_636 : localLineCheck 636=true := by
  decide +kernel

private theorem local_row_637 : localLineCheck 637=true := by
  decide +kernel

private theorem local_row_638 : localLineCheck 638=true := by
  decide +kernel

private theorem local_row_639 : localLineCheck 639=true := by
  decide +kernel

private theorem local_row_640 : localLineCheck 640=true := by
  decide +kernel

private theorem local_row_641 : localLineCheck 641=true := by
  decide +kernel

private theorem local_row_642 : localLineCheck 642=true := by
  decide +kernel

private theorem local_row_643 : localLineCheck 643=true := by
  decide +kernel

private theorem local_row_644 : localLineCheck 644=true := by
  decide +kernel

private theorem local_row_645 : localLineCheck 645=true := by
  decide +kernel

private theorem local_row_646 : localLineCheck 646=true := by
  decide +kernel

private theorem local_row_647 : localLineCheck 647=true := by
  decide +kernel

private theorem local_row_648 : localLineCheck 648=true := by
  decide +kernel

private theorem local_row_649 : localLineCheck 649=true := by
  decide +kernel

private theorem local_row_650 : localLineCheck 650=true := by
  decide +kernel

private theorem local_row_651 : localLineCheck 651=true := by
  decide +kernel

private theorem local_row_652 : localLineCheck 652=true := by
  decide +kernel

private theorem local_row_653 : localLineCheck 653=true := by
  decide +kernel

private theorem local_row_654 : localLineCheck 654=true := by
  decide +kernel

private theorem local_row_655 : localLineCheck 655=true := by
  decide +kernel

private theorem local_row_656 : localLineCheck 656=true := by
  decide +kernel

private theorem local_row_657 : localLineCheck 657=true := by
  decide +kernel

private theorem local_row_658 : localLineCheck 658=true := by
  decide +kernel

private theorem local_row_659 : localLineCheck 659=true := by
  decide +kernel

private theorem local_row_660 : localLineCheck 660=true := by
  decide +kernel

private theorem local_row_661 : localLineCheck 661=true := by
  decide +kernel

private theorem local_row_662 : localLineCheck 662=true := by
  decide +kernel

private theorem local_row_663 : localLineCheck 663=true := by
  decide +kernel

private theorem local_row_664 : localLineCheck 664=true := by
  decide +kernel

private theorem local_row_665 : localLineCheck 665=true := by
  decide +kernel

private theorem local_row_666 : localLineCheck 666=true := by
  decide +kernel

private theorem local_row_667 : localLineCheck 667=true := by
  decide +kernel

private theorem local_row_668 : localLineCheck 668=true := by
  decide +kernel

private theorem local_row_669 : localLineCheck 669=true := by
  decide +kernel

private theorem local_row_670 : localLineCheck 670=true := by
  decide +kernel

private theorem local_row_671 : localLineCheck 671=true := by
  decide +kernel

theorem local_slice_13 : ∀ i : Nat, 624≤i → i<672 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (624+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_624
    · exact local_row_625
    · exact local_row_626
    · exact local_row_627
    · exact local_row_628
    · exact local_row_629
    · exact local_row_630
    · exact local_row_631
    · exact local_row_632
    · exact local_row_633
    · exact local_row_634
    · exact local_row_635
    · exact local_row_636
    · exact local_row_637
    · exact local_row_638
    · exact local_row_639
    · exact local_row_640
    · exact local_row_641
    · exact local_row_642
    · exact local_row_643
    · exact local_row_644
    · exact local_row_645
    · exact local_row_646
    · exact local_row_647
    · exact local_row_648
    · exact local_row_649
    · exact local_row_650
    · exact local_row_651
    · exact local_row_652
    · exact local_row_653
    · exact local_row_654
    · exact local_row_655
    · exact local_row_656
    · exact local_row_657
    · exact local_row_658
    · exact local_row_659
    · exact local_row_660
    · exact local_row_661
    · exact local_row_662
    · exact local_row_663
    · exact local_row_664
    · exact local_row_665
    · exact local_row_666
    · exact local_row_667
    · exact local_row_668
    · exact local_row_669
    · exact local_row_670
    · exact local_row_671
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    624 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (624+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_13
end X07AdaptiveZeros.CoupledRank
