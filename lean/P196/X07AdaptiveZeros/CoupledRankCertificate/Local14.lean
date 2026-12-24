import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_672 : localLineCheck 672=true := by
  decide +kernel

private theorem local_row_673 : localLineCheck 673=true := by
  decide +kernel

private theorem local_row_674 : localLineCheck 674=true := by
  decide +kernel

private theorem local_row_675 : localLineCheck 675=true := by
  decide +kernel

private theorem local_row_676 : localLineCheck 676=true := by
  decide +kernel

private theorem local_row_677 : localLineCheck 677=true := by
  decide +kernel

private theorem local_row_678 : localLineCheck 678=true := by
  decide +kernel

private theorem local_row_679 : localLineCheck 679=true := by
  decide +kernel

private theorem local_row_680 : localLineCheck 680=true := by
  decide +kernel

private theorem local_row_681 : localLineCheck 681=true := by
  decide +kernel

private theorem local_row_682 : localLineCheck 682=true := by
  decide +kernel

private theorem local_row_683 : localLineCheck 683=true := by
  decide +kernel

private theorem local_row_684 : localLineCheck 684=true := by
  decide +kernel

private theorem local_row_685 : localLineCheck 685=true := by
  decide +kernel

private theorem local_row_686 : localLineCheck 686=true := by
  decide +kernel

private theorem local_row_687 : localLineCheck 687=true := by
  decide +kernel

private theorem local_row_688 : localLineCheck 688=true := by
  decide +kernel

private theorem local_row_689 : localLineCheck 689=true := by
  decide +kernel

private theorem local_row_690 : localLineCheck 690=true := by
  decide +kernel

private theorem local_row_691 : localLineCheck 691=true := by
  decide +kernel

private theorem local_row_692 : localLineCheck 692=true := by
  decide +kernel

private theorem local_row_693 : localLineCheck 693=true := by
  decide +kernel

private theorem local_row_694 : localLineCheck 694=true := by
  decide +kernel

private theorem local_row_695 : localLineCheck 695=true := by
  decide +kernel

private theorem local_row_696 : localLineCheck 696=true := by
  decide +kernel

private theorem local_row_697 : localLineCheck 697=true := by
  decide +kernel

private theorem local_row_698 : localLineCheck 698=true := by
  decide +kernel

private theorem local_row_699 : localLineCheck 699=true := by
  decide +kernel

private theorem local_row_700 : localLineCheck 700=true := by
  decide +kernel

private theorem local_row_701 : localLineCheck 701=true := by
  decide +kernel

private theorem local_row_702 : localLineCheck 702=true := by
  decide +kernel

private theorem local_row_703 : localLineCheck 703=true := by
  decide +kernel

private theorem local_row_704 : localLineCheck 704=true := by
  decide +kernel

private theorem local_row_705 : localLineCheck 705=true := by
  decide +kernel

private theorem local_row_706 : localLineCheck 706=true := by
  decide +kernel

private theorem local_row_707 : localLineCheck 707=true := by
  decide +kernel

private theorem local_row_708 : localLineCheck 708=true := by
  decide +kernel

private theorem local_row_709 : localLineCheck 709=true := by
  decide +kernel

private theorem local_row_710 : localLineCheck 710=true := by
  decide +kernel

private theorem local_row_711 : localLineCheck 711=true := by
  decide +kernel

private theorem local_row_712 : localLineCheck 712=true := by
  decide +kernel

private theorem local_row_713 : localLineCheck 713=true := by
  decide +kernel

private theorem local_row_714 : localLineCheck 714=true := by
  decide +kernel

private theorem local_row_715 : localLineCheck 715=true := by
  decide +kernel

private theorem local_row_716 : localLineCheck 716=true := by
  decide +kernel

private theorem local_row_717 : localLineCheck 717=true := by
  decide +kernel

private theorem local_row_718 : localLineCheck 718=true := by
  decide +kernel

private theorem local_row_719 : localLineCheck 719=true := by
  decide +kernel

theorem local_slice_14 : ∀ i : Nat, 672≤i → i<720 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (672+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_672
    · exact local_row_673
    · exact local_row_674
    · exact local_row_675
    · exact local_row_676
    · exact local_row_677
    · exact local_row_678
    · exact local_row_679
    · exact local_row_680
    · exact local_row_681
    · exact local_row_682
    · exact local_row_683
    · exact local_row_684
    · exact local_row_685
    · exact local_row_686
    · exact local_row_687
    · exact local_row_688
    · exact local_row_689
    · exact local_row_690
    · exact local_row_691
    · exact local_row_692
    · exact local_row_693
    · exact local_row_694
    · exact local_row_695
    · exact local_row_696
    · exact local_row_697
    · exact local_row_698
    · exact local_row_699
    · exact local_row_700
    · exact local_row_701
    · exact local_row_702
    · exact local_row_703
    · exact local_row_704
    · exact local_row_705
    · exact local_row_706
    · exact local_row_707
    · exact local_row_708
    · exact local_row_709
    · exact local_row_710
    · exact local_row_711
    · exact local_row_712
    · exact local_row_713
    · exact local_row_714
    · exact local_row_715
    · exact local_row_716
    · exact local_row_717
    · exact local_row_718
    · exact local_row_719
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    672 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (672+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_14
end X07AdaptiveZeros.CoupledRank
