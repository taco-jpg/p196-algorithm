import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_720 : localLineCheck 720=true := by
  decide +kernel

private theorem local_row_721 : localLineCheck 721=true := by
  decide +kernel

private theorem local_row_722 : localLineCheck 722=true := by
  decide +kernel

private theorem local_row_723 : localLineCheck 723=true := by
  decide +kernel

private theorem local_row_724 : localLineCheck 724=true := by
  decide +kernel

private theorem local_row_725 : localLineCheck 725=true := by
  decide +kernel

private theorem local_row_726 : localLineCheck 726=true := by
  decide +kernel

private theorem local_row_727 : localLineCheck 727=true := by
  decide +kernel

private theorem local_row_728 : localLineCheck 728=true := by
  decide +kernel

private theorem local_row_729 : localLineCheck 729=true := by
  decide +kernel

private theorem local_row_730 : localLineCheck 730=true := by
  decide +kernel

private theorem local_row_731 : localLineCheck 731=true := by
  decide +kernel

private theorem local_row_732 : localLineCheck 732=true := by
  decide +kernel

private theorem local_row_733 : localLineCheck 733=true := by
  decide +kernel

private theorem local_row_734 : localLineCheck 734=true := by
  decide +kernel

private theorem local_row_735 : localLineCheck 735=true := by
  decide +kernel

private theorem local_row_736 : localLineCheck 736=true := by
  decide +kernel

private theorem local_row_737 : localLineCheck 737=true := by
  decide +kernel

private theorem local_row_738 : localLineCheck 738=true := by
  decide +kernel

private theorem local_row_739 : localLineCheck 739=true := by
  decide +kernel

private theorem local_row_740 : localLineCheck 740=true := by
  decide +kernel

private theorem local_row_741 : localLineCheck 741=true := by
  decide +kernel

private theorem local_row_742 : localLineCheck 742=true := by
  decide +kernel

private theorem local_row_743 : localLineCheck 743=true := by
  decide +kernel

private theorem local_row_744 : localLineCheck 744=true := by
  decide +kernel

private theorem local_row_745 : localLineCheck 745=true := by
  decide +kernel

private theorem local_row_746 : localLineCheck 746=true := by
  decide +kernel

private theorem local_row_747 : localLineCheck 747=true := by
  decide +kernel

private theorem local_row_748 : localLineCheck 748=true := by
  decide +kernel

private theorem local_row_749 : localLineCheck 749=true := by
  decide +kernel

private theorem local_row_750 : localLineCheck 750=true := by
  decide +kernel

private theorem local_row_751 : localLineCheck 751=true := by
  decide +kernel

private theorem local_row_752 : localLineCheck 752=true := by
  decide +kernel

private theorem local_row_753 : localLineCheck 753=true := by
  decide +kernel

private theorem local_row_754 : localLineCheck 754=true := by
  decide +kernel

private theorem local_row_755 : localLineCheck 755=true := by
  decide +kernel

private theorem local_row_756 : localLineCheck 756=true := by
  decide +kernel

private theorem local_row_757 : localLineCheck 757=true := by
  decide +kernel

private theorem local_row_758 : localLineCheck 758=true := by
  decide +kernel

private theorem local_row_759 : localLineCheck 759=true := by
  decide +kernel

private theorem local_row_760 : localLineCheck 760=true := by
  decide +kernel

private theorem local_row_761 : localLineCheck 761=true := by
  decide +kernel

private theorem local_row_762 : localLineCheck 762=true := by
  decide +kernel

private theorem local_row_763 : localLineCheck 763=true := by
  decide +kernel

private theorem local_row_764 : localLineCheck 764=true := by
  decide +kernel

private theorem local_row_765 : localLineCheck 765=true := by
  decide +kernel

private theorem local_row_766 : localLineCheck 766=true := by
  decide +kernel

private theorem local_row_767 : localLineCheck 767=true := by
  decide +kernel

theorem local_slice_15 : ∀ i : Nat, 720≤i → i<768 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (720+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_720
    · exact local_row_721
    · exact local_row_722
    · exact local_row_723
    · exact local_row_724
    · exact local_row_725
    · exact local_row_726
    · exact local_row_727
    · exact local_row_728
    · exact local_row_729
    · exact local_row_730
    · exact local_row_731
    · exact local_row_732
    · exact local_row_733
    · exact local_row_734
    · exact local_row_735
    · exact local_row_736
    · exact local_row_737
    · exact local_row_738
    · exact local_row_739
    · exact local_row_740
    · exact local_row_741
    · exact local_row_742
    · exact local_row_743
    · exact local_row_744
    · exact local_row_745
    · exact local_row_746
    · exact local_row_747
    · exact local_row_748
    · exact local_row_749
    · exact local_row_750
    · exact local_row_751
    · exact local_row_752
    · exact local_row_753
    · exact local_row_754
    · exact local_row_755
    · exact local_row_756
    · exact local_row_757
    · exact local_row_758
    · exact local_row_759
    · exact local_row_760
    · exact local_row_761
    · exact local_row_762
    · exact local_row_763
    · exact local_row_764
    · exact local_row_765
    · exact local_row_766
    · exact local_row_767
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    720 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (720+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_15
end X07AdaptiveZeros.CoupledRank
