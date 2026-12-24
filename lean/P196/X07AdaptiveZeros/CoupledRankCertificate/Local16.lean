import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_768 : localLineCheck 768=true := by
  decide +kernel

private theorem local_row_769 : localLineCheck 769=true := by
  decide +kernel

private theorem local_row_770 : localLineCheck 770=true := by
  decide +kernel

private theorem local_row_771 : localLineCheck 771=true := by
  decide +kernel

private theorem local_row_772 : localLineCheck 772=true := by
  decide +kernel

private theorem local_row_773 : localLineCheck 773=true := by
  decide +kernel

private theorem local_row_774 : localLineCheck 774=true := by
  decide +kernel

private theorem local_row_775 : localLineCheck 775=true := by
  decide +kernel

private theorem local_row_776 : localLineCheck 776=true := by
  decide +kernel

private theorem local_row_777 : localLineCheck 777=true := by
  decide +kernel

private theorem local_row_778 : localLineCheck 778=true := by
  decide +kernel

private theorem local_row_779 : localLineCheck 779=true := by
  decide +kernel

private theorem local_row_780 : localLineCheck 780=true := by
  decide +kernel

private theorem local_row_781 : localLineCheck 781=true := by
  decide +kernel

private theorem local_row_782 : localLineCheck 782=true := by
  decide +kernel

private theorem local_row_783 : localLineCheck 783=true := by
  decide +kernel

private theorem local_row_784 : localLineCheck 784=true := by
  decide +kernel

private theorem local_row_785 : localLineCheck 785=true := by
  decide +kernel

private theorem local_row_786 : localLineCheck 786=true := by
  decide +kernel

private theorem local_row_787 : localLineCheck 787=true := by
  decide +kernel

private theorem local_row_788 : localLineCheck 788=true := by
  decide +kernel

private theorem local_row_789 : localLineCheck 789=true := by
  decide +kernel

private theorem local_row_790 : localLineCheck 790=true := by
  decide +kernel

private theorem local_row_791 : localLineCheck 791=true := by
  decide +kernel

private theorem local_row_792 : localLineCheck 792=true := by
  decide +kernel

private theorem local_row_793 : localLineCheck 793=true := by
  decide +kernel

private theorem local_row_794 : localLineCheck 794=true := by
  decide +kernel

private theorem local_row_795 : localLineCheck 795=true := by
  decide +kernel

private theorem local_row_796 : localLineCheck 796=true := by
  decide +kernel

private theorem local_row_797 : localLineCheck 797=true := by
  decide +kernel

private theorem local_row_798 : localLineCheck 798=true := by
  decide +kernel

private theorem local_row_799 : localLineCheck 799=true := by
  decide +kernel

private theorem local_row_800 : localLineCheck 800=true := by
  decide +kernel

private theorem local_row_801 : localLineCheck 801=true := by
  decide +kernel

private theorem local_row_802 : localLineCheck 802=true := by
  decide +kernel

private theorem local_row_803 : localLineCheck 803=true := by
  decide +kernel

private theorem local_row_804 : localLineCheck 804=true := by
  decide +kernel

private theorem local_row_805 : localLineCheck 805=true := by
  decide +kernel

private theorem local_row_806 : localLineCheck 806=true := by
  decide +kernel

private theorem local_row_807 : localLineCheck 807=true := by
  decide +kernel

private theorem local_row_808 : localLineCheck 808=true := by
  decide +kernel

private theorem local_row_809 : localLineCheck 809=true := by
  decide +kernel

private theorem local_row_810 : localLineCheck 810=true := by
  decide +kernel

private theorem local_row_811 : localLineCheck 811=true := by
  decide +kernel

private theorem local_row_812 : localLineCheck 812=true := by
  decide +kernel

private theorem local_row_813 : localLineCheck 813=true := by
  decide +kernel

private theorem local_row_814 : localLineCheck 814=true := by
  decide +kernel

private theorem local_row_815 : localLineCheck 815=true := by
  decide +kernel

theorem local_slice_16 : ∀ i : Nat, 768≤i → i<816 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (768+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_768
    · exact local_row_769
    · exact local_row_770
    · exact local_row_771
    · exact local_row_772
    · exact local_row_773
    · exact local_row_774
    · exact local_row_775
    · exact local_row_776
    · exact local_row_777
    · exact local_row_778
    · exact local_row_779
    · exact local_row_780
    · exact local_row_781
    · exact local_row_782
    · exact local_row_783
    · exact local_row_784
    · exact local_row_785
    · exact local_row_786
    · exact local_row_787
    · exact local_row_788
    · exact local_row_789
    · exact local_row_790
    · exact local_row_791
    · exact local_row_792
    · exact local_row_793
    · exact local_row_794
    · exact local_row_795
    · exact local_row_796
    · exact local_row_797
    · exact local_row_798
    · exact local_row_799
    · exact local_row_800
    · exact local_row_801
    · exact local_row_802
    · exact local_row_803
    · exact local_row_804
    · exact local_row_805
    · exact local_row_806
    · exact local_row_807
    · exact local_row_808
    · exact local_row_809
    · exact local_row_810
    · exact local_row_811
    · exact local_row_812
    · exact local_row_813
    · exact local_row_814
    · exact local_row_815
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    768 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (768+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_16
end X07AdaptiveZeros.CoupledRank
