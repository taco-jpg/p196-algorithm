import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_816 : localLineCheck 816=true := by
  decide +kernel

private theorem local_row_817 : localLineCheck 817=true := by
  decide +kernel

private theorem local_row_818 : localLineCheck 818=true := by
  decide +kernel

private theorem local_row_819 : localLineCheck 819=true := by
  decide +kernel

private theorem local_row_820 : localLineCheck 820=true := by
  decide +kernel

private theorem local_row_821 : localLineCheck 821=true := by
  decide +kernel

private theorem local_row_822 : localLineCheck 822=true := by
  decide +kernel

private theorem local_row_823 : localLineCheck 823=true := by
  decide +kernel

private theorem local_row_824 : localLineCheck 824=true := by
  decide +kernel

private theorem local_row_825 : localLineCheck 825=true := by
  decide +kernel

private theorem local_row_826 : localLineCheck 826=true := by
  decide +kernel

private theorem local_row_827 : localLineCheck 827=true := by
  decide +kernel

private theorem local_row_828 : localLineCheck 828=true := by
  decide +kernel

private theorem local_row_829 : localLineCheck 829=true := by
  decide +kernel

private theorem local_row_830 : localLineCheck 830=true := by
  decide +kernel

private theorem local_row_831 : localLineCheck 831=true := by
  decide +kernel

private theorem local_row_832 : localLineCheck 832=true := by
  decide +kernel

private theorem local_row_833 : localLineCheck 833=true := by
  decide +kernel

private theorem local_row_834 : localLineCheck 834=true := by
  decide +kernel

private theorem local_row_835 : localLineCheck 835=true := by
  decide +kernel

private theorem local_row_836 : localLineCheck 836=true := by
  decide +kernel

private theorem local_row_837 : localLineCheck 837=true := by
  decide +kernel

private theorem local_row_838 : localLineCheck 838=true := by
  decide +kernel

private theorem local_row_839 : localLineCheck 839=true := by
  decide +kernel

private theorem local_row_840 : localLineCheck 840=true := by
  decide +kernel

private theorem local_row_841 : localLineCheck 841=true := by
  decide +kernel

private theorem local_row_842 : localLineCheck 842=true := by
  decide +kernel

private theorem local_row_843 : localLineCheck 843=true := by
  decide +kernel

private theorem local_row_844 : localLineCheck 844=true := by
  decide +kernel

private theorem local_row_845 : localLineCheck 845=true := by
  decide +kernel

private theorem local_row_846 : localLineCheck 846=true := by
  decide +kernel

private theorem local_row_847 : localLineCheck 847=true := by
  decide +kernel

private theorem local_row_848 : localLineCheck 848=true := by
  decide +kernel

private theorem local_row_849 : localLineCheck 849=true := by
  decide +kernel

private theorem local_row_850 : localLineCheck 850=true := by
  decide +kernel

private theorem local_row_851 : localLineCheck 851=true := by
  decide +kernel

private theorem local_row_852 : localLineCheck 852=true := by
  decide +kernel

private theorem local_row_853 : localLineCheck 853=true := by
  decide +kernel

private theorem local_row_854 : localLineCheck 854=true := by
  decide +kernel

private theorem local_row_855 : localLineCheck 855=true := by
  decide +kernel

private theorem local_row_856 : localLineCheck 856=true := by
  decide +kernel

private theorem local_row_857 : localLineCheck 857=true := by
  decide +kernel

private theorem local_row_858 : localLineCheck 858=true := by
  decide +kernel

private theorem local_row_859 : localLineCheck 859=true := by
  decide +kernel

private theorem local_row_860 : localLineCheck 860=true := by
  decide +kernel

private theorem local_row_861 : localLineCheck 861=true := by
  decide +kernel

private theorem local_row_862 : localLineCheck 862=true := by
  decide +kernel

private theorem local_row_863 : localLineCheck 863=true := by
  decide +kernel

theorem local_slice_17 : ∀ i : Nat, 816≤i → i<864 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (816+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_816
    · exact local_row_817
    · exact local_row_818
    · exact local_row_819
    · exact local_row_820
    · exact local_row_821
    · exact local_row_822
    · exact local_row_823
    · exact local_row_824
    · exact local_row_825
    · exact local_row_826
    · exact local_row_827
    · exact local_row_828
    · exact local_row_829
    · exact local_row_830
    · exact local_row_831
    · exact local_row_832
    · exact local_row_833
    · exact local_row_834
    · exact local_row_835
    · exact local_row_836
    · exact local_row_837
    · exact local_row_838
    · exact local_row_839
    · exact local_row_840
    · exact local_row_841
    · exact local_row_842
    · exact local_row_843
    · exact local_row_844
    · exact local_row_845
    · exact local_row_846
    · exact local_row_847
    · exact local_row_848
    · exact local_row_849
    · exact local_row_850
    · exact local_row_851
    · exact local_row_852
    · exact local_row_853
    · exact local_row_854
    · exact local_row_855
    · exact local_row_856
    · exact local_row_857
    · exact local_row_858
    · exact local_row_859
    · exact local_row_860
    · exact local_row_861
    · exact local_row_862
    · exact local_row_863
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    816 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (816+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_17
end X07AdaptiveZeros.CoupledRank
