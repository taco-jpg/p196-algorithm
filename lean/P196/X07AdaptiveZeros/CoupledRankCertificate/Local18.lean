import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_864 : localLineCheck 864=true := by
  decide +kernel

private theorem local_row_865 : localLineCheck 865=true := by
  decide +kernel

private theorem local_row_866 : localLineCheck 866=true := by
  decide +kernel

private theorem local_row_867 : localLineCheck 867=true := by
  decide +kernel

private theorem local_row_868 : localLineCheck 868=true := by
  decide +kernel

private theorem local_row_869 : localLineCheck 869=true := by
  decide +kernel

private theorem local_row_870 : localLineCheck 870=true := by
  decide +kernel

private theorem local_row_871 : localLineCheck 871=true := by
  decide +kernel

private theorem local_row_872 : localLineCheck 872=true := by
  decide +kernel

private theorem local_row_873 : localLineCheck 873=true := by
  decide +kernel

private theorem local_row_874 : localLineCheck 874=true := by
  decide +kernel

private theorem local_row_875 : localLineCheck 875=true := by
  decide +kernel

private theorem local_row_876 : localLineCheck 876=true := by
  decide +kernel

private theorem local_row_877 : localLineCheck 877=true := by
  decide +kernel

private theorem local_row_878 : localLineCheck 878=true := by
  decide +kernel

private theorem local_row_879 : localLineCheck 879=true := by
  decide +kernel

private theorem local_row_880 : localLineCheck 880=true := by
  decide +kernel

private theorem local_row_881 : localLineCheck 881=true := by
  decide +kernel

private theorem local_row_882 : localLineCheck 882=true := by
  decide +kernel

private theorem local_row_883 : localLineCheck 883=true := by
  decide +kernel

private theorem local_row_884 : localLineCheck 884=true := by
  decide +kernel

private theorem local_row_885 : localLineCheck 885=true := by
  decide +kernel

private theorem local_row_886 : localLineCheck 886=true := by
  decide +kernel

private theorem local_row_887 : localLineCheck 887=true := by
  decide +kernel

private theorem local_row_888 : localLineCheck 888=true := by
  decide +kernel

private theorem local_row_889 : localLineCheck 889=true := by
  decide +kernel

private theorem local_row_890 : localLineCheck 890=true := by
  decide +kernel

private theorem local_row_891 : localLineCheck 891=true := by
  decide +kernel

private theorem local_row_892 : localLineCheck 892=true := by
  decide +kernel

private theorem local_row_893 : localLineCheck 893=true := by
  decide +kernel

private theorem local_row_894 : localLineCheck 894=true := by
  decide +kernel

private theorem local_row_895 : localLineCheck 895=true := by
  decide +kernel

private theorem local_row_896 : localLineCheck 896=true := by
  decide +kernel

private theorem local_row_897 : localLineCheck 897=true := by
  decide +kernel

private theorem local_row_898 : localLineCheck 898=true := by
  decide +kernel

private theorem local_row_899 : localLineCheck 899=true := by
  decide +kernel

private theorem local_row_900 : localLineCheck 900=true := by
  decide +kernel

private theorem local_row_901 : localLineCheck 901=true := by
  decide +kernel

private theorem local_row_902 : localLineCheck 902=true := by
  decide +kernel

private theorem local_row_903 : localLineCheck 903=true := by
  decide +kernel

private theorem local_row_904 : localLineCheck 904=true := by
  decide +kernel

private theorem local_row_905 : localLineCheck 905=true := by
  decide +kernel

private theorem local_row_906 : localLineCheck 906=true := by
  decide +kernel

private theorem local_row_907 : localLineCheck 907=true := by
  decide +kernel

private theorem local_row_908 : localLineCheck 908=true := by
  decide +kernel

private theorem local_row_909 : localLineCheck 909=true := by
  decide +kernel

private theorem local_row_910 : localLineCheck 910=true := by
  decide +kernel

private theorem local_row_911 : localLineCheck 911=true := by
  decide +kernel

theorem local_slice_18 : ∀ i : Nat, 864≤i → i<912 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (864+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_864
    · exact local_row_865
    · exact local_row_866
    · exact local_row_867
    · exact local_row_868
    · exact local_row_869
    · exact local_row_870
    · exact local_row_871
    · exact local_row_872
    · exact local_row_873
    · exact local_row_874
    · exact local_row_875
    · exact local_row_876
    · exact local_row_877
    · exact local_row_878
    · exact local_row_879
    · exact local_row_880
    · exact local_row_881
    · exact local_row_882
    · exact local_row_883
    · exact local_row_884
    · exact local_row_885
    · exact local_row_886
    · exact local_row_887
    · exact local_row_888
    · exact local_row_889
    · exact local_row_890
    · exact local_row_891
    · exact local_row_892
    · exact local_row_893
    · exact local_row_894
    · exact local_row_895
    · exact local_row_896
    · exact local_row_897
    · exact local_row_898
    · exact local_row_899
    · exact local_row_900
    · exact local_row_901
    · exact local_row_902
    · exact local_row_903
    · exact local_row_904
    · exact local_row_905
    · exact local_row_906
    · exact local_row_907
    · exact local_row_908
    · exact local_row_909
    · exact local_row_910
    · exact local_row_911
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    864 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (864+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_18
end X07AdaptiveZeros.CoupledRank
