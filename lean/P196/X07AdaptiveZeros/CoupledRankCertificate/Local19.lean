import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_912 : localLineCheck 912=true := by
  decide +kernel

private theorem local_row_913 : localLineCheck 913=true := by
  decide +kernel

private theorem local_row_914 : localLineCheck 914=true := by
  decide +kernel

private theorem local_row_915 : localLineCheck 915=true := by
  decide +kernel

private theorem local_row_916 : localLineCheck 916=true := by
  decide +kernel

private theorem local_row_917 : localLineCheck 917=true := by
  decide +kernel

private theorem local_row_918 : localLineCheck 918=true := by
  decide +kernel

private theorem local_row_919 : localLineCheck 919=true := by
  decide +kernel

private theorem local_row_920 : localLineCheck 920=true := by
  decide +kernel

private theorem local_row_921 : localLineCheck 921=true := by
  decide +kernel

private theorem local_row_922 : localLineCheck 922=true := by
  decide +kernel

private theorem local_row_923 : localLineCheck 923=true := by
  decide +kernel

private theorem local_row_924 : localLineCheck 924=true := by
  decide +kernel

private theorem local_row_925 : localLineCheck 925=true := by
  decide +kernel

private theorem local_row_926 : localLineCheck 926=true := by
  decide +kernel

private theorem local_row_927 : localLineCheck 927=true := by
  decide +kernel

private theorem local_row_928 : localLineCheck 928=true := by
  decide +kernel

private theorem local_row_929 : localLineCheck 929=true := by
  decide +kernel

private theorem local_row_930 : localLineCheck 930=true := by
  decide +kernel

private theorem local_row_931 : localLineCheck 931=true := by
  decide +kernel

private theorem local_row_932 : localLineCheck 932=true := by
  decide +kernel

private theorem local_row_933 : localLineCheck 933=true := by
  decide +kernel

private theorem local_row_934 : localLineCheck 934=true := by
  decide +kernel

private theorem local_row_935 : localLineCheck 935=true := by
  decide +kernel

private theorem local_row_936 : localLineCheck 936=true := by
  decide +kernel

private theorem local_row_937 : localLineCheck 937=true := by
  decide +kernel

private theorem local_row_938 : localLineCheck 938=true := by
  decide +kernel

private theorem local_row_939 : localLineCheck 939=true := by
  decide +kernel

private theorem local_row_940 : localLineCheck 940=true := by
  decide +kernel

private theorem local_row_941 : localLineCheck 941=true := by
  decide +kernel

private theorem local_row_942 : localLineCheck 942=true := by
  decide +kernel

private theorem local_row_943 : localLineCheck 943=true := by
  decide +kernel

private theorem local_row_944 : localLineCheck 944=true := by
  decide +kernel

private theorem local_row_945 : localLineCheck 945=true := by
  decide +kernel

private theorem local_row_946 : localLineCheck 946=true := by
  decide +kernel

private theorem local_row_947 : localLineCheck 947=true := by
  decide +kernel

private theorem local_row_948 : localLineCheck 948=true := by
  decide +kernel

private theorem local_row_949 : localLineCheck 949=true := by
  decide +kernel

private theorem local_row_950 : localLineCheck 950=true := by
  decide +kernel

private theorem local_row_951 : localLineCheck 951=true := by
  decide +kernel

private theorem local_row_952 : localLineCheck 952=true := by
  decide +kernel

private theorem local_row_953 : localLineCheck 953=true := by
  decide +kernel

private theorem local_row_954 : localLineCheck 954=true := by
  decide +kernel

private theorem local_row_955 : localLineCheck 955=true := by
  decide +kernel

private theorem local_row_956 : localLineCheck 956=true := by
  decide +kernel

private theorem local_row_957 : localLineCheck 957=true := by
  decide +kernel

private theorem local_row_958 : localLineCheck 958=true := by
  decide +kernel

private theorem local_row_959 : localLineCheck 959=true := by
  decide +kernel

theorem local_slice_19 : ∀ i : Nat, 912≤i → i<960 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (912+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_912
    · exact local_row_913
    · exact local_row_914
    · exact local_row_915
    · exact local_row_916
    · exact local_row_917
    · exact local_row_918
    · exact local_row_919
    · exact local_row_920
    · exact local_row_921
    · exact local_row_922
    · exact local_row_923
    · exact local_row_924
    · exact local_row_925
    · exact local_row_926
    · exact local_row_927
    · exact local_row_928
    · exact local_row_929
    · exact local_row_930
    · exact local_row_931
    · exact local_row_932
    · exact local_row_933
    · exact local_row_934
    · exact local_row_935
    · exact local_row_936
    · exact local_row_937
    · exact local_row_938
    · exact local_row_939
    · exact local_row_940
    · exact local_row_941
    · exact local_row_942
    · exact local_row_943
    · exact local_row_944
    · exact local_row_945
    · exact local_row_946
    · exact local_row_947
    · exact local_row_948
    · exact local_row_949
    · exact local_row_950
    · exact local_row_951
    · exact local_row_952
    · exact local_row_953
    · exact local_row_954
    · exact local_row_955
    · exact local_row_956
    · exact local_row_957
    · exact local_row_958
    · exact local_row_959
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    912 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (912+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_19
end X07AdaptiveZeros.CoupledRank
