import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1008 : localLineCheck 1008=true := by
  decide +kernel

private theorem local_row_1009 : localLineCheck 1009=true := by
  decide +kernel

private theorem local_row_1010 : localLineCheck 1010=true := by
  decide +kernel

private theorem local_row_1011 : localLineCheck 1011=true := by
  decide +kernel

private theorem local_row_1012 : localLineCheck 1012=true := by
  decide +kernel

private theorem local_row_1013 : localLineCheck 1013=true := by
  decide +kernel

private theorem local_row_1014 : localLineCheck 1014=true := by
  decide +kernel

private theorem local_row_1015 : localLineCheck 1015=true := by
  decide +kernel

private theorem local_row_1016 : localLineCheck 1016=true := by
  decide +kernel

private theorem local_row_1017 : localLineCheck 1017=true := by
  decide +kernel

private theorem local_row_1018 : localLineCheck 1018=true := by
  decide +kernel

private theorem local_row_1019 : localLineCheck 1019=true := by
  decide +kernel

private theorem local_row_1020 : localLineCheck 1020=true := by
  decide +kernel

private theorem local_row_1021 : localLineCheck 1021=true := by
  decide +kernel

private theorem local_row_1022 : localLineCheck 1022=true := by
  decide +kernel

private theorem local_row_1023 : localLineCheck 1023=true := by
  decide +kernel

private theorem local_row_1024 : localLineCheck 1024=true := by
  decide +kernel

private theorem local_row_1025 : localLineCheck 1025=true := by
  decide +kernel

private theorem local_row_1026 : localLineCheck 1026=true := by
  decide +kernel

private theorem local_row_1027 : localLineCheck 1027=true := by
  decide +kernel

private theorem local_row_1028 : localLineCheck 1028=true := by
  decide +kernel

private theorem local_row_1029 : localLineCheck 1029=true := by
  decide +kernel

private theorem local_row_1030 : localLineCheck 1030=true := by
  decide +kernel

private theorem local_row_1031 : localLineCheck 1031=true := by
  decide +kernel

private theorem local_row_1032 : localLineCheck 1032=true := by
  decide +kernel

private theorem local_row_1033 : localLineCheck 1033=true := by
  decide +kernel

private theorem local_row_1034 : localLineCheck 1034=true := by
  decide +kernel

private theorem local_row_1035 : localLineCheck 1035=true := by
  decide +kernel

private theorem local_row_1036 : localLineCheck 1036=true := by
  decide +kernel

private theorem local_row_1037 : localLineCheck 1037=true := by
  decide +kernel

private theorem local_row_1038 : localLineCheck 1038=true := by
  decide +kernel

private theorem local_row_1039 : localLineCheck 1039=true := by
  decide +kernel

private theorem local_row_1040 : localLineCheck 1040=true := by
  decide +kernel

private theorem local_row_1041 : localLineCheck 1041=true := by
  decide +kernel

private theorem local_row_1042 : localLineCheck 1042=true := by
  decide +kernel

private theorem local_row_1043 : localLineCheck 1043=true := by
  decide +kernel

private theorem local_row_1044 : localLineCheck 1044=true := by
  decide +kernel

private theorem local_row_1045 : localLineCheck 1045=true := by
  decide +kernel

private theorem local_row_1046 : localLineCheck 1046=true := by
  decide +kernel

private theorem local_row_1047 : localLineCheck 1047=true := by
  decide +kernel

private theorem local_row_1048 : localLineCheck 1048=true := by
  decide +kernel

private theorem local_row_1049 : localLineCheck 1049=true := by
  decide +kernel

private theorem local_row_1050 : localLineCheck 1050=true := by
  decide +kernel

private theorem local_row_1051 : localLineCheck 1051=true := by
  decide +kernel

private theorem local_row_1052 : localLineCheck 1052=true := by
  decide +kernel

private theorem local_row_1053 : localLineCheck 1053=true := by
  decide +kernel

private theorem local_row_1054 : localLineCheck 1054=true := by
  decide +kernel

private theorem local_row_1055 : localLineCheck 1055=true := by
  decide +kernel

theorem local_slice_21 : ∀ i : Nat, 1008≤i → i<1056 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1008+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1008
    · exact local_row_1009
    · exact local_row_1010
    · exact local_row_1011
    · exact local_row_1012
    · exact local_row_1013
    · exact local_row_1014
    · exact local_row_1015
    · exact local_row_1016
    · exact local_row_1017
    · exact local_row_1018
    · exact local_row_1019
    · exact local_row_1020
    · exact local_row_1021
    · exact local_row_1022
    · exact local_row_1023
    · exact local_row_1024
    · exact local_row_1025
    · exact local_row_1026
    · exact local_row_1027
    · exact local_row_1028
    · exact local_row_1029
    · exact local_row_1030
    · exact local_row_1031
    · exact local_row_1032
    · exact local_row_1033
    · exact local_row_1034
    · exact local_row_1035
    · exact local_row_1036
    · exact local_row_1037
    · exact local_row_1038
    · exact local_row_1039
    · exact local_row_1040
    · exact local_row_1041
    · exact local_row_1042
    · exact local_row_1043
    · exact local_row_1044
    · exact local_row_1045
    · exact local_row_1046
    · exact local_row_1047
    · exact local_row_1048
    · exact local_row_1049
    · exact local_row_1050
    · exact local_row_1051
    · exact local_row_1052
    · exact local_row_1053
    · exact local_row_1054
    · exact local_row_1055
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1008 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1008+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_21
end X07AdaptiveZeros.CoupledRank
