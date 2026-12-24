import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1056 : localLineCheck 1056=true := by
  decide +kernel

private theorem local_row_1057 : localLineCheck 1057=true := by
  decide +kernel

private theorem local_row_1058 : localLineCheck 1058=true := by
  decide +kernel

private theorem local_row_1059 : localLineCheck 1059=true := by
  decide +kernel

private theorem local_row_1060 : localLineCheck 1060=true := by
  decide +kernel

private theorem local_row_1061 : localLineCheck 1061=true := by
  decide +kernel

private theorem local_row_1062 : localLineCheck 1062=true := by
  decide +kernel

private theorem local_row_1063 : localLineCheck 1063=true := by
  decide +kernel

private theorem local_row_1064 : localLineCheck 1064=true := by
  decide +kernel

private theorem local_row_1065 : localLineCheck 1065=true := by
  decide +kernel

private theorem local_row_1066 : localLineCheck 1066=true := by
  decide +kernel

private theorem local_row_1067 : localLineCheck 1067=true := by
  decide +kernel

private theorem local_row_1068 : localLineCheck 1068=true := by
  decide +kernel

private theorem local_row_1069 : localLineCheck 1069=true := by
  decide +kernel

private theorem local_row_1070 : localLineCheck 1070=true := by
  decide +kernel

private theorem local_row_1071 : localLineCheck 1071=true := by
  decide +kernel

private theorem local_row_1072 : localLineCheck 1072=true := by
  decide +kernel

private theorem local_row_1073 : localLineCheck 1073=true := by
  decide +kernel

private theorem local_row_1074 : localLineCheck 1074=true := by
  decide +kernel

private theorem local_row_1075 : localLineCheck 1075=true := by
  decide +kernel

private theorem local_row_1076 : localLineCheck 1076=true := by
  decide +kernel

private theorem local_row_1077 : localLineCheck 1077=true := by
  decide +kernel

private theorem local_row_1078 : localLineCheck 1078=true := by
  decide +kernel

private theorem local_row_1079 : localLineCheck 1079=true := by
  decide +kernel

private theorem local_row_1080 : localLineCheck 1080=true := by
  decide +kernel

private theorem local_row_1081 : localLineCheck 1081=true := by
  decide +kernel

private theorem local_row_1082 : localLineCheck 1082=true := by
  decide +kernel

private theorem local_row_1083 : localLineCheck 1083=true := by
  decide +kernel

private theorem local_row_1084 : localLineCheck 1084=true := by
  decide +kernel

private theorem local_row_1085 : localLineCheck 1085=true := by
  decide +kernel

private theorem local_row_1086 : localLineCheck 1086=true := by
  decide +kernel

private theorem local_row_1087 : localLineCheck 1087=true := by
  decide +kernel

private theorem local_row_1088 : localLineCheck 1088=true := by
  decide +kernel

private theorem local_row_1089 : localLineCheck 1089=true := by
  decide +kernel

private theorem local_row_1090 : localLineCheck 1090=true := by
  decide +kernel

private theorem local_row_1091 : localLineCheck 1091=true := by
  decide +kernel

private theorem local_row_1092 : localLineCheck 1092=true := by
  decide +kernel

private theorem local_row_1093 : localLineCheck 1093=true := by
  decide +kernel

private theorem local_row_1094 : localLineCheck 1094=true := by
  decide +kernel

private theorem local_row_1095 : localLineCheck 1095=true := by
  decide +kernel

private theorem local_row_1096 : localLineCheck 1096=true := by
  decide +kernel

private theorem local_row_1097 : localLineCheck 1097=true := by
  decide +kernel

private theorem local_row_1098 : localLineCheck 1098=true := by
  decide +kernel

private theorem local_row_1099 : localLineCheck 1099=true := by
  decide +kernel

private theorem local_row_1100 : localLineCheck 1100=true := by
  decide +kernel

private theorem local_row_1101 : localLineCheck 1101=true := by
  decide +kernel

private theorem local_row_1102 : localLineCheck 1102=true := by
  decide +kernel

private theorem local_row_1103 : localLineCheck 1103=true := by
  decide +kernel

theorem local_slice_22 : ∀ i : Nat, 1056≤i → i<1104 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1056+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1056
    · exact local_row_1057
    · exact local_row_1058
    · exact local_row_1059
    · exact local_row_1060
    · exact local_row_1061
    · exact local_row_1062
    · exact local_row_1063
    · exact local_row_1064
    · exact local_row_1065
    · exact local_row_1066
    · exact local_row_1067
    · exact local_row_1068
    · exact local_row_1069
    · exact local_row_1070
    · exact local_row_1071
    · exact local_row_1072
    · exact local_row_1073
    · exact local_row_1074
    · exact local_row_1075
    · exact local_row_1076
    · exact local_row_1077
    · exact local_row_1078
    · exact local_row_1079
    · exact local_row_1080
    · exact local_row_1081
    · exact local_row_1082
    · exact local_row_1083
    · exact local_row_1084
    · exact local_row_1085
    · exact local_row_1086
    · exact local_row_1087
    · exact local_row_1088
    · exact local_row_1089
    · exact local_row_1090
    · exact local_row_1091
    · exact local_row_1092
    · exact local_row_1093
    · exact local_row_1094
    · exact local_row_1095
    · exact local_row_1096
    · exact local_row_1097
    · exact local_row_1098
    · exact local_row_1099
    · exact local_row_1100
    · exact local_row_1101
    · exact local_row_1102
    · exact local_row_1103
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1056 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1056+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_22
end X07AdaptiveZeros.CoupledRank
