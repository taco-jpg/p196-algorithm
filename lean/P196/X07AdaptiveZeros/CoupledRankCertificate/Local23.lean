import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1104 : localLineCheck 1104=true := by
  decide +kernel

private theorem local_row_1105 : localLineCheck 1105=true := by
  decide +kernel

private theorem local_row_1106 : localLineCheck 1106=true := by
  decide +kernel

private theorem local_row_1107 : localLineCheck 1107=true := by
  decide +kernel

private theorem local_row_1108 : localLineCheck 1108=true := by
  decide +kernel

private theorem local_row_1109 : localLineCheck 1109=true := by
  decide +kernel

private theorem local_row_1110 : localLineCheck 1110=true := by
  decide +kernel

private theorem local_row_1111 : localLineCheck 1111=true := by
  decide +kernel

private theorem local_row_1112 : localLineCheck 1112=true := by
  decide +kernel

private theorem local_row_1113 : localLineCheck 1113=true := by
  decide +kernel

private theorem local_row_1114 : localLineCheck 1114=true := by
  decide +kernel

private theorem local_row_1115 : localLineCheck 1115=true := by
  decide +kernel

private theorem local_row_1116 : localLineCheck 1116=true := by
  decide +kernel

private theorem local_row_1117 : localLineCheck 1117=true := by
  decide +kernel

private theorem local_row_1118 : localLineCheck 1118=true := by
  decide +kernel

private theorem local_row_1119 : localLineCheck 1119=true := by
  decide +kernel

private theorem local_row_1120 : localLineCheck 1120=true := by
  decide +kernel

private theorem local_row_1121 : localLineCheck 1121=true := by
  decide +kernel

private theorem local_row_1122 : localLineCheck 1122=true := by
  decide +kernel

private theorem local_row_1123 : localLineCheck 1123=true := by
  decide +kernel

private theorem local_row_1124 : localLineCheck 1124=true := by
  decide +kernel

private theorem local_row_1125 : localLineCheck 1125=true := by
  decide +kernel

private theorem local_row_1126 : localLineCheck 1126=true := by
  decide +kernel

private theorem local_row_1127 : localLineCheck 1127=true := by
  decide +kernel

private theorem local_row_1128 : localLineCheck 1128=true := by
  decide +kernel

private theorem local_row_1129 : localLineCheck 1129=true := by
  decide +kernel

private theorem local_row_1130 : localLineCheck 1130=true := by
  decide +kernel

private theorem local_row_1131 : localLineCheck 1131=true := by
  decide +kernel

private theorem local_row_1132 : localLineCheck 1132=true := by
  decide +kernel

private theorem local_row_1133 : localLineCheck 1133=true := by
  decide +kernel

private theorem local_row_1134 : localLineCheck 1134=true := by
  decide +kernel

private theorem local_row_1135 : localLineCheck 1135=true := by
  decide +kernel

private theorem local_row_1136 : localLineCheck 1136=true := by
  decide +kernel

private theorem local_row_1137 : localLineCheck 1137=true := by
  decide +kernel

private theorem local_row_1138 : localLineCheck 1138=true := by
  decide +kernel

private theorem local_row_1139 : localLineCheck 1139=true := by
  decide +kernel

private theorem local_row_1140 : localLineCheck 1140=true := by
  decide +kernel

private theorem local_row_1141 : localLineCheck 1141=true := by
  decide +kernel

private theorem local_row_1142 : localLineCheck 1142=true := by
  decide +kernel

private theorem local_row_1143 : localLineCheck 1143=true := by
  decide +kernel

private theorem local_row_1144 : localLineCheck 1144=true := by
  decide +kernel

private theorem local_row_1145 : localLineCheck 1145=true := by
  decide +kernel

private theorem local_row_1146 : localLineCheck 1146=true := by
  decide +kernel

private theorem local_row_1147 : localLineCheck 1147=true := by
  decide +kernel

private theorem local_row_1148 : localLineCheck 1148=true := by
  decide +kernel

private theorem local_row_1149 : localLineCheck 1149=true := by
  decide +kernel

private theorem local_row_1150 : localLineCheck 1150=true := by
  decide +kernel

private theorem local_row_1151 : localLineCheck 1151=true := by
  decide +kernel

theorem local_slice_23 : ∀ i : Nat, 1104≤i → i<1152 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1104+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1104
    · exact local_row_1105
    · exact local_row_1106
    · exact local_row_1107
    · exact local_row_1108
    · exact local_row_1109
    · exact local_row_1110
    · exact local_row_1111
    · exact local_row_1112
    · exact local_row_1113
    · exact local_row_1114
    · exact local_row_1115
    · exact local_row_1116
    · exact local_row_1117
    · exact local_row_1118
    · exact local_row_1119
    · exact local_row_1120
    · exact local_row_1121
    · exact local_row_1122
    · exact local_row_1123
    · exact local_row_1124
    · exact local_row_1125
    · exact local_row_1126
    · exact local_row_1127
    · exact local_row_1128
    · exact local_row_1129
    · exact local_row_1130
    · exact local_row_1131
    · exact local_row_1132
    · exact local_row_1133
    · exact local_row_1134
    · exact local_row_1135
    · exact local_row_1136
    · exact local_row_1137
    · exact local_row_1138
    · exact local_row_1139
    · exact local_row_1140
    · exact local_row_1141
    · exact local_row_1142
    · exact local_row_1143
    · exact local_row_1144
    · exact local_row_1145
    · exact local_row_1146
    · exact local_row_1147
    · exact local_row_1148
    · exact local_row_1149
    · exact local_row_1150
    · exact local_row_1151
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1104 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1104+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_23
end X07AdaptiveZeros.CoupledRank
