import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1152 : localLineCheck 1152=true := by
  decide +kernel

private theorem local_row_1153 : localLineCheck 1153=true := by
  decide +kernel

private theorem local_row_1154 : localLineCheck 1154=true := by
  decide +kernel

private theorem local_row_1155 : localLineCheck 1155=true := by
  decide +kernel

private theorem local_row_1156 : localLineCheck 1156=true := by
  decide +kernel

private theorem local_row_1157 : localLineCheck 1157=true := by
  decide +kernel

private theorem local_row_1158 : localLineCheck 1158=true := by
  decide +kernel

private theorem local_row_1159 : localLineCheck 1159=true := by
  decide +kernel

private theorem local_row_1160 : localLineCheck 1160=true := by
  decide +kernel

private theorem local_row_1161 : localLineCheck 1161=true := by
  decide +kernel

private theorem local_row_1162 : localLineCheck 1162=true := by
  decide +kernel

private theorem local_row_1163 : localLineCheck 1163=true := by
  decide +kernel

private theorem local_row_1164 : localLineCheck 1164=true := by
  decide +kernel

private theorem local_row_1165 : localLineCheck 1165=true := by
  decide +kernel

private theorem local_row_1166 : localLineCheck 1166=true := by
  decide +kernel

private theorem local_row_1167 : localLineCheck 1167=true := by
  decide +kernel

private theorem local_row_1168 : localLineCheck 1168=true := by
  decide +kernel

private theorem local_row_1169 : localLineCheck 1169=true := by
  decide +kernel

private theorem local_row_1170 : localLineCheck 1170=true := by
  decide +kernel

private theorem local_row_1171 : localLineCheck 1171=true := by
  decide +kernel

private theorem local_row_1172 : localLineCheck 1172=true := by
  decide +kernel

private theorem local_row_1173 : localLineCheck 1173=true := by
  decide +kernel

private theorem local_row_1174 : localLineCheck 1174=true := by
  decide +kernel

private theorem local_row_1175 : localLineCheck 1175=true := by
  decide +kernel

private theorem local_row_1176 : localLineCheck 1176=true := by
  decide +kernel

private theorem local_row_1177 : localLineCheck 1177=true := by
  decide +kernel

private theorem local_row_1178 : localLineCheck 1178=true := by
  decide +kernel

private theorem local_row_1179 : localLineCheck 1179=true := by
  decide +kernel

private theorem local_row_1180 : localLineCheck 1180=true := by
  decide +kernel

private theorem local_row_1181 : localLineCheck 1181=true := by
  decide +kernel

private theorem local_row_1182 : localLineCheck 1182=true := by
  decide +kernel

private theorem local_row_1183 : localLineCheck 1183=true := by
  decide +kernel

private theorem local_row_1184 : localLineCheck 1184=true := by
  decide +kernel

private theorem local_row_1185 : localLineCheck 1185=true := by
  decide +kernel

private theorem local_row_1186 : localLineCheck 1186=true := by
  decide +kernel

private theorem local_row_1187 : localLineCheck 1187=true := by
  decide +kernel

private theorem local_row_1188 : localLineCheck 1188=true := by
  decide +kernel

private theorem local_row_1189 : localLineCheck 1189=true := by
  decide +kernel

private theorem local_row_1190 : localLineCheck 1190=true := by
  decide +kernel

private theorem local_row_1191 : localLineCheck 1191=true := by
  decide +kernel

private theorem local_row_1192 : localLineCheck 1192=true := by
  decide +kernel

private theorem local_row_1193 : localLineCheck 1193=true := by
  decide +kernel

private theorem local_row_1194 : localLineCheck 1194=true := by
  decide +kernel

private theorem local_row_1195 : localLineCheck 1195=true := by
  decide +kernel

private theorem local_row_1196 : localLineCheck 1196=true := by
  decide +kernel

private theorem local_row_1197 : localLineCheck 1197=true := by
  decide +kernel

private theorem local_row_1198 : localLineCheck 1198=true := by
  decide +kernel

private theorem local_row_1199 : localLineCheck 1199=true := by
  decide +kernel

theorem local_slice_24 : ∀ i : Nat, 1152≤i → i<1200 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1152+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1152
    · exact local_row_1153
    · exact local_row_1154
    · exact local_row_1155
    · exact local_row_1156
    · exact local_row_1157
    · exact local_row_1158
    · exact local_row_1159
    · exact local_row_1160
    · exact local_row_1161
    · exact local_row_1162
    · exact local_row_1163
    · exact local_row_1164
    · exact local_row_1165
    · exact local_row_1166
    · exact local_row_1167
    · exact local_row_1168
    · exact local_row_1169
    · exact local_row_1170
    · exact local_row_1171
    · exact local_row_1172
    · exact local_row_1173
    · exact local_row_1174
    · exact local_row_1175
    · exact local_row_1176
    · exact local_row_1177
    · exact local_row_1178
    · exact local_row_1179
    · exact local_row_1180
    · exact local_row_1181
    · exact local_row_1182
    · exact local_row_1183
    · exact local_row_1184
    · exact local_row_1185
    · exact local_row_1186
    · exact local_row_1187
    · exact local_row_1188
    · exact local_row_1189
    · exact local_row_1190
    · exact local_row_1191
    · exact local_row_1192
    · exact local_row_1193
    · exact local_row_1194
    · exact local_row_1195
    · exact local_row_1196
    · exact local_row_1197
    · exact local_row_1198
    · exact local_row_1199
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1152 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1152+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_24
end X07AdaptiveZeros.CoupledRank
