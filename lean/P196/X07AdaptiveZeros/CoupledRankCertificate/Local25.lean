import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1200 : localLineCheck 1200=true := by
  decide +kernel

private theorem local_row_1201 : localLineCheck 1201=true := by
  decide +kernel

private theorem local_row_1202 : localLineCheck 1202=true := by
  decide +kernel

private theorem local_row_1203 : localLineCheck 1203=true := by
  decide +kernel

private theorem local_row_1204 : localLineCheck 1204=true := by
  decide +kernel

private theorem local_row_1205 : localLineCheck 1205=true := by
  decide +kernel

private theorem local_row_1206 : localLineCheck 1206=true := by
  decide +kernel

private theorem local_row_1207 : localLineCheck 1207=true := by
  decide +kernel

private theorem local_row_1208 : localLineCheck 1208=true := by
  decide +kernel

private theorem local_row_1209 : localLineCheck 1209=true := by
  decide +kernel

private theorem local_row_1210 : localLineCheck 1210=true := by
  decide +kernel

private theorem local_row_1211 : localLineCheck 1211=true := by
  decide +kernel

private theorem local_row_1212 : localLineCheck 1212=true := by
  decide +kernel

private theorem local_row_1213 : localLineCheck 1213=true := by
  decide +kernel

private theorem local_row_1214 : localLineCheck 1214=true := by
  decide +kernel

private theorem local_row_1215 : localLineCheck 1215=true := by
  decide +kernel

private theorem local_row_1216 : localLineCheck 1216=true := by
  decide +kernel

private theorem local_row_1217 : localLineCheck 1217=true := by
  decide +kernel

private theorem local_row_1218 : localLineCheck 1218=true := by
  decide +kernel

private theorem local_row_1219 : localLineCheck 1219=true := by
  decide +kernel

private theorem local_row_1220 : localLineCheck 1220=true := by
  decide +kernel

private theorem local_row_1221 : localLineCheck 1221=true := by
  decide +kernel

private theorem local_row_1222 : localLineCheck 1222=true := by
  decide +kernel

private theorem local_row_1223 : localLineCheck 1223=true := by
  decide +kernel

private theorem local_row_1224 : localLineCheck 1224=true := by
  decide +kernel

private theorem local_row_1225 : localLineCheck 1225=true := by
  decide +kernel

private theorem local_row_1226 : localLineCheck 1226=true := by
  decide +kernel

private theorem local_row_1227 : localLineCheck 1227=true := by
  decide +kernel

private theorem local_row_1228 : localLineCheck 1228=true := by
  decide +kernel

private theorem local_row_1229 : localLineCheck 1229=true := by
  decide +kernel

private theorem local_row_1230 : localLineCheck 1230=true := by
  decide +kernel

private theorem local_row_1231 : localLineCheck 1231=true := by
  decide +kernel

private theorem local_row_1232 : localLineCheck 1232=true := by
  decide +kernel

private theorem local_row_1233 : localLineCheck 1233=true := by
  decide +kernel

private theorem local_row_1234 : localLineCheck 1234=true := by
  decide +kernel

private theorem local_row_1235 : localLineCheck 1235=true := by
  decide +kernel

private theorem local_row_1236 : localLineCheck 1236=true := by
  decide +kernel

private theorem local_row_1237 : localLineCheck 1237=true := by
  decide +kernel

private theorem local_row_1238 : localLineCheck 1238=true := by
  decide +kernel

private theorem local_row_1239 : localLineCheck 1239=true := by
  decide +kernel

private theorem local_row_1240 : localLineCheck 1240=true := by
  decide +kernel

private theorem local_row_1241 : localLineCheck 1241=true := by
  decide +kernel

private theorem local_row_1242 : localLineCheck 1242=true := by
  decide +kernel

private theorem local_row_1243 : localLineCheck 1243=true := by
  decide +kernel

private theorem local_row_1244 : localLineCheck 1244=true := by
  decide +kernel

private theorem local_row_1245 : localLineCheck 1245=true := by
  decide +kernel

private theorem local_row_1246 : localLineCheck 1246=true := by
  decide +kernel

private theorem local_row_1247 : localLineCheck 1247=true := by
  decide +kernel

theorem local_slice_25 : ∀ i : Nat, 1200≤i → i<1248 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1200+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1200
    · exact local_row_1201
    · exact local_row_1202
    · exact local_row_1203
    · exact local_row_1204
    · exact local_row_1205
    · exact local_row_1206
    · exact local_row_1207
    · exact local_row_1208
    · exact local_row_1209
    · exact local_row_1210
    · exact local_row_1211
    · exact local_row_1212
    · exact local_row_1213
    · exact local_row_1214
    · exact local_row_1215
    · exact local_row_1216
    · exact local_row_1217
    · exact local_row_1218
    · exact local_row_1219
    · exact local_row_1220
    · exact local_row_1221
    · exact local_row_1222
    · exact local_row_1223
    · exact local_row_1224
    · exact local_row_1225
    · exact local_row_1226
    · exact local_row_1227
    · exact local_row_1228
    · exact local_row_1229
    · exact local_row_1230
    · exact local_row_1231
    · exact local_row_1232
    · exact local_row_1233
    · exact local_row_1234
    · exact local_row_1235
    · exact local_row_1236
    · exact local_row_1237
    · exact local_row_1238
    · exact local_row_1239
    · exact local_row_1240
    · exact local_row_1241
    · exact local_row_1242
    · exact local_row_1243
    · exact local_row_1244
    · exact local_row_1245
    · exact local_row_1246
    · exact local_row_1247
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1200 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1200+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_25
end X07AdaptiveZeros.CoupledRank
