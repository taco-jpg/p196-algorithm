import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1248 : localLineCheck 1248=true := by
  decide +kernel

private theorem local_row_1249 : localLineCheck 1249=true := by
  decide +kernel

private theorem local_row_1250 : localLineCheck 1250=true := by
  decide +kernel

private theorem local_row_1251 : localLineCheck 1251=true := by
  decide +kernel

private theorem local_row_1252 : localLineCheck 1252=true := by
  decide +kernel

private theorem local_row_1253 : localLineCheck 1253=true := by
  decide +kernel

private theorem local_row_1254 : localLineCheck 1254=true := by
  decide +kernel

private theorem local_row_1255 : localLineCheck 1255=true := by
  decide +kernel

private theorem local_row_1256 : localLineCheck 1256=true := by
  decide +kernel

private theorem local_row_1257 : localLineCheck 1257=true := by
  decide +kernel

private theorem local_row_1258 : localLineCheck 1258=true := by
  decide +kernel

private theorem local_row_1259 : localLineCheck 1259=true := by
  decide +kernel

private theorem local_row_1260 : localLineCheck 1260=true := by
  decide +kernel

private theorem local_row_1261 : localLineCheck 1261=true := by
  decide +kernel

private theorem local_row_1262 : localLineCheck 1262=true := by
  decide +kernel

private theorem local_row_1263 : localLineCheck 1263=true := by
  decide +kernel

private theorem local_row_1264 : localLineCheck 1264=true := by
  decide +kernel

private theorem local_row_1265 : localLineCheck 1265=true := by
  decide +kernel

private theorem local_row_1266 : localLineCheck 1266=true := by
  decide +kernel

private theorem local_row_1267 : localLineCheck 1267=true := by
  decide +kernel

private theorem local_row_1268 : localLineCheck 1268=true := by
  decide +kernel

private theorem local_row_1269 : localLineCheck 1269=true := by
  decide +kernel

private theorem local_row_1270 : localLineCheck 1270=true := by
  decide +kernel

private theorem local_row_1271 : localLineCheck 1271=true := by
  decide +kernel

private theorem local_row_1272 : localLineCheck 1272=true := by
  decide +kernel

private theorem local_row_1273 : localLineCheck 1273=true := by
  decide +kernel

private theorem local_row_1274 : localLineCheck 1274=true := by
  decide +kernel

private theorem local_row_1275 : localLineCheck 1275=true := by
  decide +kernel

private theorem local_row_1276 : localLineCheck 1276=true := by
  decide +kernel

private theorem local_row_1277 : localLineCheck 1277=true := by
  decide +kernel

private theorem local_row_1278 : localLineCheck 1278=true := by
  decide +kernel

private theorem local_row_1279 : localLineCheck 1279=true := by
  decide +kernel

private theorem local_row_1280 : localLineCheck 1280=true := by
  decide +kernel

private theorem local_row_1281 : localLineCheck 1281=true := by
  decide +kernel

private theorem local_row_1282 : localLineCheck 1282=true := by
  decide +kernel

private theorem local_row_1283 : localLineCheck 1283=true := by
  decide +kernel

private theorem local_row_1284 : localLineCheck 1284=true := by
  decide +kernel

private theorem local_row_1285 : localLineCheck 1285=true := by
  decide +kernel

private theorem local_row_1286 : localLineCheck 1286=true := by
  decide +kernel

private theorem local_row_1287 : localLineCheck 1287=true := by
  decide +kernel

private theorem local_row_1288 : localLineCheck 1288=true := by
  decide +kernel

private theorem local_row_1289 : localLineCheck 1289=true := by
  decide +kernel

private theorem local_row_1290 : localLineCheck 1290=true := by
  decide +kernel

private theorem local_row_1291 : localLineCheck 1291=true := by
  decide +kernel

private theorem local_row_1292 : localLineCheck 1292=true := by
  decide +kernel

private theorem local_row_1293 : localLineCheck 1293=true := by
  decide +kernel

private theorem local_row_1294 : localLineCheck 1294=true := by
  decide +kernel

private theorem local_row_1295 : localLineCheck 1295=true := by
  decide +kernel

theorem local_slice_26 : ∀ i : Nat, 1248≤i → i<1296 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1248+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1248
    · exact local_row_1249
    · exact local_row_1250
    · exact local_row_1251
    · exact local_row_1252
    · exact local_row_1253
    · exact local_row_1254
    · exact local_row_1255
    · exact local_row_1256
    · exact local_row_1257
    · exact local_row_1258
    · exact local_row_1259
    · exact local_row_1260
    · exact local_row_1261
    · exact local_row_1262
    · exact local_row_1263
    · exact local_row_1264
    · exact local_row_1265
    · exact local_row_1266
    · exact local_row_1267
    · exact local_row_1268
    · exact local_row_1269
    · exact local_row_1270
    · exact local_row_1271
    · exact local_row_1272
    · exact local_row_1273
    · exact local_row_1274
    · exact local_row_1275
    · exact local_row_1276
    · exact local_row_1277
    · exact local_row_1278
    · exact local_row_1279
    · exact local_row_1280
    · exact local_row_1281
    · exact local_row_1282
    · exact local_row_1283
    · exact local_row_1284
    · exact local_row_1285
    · exact local_row_1286
    · exact local_row_1287
    · exact local_row_1288
    · exact local_row_1289
    · exact local_row_1290
    · exact local_row_1291
    · exact local_row_1292
    · exact local_row_1293
    · exact local_row_1294
    · exact local_row_1295
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1248 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1248+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_26
end X07AdaptiveZeros.CoupledRank
