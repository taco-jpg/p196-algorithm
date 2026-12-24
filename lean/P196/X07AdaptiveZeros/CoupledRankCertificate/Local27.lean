import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1296 : localLineCheck 1296=true := by
  decide +kernel

private theorem local_row_1297 : localLineCheck 1297=true := by
  decide +kernel

private theorem local_row_1298 : localLineCheck 1298=true := by
  decide +kernel

private theorem local_row_1299 : localLineCheck 1299=true := by
  decide +kernel

private theorem local_row_1300 : localLineCheck 1300=true := by
  decide +kernel

private theorem local_row_1301 : localLineCheck 1301=true := by
  decide +kernel

private theorem local_row_1302 : localLineCheck 1302=true := by
  decide +kernel

private theorem local_row_1303 : localLineCheck 1303=true := by
  decide +kernel

private theorem local_row_1304 : localLineCheck 1304=true := by
  decide +kernel

private theorem local_row_1305 : localLineCheck 1305=true := by
  decide +kernel

private theorem local_row_1306 : localLineCheck 1306=true := by
  decide +kernel

private theorem local_row_1307 : localLineCheck 1307=true := by
  decide +kernel

private theorem local_row_1308 : localLineCheck 1308=true := by
  decide +kernel

private theorem local_row_1309 : localLineCheck 1309=true := by
  decide +kernel

private theorem local_row_1310 : localLineCheck 1310=true := by
  decide +kernel

private theorem local_row_1311 : localLineCheck 1311=true := by
  decide +kernel

private theorem local_row_1312 : localLineCheck 1312=true := by
  decide +kernel

private theorem local_row_1313 : localLineCheck 1313=true := by
  decide +kernel

private theorem local_row_1314 : localLineCheck 1314=true := by
  decide +kernel

private theorem local_row_1315 : localLineCheck 1315=true := by
  decide +kernel

private theorem local_row_1316 : localLineCheck 1316=true := by
  decide +kernel

private theorem local_row_1317 : localLineCheck 1317=true := by
  decide +kernel

private theorem local_row_1318 : localLineCheck 1318=true := by
  decide +kernel

private theorem local_row_1319 : localLineCheck 1319=true := by
  decide +kernel

private theorem local_row_1320 : localLineCheck 1320=true := by
  decide +kernel

private theorem local_row_1321 : localLineCheck 1321=true := by
  decide +kernel

private theorem local_row_1322 : localLineCheck 1322=true := by
  decide +kernel

private theorem local_row_1323 : localLineCheck 1323=true := by
  decide +kernel

private theorem local_row_1324 : localLineCheck 1324=true := by
  decide +kernel

private theorem local_row_1325 : localLineCheck 1325=true := by
  decide +kernel

private theorem local_row_1326 : localLineCheck 1326=true := by
  decide +kernel

private theorem local_row_1327 : localLineCheck 1327=true := by
  decide +kernel

private theorem local_row_1328 : localLineCheck 1328=true := by
  decide +kernel

private theorem local_row_1329 : localLineCheck 1329=true := by
  decide +kernel

private theorem local_row_1330 : localLineCheck 1330=true := by
  decide +kernel

private theorem local_row_1331 : localLineCheck 1331=true := by
  decide +kernel

private theorem local_row_1332 : localLineCheck 1332=true := by
  decide +kernel

private theorem local_row_1333 : localLineCheck 1333=true := by
  decide +kernel

private theorem local_row_1334 : localLineCheck 1334=true := by
  decide +kernel

private theorem local_row_1335 : localLineCheck 1335=true := by
  decide +kernel

private theorem local_row_1336 : localLineCheck 1336=true := by
  decide +kernel

private theorem local_row_1337 : localLineCheck 1337=true := by
  decide +kernel

private theorem local_row_1338 : localLineCheck 1338=true := by
  decide +kernel

private theorem local_row_1339 : localLineCheck 1339=true := by
  decide +kernel

private theorem local_row_1340 : localLineCheck 1340=true := by
  decide +kernel

private theorem local_row_1341 : localLineCheck 1341=true := by
  decide +kernel

private theorem local_row_1342 : localLineCheck 1342=true := by
  decide +kernel

private theorem local_row_1343 : localLineCheck 1343=true := by
  decide +kernel

theorem local_slice_27 : ∀ i : Nat, 1296≤i → i<1344 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1296+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1296
    · exact local_row_1297
    · exact local_row_1298
    · exact local_row_1299
    · exact local_row_1300
    · exact local_row_1301
    · exact local_row_1302
    · exact local_row_1303
    · exact local_row_1304
    · exact local_row_1305
    · exact local_row_1306
    · exact local_row_1307
    · exact local_row_1308
    · exact local_row_1309
    · exact local_row_1310
    · exact local_row_1311
    · exact local_row_1312
    · exact local_row_1313
    · exact local_row_1314
    · exact local_row_1315
    · exact local_row_1316
    · exact local_row_1317
    · exact local_row_1318
    · exact local_row_1319
    · exact local_row_1320
    · exact local_row_1321
    · exact local_row_1322
    · exact local_row_1323
    · exact local_row_1324
    · exact local_row_1325
    · exact local_row_1326
    · exact local_row_1327
    · exact local_row_1328
    · exact local_row_1329
    · exact local_row_1330
    · exact local_row_1331
    · exact local_row_1332
    · exact local_row_1333
    · exact local_row_1334
    · exact local_row_1335
    · exact local_row_1336
    · exact local_row_1337
    · exact local_row_1338
    · exact local_row_1339
    · exact local_row_1340
    · exact local_row_1341
    · exact local_row_1342
    · exact local_row_1343
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1296 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1296+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_27
end X07AdaptiveZeros.CoupledRank
