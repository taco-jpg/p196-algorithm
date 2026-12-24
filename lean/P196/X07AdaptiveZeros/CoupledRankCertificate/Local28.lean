import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1344 : localLineCheck 1344=true := by
  decide +kernel

private theorem local_row_1345 : localLineCheck 1345=true := by
  decide +kernel

private theorem local_row_1346 : localLineCheck 1346=true := by
  decide +kernel

private theorem local_row_1347 : localLineCheck 1347=true := by
  decide +kernel

private theorem local_row_1348 : localLineCheck 1348=true := by
  decide +kernel

private theorem local_row_1349 : localLineCheck 1349=true := by
  decide +kernel

private theorem local_row_1350 : localLineCheck 1350=true := by
  decide +kernel

private theorem local_row_1351 : localLineCheck 1351=true := by
  decide +kernel

private theorem local_row_1352 : localLineCheck 1352=true := by
  decide +kernel

private theorem local_row_1353 : localLineCheck 1353=true := by
  decide +kernel

private theorem local_row_1354 : localLineCheck 1354=true := by
  decide +kernel

private theorem local_row_1355 : localLineCheck 1355=true := by
  decide +kernel

private theorem local_row_1356 : localLineCheck 1356=true := by
  decide +kernel

private theorem local_row_1357 : localLineCheck 1357=true := by
  decide +kernel

private theorem local_row_1358 : localLineCheck 1358=true := by
  decide +kernel

private theorem local_row_1359 : localLineCheck 1359=true := by
  decide +kernel

private theorem local_row_1360 : localLineCheck 1360=true := by
  decide +kernel

private theorem local_row_1361 : localLineCheck 1361=true := by
  decide +kernel

private theorem local_row_1362 : localLineCheck 1362=true := by
  decide +kernel

private theorem local_row_1363 : localLineCheck 1363=true := by
  decide +kernel

private theorem local_row_1364 : localLineCheck 1364=true := by
  decide +kernel

private theorem local_row_1365 : localLineCheck 1365=true := by
  decide +kernel

private theorem local_row_1366 : localLineCheck 1366=true := by
  decide +kernel

private theorem local_row_1367 : localLineCheck 1367=true := by
  decide +kernel

private theorem local_row_1368 : localLineCheck 1368=true := by
  decide +kernel

private theorem local_row_1369 : localLineCheck 1369=true := by
  decide +kernel

private theorem local_row_1370 : localLineCheck 1370=true := by
  decide +kernel

private theorem local_row_1371 : localLineCheck 1371=true := by
  decide +kernel

private theorem local_row_1372 : localLineCheck 1372=true := by
  decide +kernel

private theorem local_row_1373 : localLineCheck 1373=true := by
  decide +kernel

private theorem local_row_1374 : localLineCheck 1374=true := by
  decide +kernel

private theorem local_row_1375 : localLineCheck 1375=true := by
  decide +kernel

private theorem local_row_1376 : localLineCheck 1376=true := by
  decide +kernel

private theorem local_row_1377 : localLineCheck 1377=true := by
  decide +kernel

private theorem local_row_1378 : localLineCheck 1378=true := by
  decide +kernel

private theorem local_row_1379 : localLineCheck 1379=true := by
  decide +kernel

private theorem local_row_1380 : localLineCheck 1380=true := by
  decide +kernel

private theorem local_row_1381 : localLineCheck 1381=true := by
  decide +kernel

private theorem local_row_1382 : localLineCheck 1382=true := by
  decide +kernel

private theorem local_row_1383 : localLineCheck 1383=true := by
  decide +kernel

private theorem local_row_1384 : localLineCheck 1384=true := by
  decide +kernel

private theorem local_row_1385 : localLineCheck 1385=true := by
  decide +kernel

private theorem local_row_1386 : localLineCheck 1386=true := by
  decide +kernel

private theorem local_row_1387 : localLineCheck 1387=true := by
  decide +kernel

private theorem local_row_1388 : localLineCheck 1388=true := by
  decide +kernel

private theorem local_row_1389 : localLineCheck 1389=true := by
  decide +kernel

private theorem local_row_1390 : localLineCheck 1390=true := by
  decide +kernel

private theorem local_row_1391 : localLineCheck 1391=true := by
  decide +kernel

theorem local_slice_28 : ∀ i : Nat, 1344≤i → i<1392 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1344+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1344
    · exact local_row_1345
    · exact local_row_1346
    · exact local_row_1347
    · exact local_row_1348
    · exact local_row_1349
    · exact local_row_1350
    · exact local_row_1351
    · exact local_row_1352
    · exact local_row_1353
    · exact local_row_1354
    · exact local_row_1355
    · exact local_row_1356
    · exact local_row_1357
    · exact local_row_1358
    · exact local_row_1359
    · exact local_row_1360
    · exact local_row_1361
    · exact local_row_1362
    · exact local_row_1363
    · exact local_row_1364
    · exact local_row_1365
    · exact local_row_1366
    · exact local_row_1367
    · exact local_row_1368
    · exact local_row_1369
    · exact local_row_1370
    · exact local_row_1371
    · exact local_row_1372
    · exact local_row_1373
    · exact local_row_1374
    · exact local_row_1375
    · exact local_row_1376
    · exact local_row_1377
    · exact local_row_1378
    · exact local_row_1379
    · exact local_row_1380
    · exact local_row_1381
    · exact local_row_1382
    · exact local_row_1383
    · exact local_row_1384
    · exact local_row_1385
    · exact local_row_1386
    · exact local_row_1387
    · exact local_row_1388
    · exact local_row_1389
    · exact local_row_1390
    · exact local_row_1391
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1344 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1344+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_28
end X07AdaptiveZeros.CoupledRank
