import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1392 : localLineCheck 1392=true := by
  decide +kernel

private theorem local_row_1393 : localLineCheck 1393=true := by
  decide +kernel

private theorem local_row_1394 : localLineCheck 1394=true := by
  decide +kernel

private theorem local_row_1395 : localLineCheck 1395=true := by
  decide +kernel

private theorem local_row_1396 : localLineCheck 1396=true := by
  decide +kernel

private theorem local_row_1397 : localLineCheck 1397=true := by
  decide +kernel

private theorem local_row_1398 : localLineCheck 1398=true := by
  decide +kernel

private theorem local_row_1399 : localLineCheck 1399=true := by
  decide +kernel

private theorem local_row_1400 : localLineCheck 1400=true := by
  decide +kernel

private theorem local_row_1401 : localLineCheck 1401=true := by
  decide +kernel

private theorem local_row_1402 : localLineCheck 1402=true := by
  decide +kernel

private theorem local_row_1403 : localLineCheck 1403=true := by
  decide +kernel

private theorem local_row_1404 : localLineCheck 1404=true := by
  decide +kernel

private theorem local_row_1405 : localLineCheck 1405=true := by
  decide +kernel

private theorem local_row_1406 : localLineCheck 1406=true := by
  decide +kernel

private theorem local_row_1407 : localLineCheck 1407=true := by
  decide +kernel

private theorem local_row_1408 : localLineCheck 1408=true := by
  decide +kernel

private theorem local_row_1409 : localLineCheck 1409=true := by
  decide +kernel

private theorem local_row_1410 : localLineCheck 1410=true := by
  decide +kernel

private theorem local_row_1411 : localLineCheck 1411=true := by
  decide +kernel

private theorem local_row_1412 : localLineCheck 1412=true := by
  decide +kernel

private theorem local_row_1413 : localLineCheck 1413=true := by
  decide +kernel

private theorem local_row_1414 : localLineCheck 1414=true := by
  decide +kernel

private theorem local_row_1415 : localLineCheck 1415=true := by
  decide +kernel

private theorem local_row_1416 : localLineCheck 1416=true := by
  decide +kernel

private theorem local_row_1417 : localLineCheck 1417=true := by
  decide +kernel

private theorem local_row_1418 : localLineCheck 1418=true := by
  decide +kernel

private theorem local_row_1419 : localLineCheck 1419=true := by
  decide +kernel

private theorem local_row_1420 : localLineCheck 1420=true := by
  decide +kernel

private theorem local_row_1421 : localLineCheck 1421=true := by
  decide +kernel

private theorem local_row_1422 : localLineCheck 1422=true := by
  decide +kernel

private theorem local_row_1423 : localLineCheck 1423=true := by
  decide +kernel

private theorem local_row_1424 : localLineCheck 1424=true := by
  decide +kernel

private theorem local_row_1425 : localLineCheck 1425=true := by
  decide +kernel

private theorem local_row_1426 : localLineCheck 1426=true := by
  decide +kernel

private theorem local_row_1427 : localLineCheck 1427=true := by
  decide +kernel

private theorem local_row_1428 : localLineCheck 1428=true := by
  decide +kernel

private theorem local_row_1429 : localLineCheck 1429=true := by
  decide +kernel

private theorem local_row_1430 : localLineCheck 1430=true := by
  decide +kernel

private theorem local_row_1431 : localLineCheck 1431=true := by
  decide +kernel

private theorem local_row_1432 : localLineCheck 1432=true := by
  decide +kernel

private theorem local_row_1433 : localLineCheck 1433=true := by
  decide +kernel

private theorem local_row_1434 : localLineCheck 1434=true := by
  decide +kernel

private theorem local_row_1435 : localLineCheck 1435=true := by
  decide +kernel

private theorem local_row_1436 : localLineCheck 1436=true := by
  decide +kernel

private theorem local_row_1437 : localLineCheck 1437=true := by
  decide +kernel

private theorem local_row_1438 : localLineCheck 1438=true := by
  decide +kernel

private theorem local_row_1439 : localLineCheck 1439=true := by
  decide +kernel

theorem local_slice_29 : ∀ i : Nat, 1392≤i → i<1440 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1392+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1392
    · exact local_row_1393
    · exact local_row_1394
    · exact local_row_1395
    · exact local_row_1396
    · exact local_row_1397
    · exact local_row_1398
    · exact local_row_1399
    · exact local_row_1400
    · exact local_row_1401
    · exact local_row_1402
    · exact local_row_1403
    · exact local_row_1404
    · exact local_row_1405
    · exact local_row_1406
    · exact local_row_1407
    · exact local_row_1408
    · exact local_row_1409
    · exact local_row_1410
    · exact local_row_1411
    · exact local_row_1412
    · exact local_row_1413
    · exact local_row_1414
    · exact local_row_1415
    · exact local_row_1416
    · exact local_row_1417
    · exact local_row_1418
    · exact local_row_1419
    · exact local_row_1420
    · exact local_row_1421
    · exact local_row_1422
    · exact local_row_1423
    · exact local_row_1424
    · exact local_row_1425
    · exact local_row_1426
    · exact local_row_1427
    · exact local_row_1428
    · exact local_row_1429
    · exact local_row_1430
    · exact local_row_1431
    · exact local_row_1432
    · exact local_row_1433
    · exact local_row_1434
    · exact local_row_1435
    · exact local_row_1436
    · exact local_row_1437
    · exact local_row_1438
    · exact local_row_1439
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1392 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1392+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_29
end X07AdaptiveZeros.CoupledRank
