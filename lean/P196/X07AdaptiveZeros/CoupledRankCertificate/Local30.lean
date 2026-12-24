import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1440 : localLineCheck 1440=true := by
  decide +kernel

private theorem local_row_1441 : localLineCheck 1441=true := by
  decide +kernel

private theorem local_row_1442 : localLineCheck 1442=true := by
  decide +kernel

private theorem local_row_1443 : localLineCheck 1443=true := by
  decide +kernel

private theorem local_row_1444 : localLineCheck 1444=true := by
  decide +kernel

private theorem local_row_1445 : localLineCheck 1445=true := by
  decide +kernel

private theorem local_row_1446 : localLineCheck 1446=true := by
  decide +kernel

private theorem local_row_1447 : localLineCheck 1447=true := by
  decide +kernel

private theorem local_row_1448 : localLineCheck 1448=true := by
  decide +kernel

private theorem local_row_1449 : localLineCheck 1449=true := by
  decide +kernel

private theorem local_row_1450 : localLineCheck 1450=true := by
  decide +kernel

private theorem local_row_1451 : localLineCheck 1451=true := by
  decide +kernel

private theorem local_row_1452 : localLineCheck 1452=true := by
  decide +kernel

private theorem local_row_1453 : localLineCheck 1453=true := by
  decide +kernel

private theorem local_row_1454 : localLineCheck 1454=true := by
  decide +kernel

private theorem local_row_1455 : localLineCheck 1455=true := by
  decide +kernel

private theorem local_row_1456 : localLineCheck 1456=true := by
  decide +kernel

private theorem local_row_1457 : localLineCheck 1457=true := by
  decide +kernel

private theorem local_row_1458 : localLineCheck 1458=true := by
  decide +kernel

private theorem local_row_1459 : localLineCheck 1459=true := by
  decide +kernel

private theorem local_row_1460 : localLineCheck 1460=true := by
  decide +kernel

private theorem local_row_1461 : localLineCheck 1461=true := by
  decide +kernel

private theorem local_row_1462 : localLineCheck 1462=true := by
  decide +kernel

private theorem local_row_1463 : localLineCheck 1463=true := by
  decide +kernel

private theorem local_row_1464 : localLineCheck 1464=true := by
  decide +kernel

private theorem local_row_1465 : localLineCheck 1465=true := by
  decide +kernel

private theorem local_row_1466 : localLineCheck 1466=true := by
  decide +kernel

private theorem local_row_1467 : localLineCheck 1467=true := by
  decide +kernel

private theorem local_row_1468 : localLineCheck 1468=true := by
  decide +kernel

private theorem local_row_1469 : localLineCheck 1469=true := by
  decide +kernel

private theorem local_row_1470 : localLineCheck 1470=true := by
  decide +kernel

private theorem local_row_1471 : localLineCheck 1471=true := by
  decide +kernel

private theorem local_row_1472 : localLineCheck 1472=true := by
  decide +kernel

private theorem local_row_1473 : localLineCheck 1473=true := by
  decide +kernel

private theorem local_row_1474 : localLineCheck 1474=true := by
  decide +kernel

private theorem local_row_1475 : localLineCheck 1475=true := by
  decide +kernel

private theorem local_row_1476 : localLineCheck 1476=true := by
  decide +kernel

private theorem local_row_1477 : localLineCheck 1477=true := by
  decide +kernel

private theorem local_row_1478 : localLineCheck 1478=true := by
  decide +kernel

private theorem local_row_1479 : localLineCheck 1479=true := by
  decide +kernel

private theorem local_row_1480 : localLineCheck 1480=true := by
  decide +kernel

private theorem local_row_1481 : localLineCheck 1481=true := by
  decide +kernel

private theorem local_row_1482 : localLineCheck 1482=true := by
  decide +kernel

private theorem local_row_1483 : localLineCheck 1483=true := by
  decide +kernel

private theorem local_row_1484 : localLineCheck 1484=true := by
  decide +kernel

private theorem local_row_1485 : localLineCheck 1485=true := by
  decide +kernel

private theorem local_row_1486 : localLineCheck 1486=true := by
  decide +kernel

private theorem local_row_1487 : localLineCheck 1487=true := by
  decide +kernel

theorem local_slice_30 : ∀ i : Nat, 1440≤i → i<1488 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1440+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1440
    · exact local_row_1441
    · exact local_row_1442
    · exact local_row_1443
    · exact local_row_1444
    · exact local_row_1445
    · exact local_row_1446
    · exact local_row_1447
    · exact local_row_1448
    · exact local_row_1449
    · exact local_row_1450
    · exact local_row_1451
    · exact local_row_1452
    · exact local_row_1453
    · exact local_row_1454
    · exact local_row_1455
    · exact local_row_1456
    · exact local_row_1457
    · exact local_row_1458
    · exact local_row_1459
    · exact local_row_1460
    · exact local_row_1461
    · exact local_row_1462
    · exact local_row_1463
    · exact local_row_1464
    · exact local_row_1465
    · exact local_row_1466
    · exact local_row_1467
    · exact local_row_1468
    · exact local_row_1469
    · exact local_row_1470
    · exact local_row_1471
    · exact local_row_1472
    · exact local_row_1473
    · exact local_row_1474
    · exact local_row_1475
    · exact local_row_1476
    · exact local_row_1477
    · exact local_row_1478
    · exact local_row_1479
    · exact local_row_1480
    · exact local_row_1481
    · exact local_row_1482
    · exact local_row_1483
    · exact local_row_1484
    · exact local_row_1485
    · exact local_row_1486
    · exact local_row_1487
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1440 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1440+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_30
end X07AdaptiveZeros.CoupledRank
