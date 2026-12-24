import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1488 : localLineCheck 1488=true := by
  decide +kernel

private theorem local_row_1489 : localLineCheck 1489=true := by
  decide +kernel

private theorem local_row_1490 : localLineCheck 1490=true := by
  decide +kernel

private theorem local_row_1491 : localLineCheck 1491=true := by
  decide +kernel

private theorem local_row_1492 : localLineCheck 1492=true := by
  decide +kernel

private theorem local_row_1493 : localLineCheck 1493=true := by
  decide +kernel

private theorem local_row_1494 : localLineCheck 1494=true := by
  decide +kernel

private theorem local_row_1495 : localLineCheck 1495=true := by
  decide +kernel

private theorem local_row_1496 : localLineCheck 1496=true := by
  decide +kernel

private theorem local_row_1497 : localLineCheck 1497=true := by
  decide +kernel

private theorem local_row_1498 : localLineCheck 1498=true := by
  decide +kernel

private theorem local_row_1499 : localLineCheck 1499=true := by
  decide +kernel

private theorem local_row_1500 : localLineCheck 1500=true := by
  decide +kernel

private theorem local_row_1501 : localLineCheck 1501=true := by
  decide +kernel

private theorem local_row_1502 : localLineCheck 1502=true := by
  decide +kernel

private theorem local_row_1503 : localLineCheck 1503=true := by
  decide +kernel

private theorem local_row_1504 : localLineCheck 1504=true := by
  decide +kernel

private theorem local_row_1505 : localLineCheck 1505=true := by
  decide +kernel

private theorem local_row_1506 : localLineCheck 1506=true := by
  decide +kernel

private theorem local_row_1507 : localLineCheck 1507=true := by
  decide +kernel

private theorem local_row_1508 : localLineCheck 1508=true := by
  decide +kernel

private theorem local_row_1509 : localLineCheck 1509=true := by
  decide +kernel

private theorem local_row_1510 : localLineCheck 1510=true := by
  decide +kernel

private theorem local_row_1511 : localLineCheck 1511=true := by
  decide +kernel

private theorem local_row_1512 : localLineCheck 1512=true := by
  decide +kernel

private theorem local_row_1513 : localLineCheck 1513=true := by
  decide +kernel

private theorem local_row_1514 : localLineCheck 1514=true := by
  decide +kernel

private theorem local_row_1515 : localLineCheck 1515=true := by
  decide +kernel

private theorem local_row_1516 : localLineCheck 1516=true := by
  decide +kernel

private theorem local_row_1517 : localLineCheck 1517=true := by
  decide +kernel

private theorem local_row_1518 : localLineCheck 1518=true := by
  decide +kernel

private theorem local_row_1519 : localLineCheck 1519=true := by
  decide +kernel

private theorem local_row_1520 : localLineCheck 1520=true := by
  decide +kernel

private theorem local_row_1521 : localLineCheck 1521=true := by
  decide +kernel

private theorem local_row_1522 : localLineCheck 1522=true := by
  decide +kernel

private theorem local_row_1523 : localLineCheck 1523=true := by
  decide +kernel

private theorem local_row_1524 : localLineCheck 1524=true := by
  decide +kernel

private theorem local_row_1525 : localLineCheck 1525=true := by
  decide +kernel

private theorem local_row_1526 : localLineCheck 1526=true := by
  decide +kernel

private theorem local_row_1527 : localLineCheck 1527=true := by
  decide +kernel

private theorem local_row_1528 : localLineCheck 1528=true := by
  decide +kernel

private theorem local_row_1529 : localLineCheck 1529=true := by
  decide +kernel

private theorem local_row_1530 : localLineCheck 1530=true := by
  decide +kernel

private theorem local_row_1531 : localLineCheck 1531=true := by
  decide +kernel

private theorem local_row_1532 : localLineCheck 1532=true := by
  decide +kernel

private theorem local_row_1533 : localLineCheck 1533=true := by
  decide +kernel

private theorem local_row_1534 : localLineCheck 1534=true := by
  decide +kernel

private theorem local_row_1535 : localLineCheck 1535=true := by
  decide +kernel

theorem local_slice_31 : ∀ i : Nat, 1488≤i → i<1536 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1488+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1488
    · exact local_row_1489
    · exact local_row_1490
    · exact local_row_1491
    · exact local_row_1492
    · exact local_row_1493
    · exact local_row_1494
    · exact local_row_1495
    · exact local_row_1496
    · exact local_row_1497
    · exact local_row_1498
    · exact local_row_1499
    · exact local_row_1500
    · exact local_row_1501
    · exact local_row_1502
    · exact local_row_1503
    · exact local_row_1504
    · exact local_row_1505
    · exact local_row_1506
    · exact local_row_1507
    · exact local_row_1508
    · exact local_row_1509
    · exact local_row_1510
    · exact local_row_1511
    · exact local_row_1512
    · exact local_row_1513
    · exact local_row_1514
    · exact local_row_1515
    · exact local_row_1516
    · exact local_row_1517
    · exact local_row_1518
    · exact local_row_1519
    · exact local_row_1520
    · exact local_row_1521
    · exact local_row_1522
    · exact local_row_1523
    · exact local_row_1524
    · exact local_row_1525
    · exact local_row_1526
    · exact local_row_1527
    · exact local_row_1528
    · exact local_row_1529
    · exact local_row_1530
    · exact local_row_1531
    · exact local_row_1532
    · exact local_row_1533
    · exact local_row_1534
    · exact local_row_1535
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1488 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1488+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_31
end X07AdaptiveZeros.CoupledRank
