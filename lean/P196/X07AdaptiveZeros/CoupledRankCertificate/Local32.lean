import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1536 : localLineCheck 1536=true := by
  decide +kernel

private theorem local_row_1537 : localLineCheck 1537=true := by
  decide +kernel

private theorem local_row_1538 : localLineCheck 1538=true := by
  decide +kernel

private theorem local_row_1539 : localLineCheck 1539=true := by
  decide +kernel

private theorem local_row_1540 : localLineCheck 1540=true := by
  decide +kernel

private theorem local_row_1541 : localLineCheck 1541=true := by
  decide +kernel

private theorem local_row_1542 : localLineCheck 1542=true := by
  decide +kernel

private theorem local_row_1543 : localLineCheck 1543=true := by
  decide +kernel

private theorem local_row_1544 : localLineCheck 1544=true := by
  decide +kernel

private theorem local_row_1545 : localLineCheck 1545=true := by
  decide +kernel

private theorem local_row_1546 : localLineCheck 1546=true := by
  decide +kernel

private theorem local_row_1547 : localLineCheck 1547=true := by
  decide +kernel

private theorem local_row_1548 : localLineCheck 1548=true := by
  decide +kernel

private theorem local_row_1549 : localLineCheck 1549=true := by
  decide +kernel

private theorem local_row_1550 : localLineCheck 1550=true := by
  decide +kernel

private theorem local_row_1551 : localLineCheck 1551=true := by
  decide +kernel

private theorem local_row_1552 : localLineCheck 1552=true := by
  decide +kernel

private theorem local_row_1553 : localLineCheck 1553=true := by
  decide +kernel

private theorem local_row_1554 : localLineCheck 1554=true := by
  decide +kernel

private theorem local_row_1555 : localLineCheck 1555=true := by
  decide +kernel

private theorem local_row_1556 : localLineCheck 1556=true := by
  decide +kernel

private theorem local_row_1557 : localLineCheck 1557=true := by
  decide +kernel

private theorem local_row_1558 : localLineCheck 1558=true := by
  decide +kernel

private theorem local_row_1559 : localLineCheck 1559=true := by
  decide +kernel

private theorem local_row_1560 : localLineCheck 1560=true := by
  decide +kernel

private theorem local_row_1561 : localLineCheck 1561=true := by
  decide +kernel

private theorem local_row_1562 : localLineCheck 1562=true := by
  decide +kernel

private theorem local_row_1563 : localLineCheck 1563=true := by
  decide +kernel

private theorem local_row_1564 : localLineCheck 1564=true := by
  decide +kernel

private theorem local_row_1565 : localLineCheck 1565=true := by
  decide +kernel

private theorem local_row_1566 : localLineCheck 1566=true := by
  decide +kernel

private theorem local_row_1567 : localLineCheck 1567=true := by
  decide +kernel

private theorem local_row_1568 : localLineCheck 1568=true := by
  decide +kernel

private theorem local_row_1569 : localLineCheck 1569=true := by
  decide +kernel

private theorem local_row_1570 : localLineCheck 1570=true := by
  decide +kernel

private theorem local_row_1571 : localLineCheck 1571=true := by
  decide +kernel

private theorem local_row_1572 : localLineCheck 1572=true := by
  decide +kernel

private theorem local_row_1573 : localLineCheck 1573=true := by
  decide +kernel

private theorem local_row_1574 : localLineCheck 1574=true := by
  decide +kernel

private theorem local_row_1575 : localLineCheck 1575=true := by
  decide +kernel

private theorem local_row_1576 : localLineCheck 1576=true := by
  decide +kernel

private theorem local_row_1577 : localLineCheck 1577=true := by
  decide +kernel

private theorem local_row_1578 : localLineCheck 1578=true := by
  decide +kernel

private theorem local_row_1579 : localLineCheck 1579=true := by
  decide +kernel

private theorem local_row_1580 : localLineCheck 1580=true := by
  decide +kernel

private theorem local_row_1581 : localLineCheck 1581=true := by
  decide +kernel

private theorem local_row_1582 : localLineCheck 1582=true := by
  decide +kernel

private theorem local_row_1583 : localLineCheck 1583=true := by
  decide +kernel

theorem local_slice_32 : ∀ i : Nat, 1536≤i → i<1584 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1536+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1536
    · exact local_row_1537
    · exact local_row_1538
    · exact local_row_1539
    · exact local_row_1540
    · exact local_row_1541
    · exact local_row_1542
    · exact local_row_1543
    · exact local_row_1544
    · exact local_row_1545
    · exact local_row_1546
    · exact local_row_1547
    · exact local_row_1548
    · exact local_row_1549
    · exact local_row_1550
    · exact local_row_1551
    · exact local_row_1552
    · exact local_row_1553
    · exact local_row_1554
    · exact local_row_1555
    · exact local_row_1556
    · exact local_row_1557
    · exact local_row_1558
    · exact local_row_1559
    · exact local_row_1560
    · exact local_row_1561
    · exact local_row_1562
    · exact local_row_1563
    · exact local_row_1564
    · exact local_row_1565
    · exact local_row_1566
    · exact local_row_1567
    · exact local_row_1568
    · exact local_row_1569
    · exact local_row_1570
    · exact local_row_1571
    · exact local_row_1572
    · exact local_row_1573
    · exact local_row_1574
    · exact local_row_1575
    · exact local_row_1576
    · exact local_row_1577
    · exact local_row_1578
    · exact local_row_1579
    · exact local_row_1580
    · exact local_row_1581
    · exact local_row_1582
    · exact local_row_1583
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1536 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1536+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_32
end X07AdaptiveZeros.CoupledRank
