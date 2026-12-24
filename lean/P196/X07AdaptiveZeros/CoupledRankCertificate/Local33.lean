import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1584 : localLineCheck 1584=true := by
  decide +kernel

private theorem local_row_1585 : localLineCheck 1585=true := by
  decide +kernel

private theorem local_row_1586 : localLineCheck 1586=true := by
  decide +kernel

private theorem local_row_1587 : localLineCheck 1587=true := by
  decide +kernel

private theorem local_row_1588 : localLineCheck 1588=true := by
  decide +kernel

private theorem local_row_1589 : localLineCheck 1589=true := by
  decide +kernel

private theorem local_row_1590 : localLineCheck 1590=true := by
  decide +kernel

private theorem local_row_1591 : localLineCheck 1591=true := by
  decide +kernel

private theorem local_row_1592 : localLineCheck 1592=true := by
  decide +kernel

private theorem local_row_1593 : localLineCheck 1593=true := by
  decide +kernel

private theorem local_row_1594 : localLineCheck 1594=true := by
  decide +kernel

private theorem local_row_1595 : localLineCheck 1595=true := by
  decide +kernel

private theorem local_row_1596 : localLineCheck 1596=true := by
  decide +kernel

private theorem local_row_1597 : localLineCheck 1597=true := by
  decide +kernel

private theorem local_row_1598 : localLineCheck 1598=true := by
  decide +kernel

private theorem local_row_1599 : localLineCheck 1599=true := by
  decide +kernel

private theorem local_row_1600 : localLineCheck 1600=true := by
  decide +kernel

private theorem local_row_1601 : localLineCheck 1601=true := by
  decide +kernel

private theorem local_row_1602 : localLineCheck 1602=true := by
  decide +kernel

private theorem local_row_1603 : localLineCheck 1603=true := by
  decide +kernel

private theorem local_row_1604 : localLineCheck 1604=true := by
  decide +kernel

private theorem local_row_1605 : localLineCheck 1605=true := by
  decide +kernel

private theorem local_row_1606 : localLineCheck 1606=true := by
  decide +kernel

private theorem local_row_1607 : localLineCheck 1607=true := by
  decide +kernel

private theorem local_row_1608 : localLineCheck 1608=true := by
  decide +kernel

private theorem local_row_1609 : localLineCheck 1609=true := by
  decide +kernel

private theorem local_row_1610 : localLineCheck 1610=true := by
  decide +kernel

private theorem local_row_1611 : localLineCheck 1611=true := by
  decide +kernel

private theorem local_row_1612 : localLineCheck 1612=true := by
  decide +kernel

private theorem local_row_1613 : localLineCheck 1613=true := by
  decide +kernel

private theorem local_row_1614 : localLineCheck 1614=true := by
  decide +kernel

private theorem local_row_1615 : localLineCheck 1615=true := by
  decide +kernel

private theorem local_row_1616 : localLineCheck 1616=true := by
  decide +kernel

private theorem local_row_1617 : localLineCheck 1617=true := by
  decide +kernel

private theorem local_row_1618 : localLineCheck 1618=true := by
  decide +kernel

private theorem local_row_1619 : localLineCheck 1619=true := by
  decide +kernel

private theorem local_row_1620 : localLineCheck 1620=true := by
  decide +kernel

private theorem local_row_1621 : localLineCheck 1621=true := by
  decide +kernel

private theorem local_row_1622 : localLineCheck 1622=true := by
  decide +kernel

private theorem local_row_1623 : localLineCheck 1623=true := by
  decide +kernel

private theorem local_row_1624 : localLineCheck 1624=true := by
  decide +kernel

private theorem local_row_1625 : localLineCheck 1625=true := by
  decide +kernel

private theorem local_row_1626 : localLineCheck 1626=true := by
  decide +kernel

private theorem local_row_1627 : localLineCheck 1627=true := by
  decide +kernel

private theorem local_row_1628 : localLineCheck 1628=true := by
  decide +kernel

private theorem local_row_1629 : localLineCheck 1629=true := by
  decide +kernel

private theorem local_row_1630 : localLineCheck 1630=true := by
  decide +kernel

private theorem local_row_1631 : localLineCheck 1631=true := by
  decide +kernel

theorem local_slice_33 : ∀ i : Nat, 1584≤i → i<1632 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1584+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1584
    · exact local_row_1585
    · exact local_row_1586
    · exact local_row_1587
    · exact local_row_1588
    · exact local_row_1589
    · exact local_row_1590
    · exact local_row_1591
    · exact local_row_1592
    · exact local_row_1593
    · exact local_row_1594
    · exact local_row_1595
    · exact local_row_1596
    · exact local_row_1597
    · exact local_row_1598
    · exact local_row_1599
    · exact local_row_1600
    · exact local_row_1601
    · exact local_row_1602
    · exact local_row_1603
    · exact local_row_1604
    · exact local_row_1605
    · exact local_row_1606
    · exact local_row_1607
    · exact local_row_1608
    · exact local_row_1609
    · exact local_row_1610
    · exact local_row_1611
    · exact local_row_1612
    · exact local_row_1613
    · exact local_row_1614
    · exact local_row_1615
    · exact local_row_1616
    · exact local_row_1617
    · exact local_row_1618
    · exact local_row_1619
    · exact local_row_1620
    · exact local_row_1621
    · exact local_row_1622
    · exact local_row_1623
    · exact local_row_1624
    · exact local_row_1625
    · exact local_row_1626
    · exact local_row_1627
    · exact local_row_1628
    · exact local_row_1629
    · exact local_row_1630
    · exact local_row_1631
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1584 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1584+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_33
end X07AdaptiveZeros.CoupledRank
