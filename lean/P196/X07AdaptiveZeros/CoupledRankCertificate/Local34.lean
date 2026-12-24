import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1632 : localLineCheck 1632=true := by
  decide +kernel

private theorem local_row_1633 : localLineCheck 1633=true := by
  decide +kernel

private theorem local_row_1634 : localLineCheck 1634=true := by
  decide +kernel

private theorem local_row_1635 : localLineCheck 1635=true := by
  decide +kernel

private theorem local_row_1636 : localLineCheck 1636=true := by
  decide +kernel

private theorem local_row_1637 : localLineCheck 1637=true := by
  decide +kernel

private theorem local_row_1638 : localLineCheck 1638=true := by
  decide +kernel

private theorem local_row_1639 : localLineCheck 1639=true := by
  decide +kernel

private theorem local_row_1640 : localLineCheck 1640=true := by
  decide +kernel

private theorem local_row_1641 : localLineCheck 1641=true := by
  decide +kernel

private theorem local_row_1642 : localLineCheck 1642=true := by
  decide +kernel

private theorem local_row_1643 : localLineCheck 1643=true := by
  decide +kernel

private theorem local_row_1644 : localLineCheck 1644=true := by
  decide +kernel

private theorem local_row_1645 : localLineCheck 1645=true := by
  decide +kernel

private theorem local_row_1646 : localLineCheck 1646=true := by
  decide +kernel

private theorem local_row_1647 : localLineCheck 1647=true := by
  decide +kernel

private theorem local_row_1648 : localLineCheck 1648=true := by
  decide +kernel

private theorem local_row_1649 : localLineCheck 1649=true := by
  decide +kernel

private theorem local_row_1650 : localLineCheck 1650=true := by
  decide +kernel

private theorem local_row_1651 : localLineCheck 1651=true := by
  decide +kernel

private theorem local_row_1652 : localLineCheck 1652=true := by
  decide +kernel

private theorem local_row_1653 : localLineCheck 1653=true := by
  decide +kernel

private theorem local_row_1654 : localLineCheck 1654=true := by
  decide +kernel

private theorem local_row_1655 : localLineCheck 1655=true := by
  decide +kernel

private theorem local_row_1656 : localLineCheck 1656=true := by
  decide +kernel

private theorem local_row_1657 : localLineCheck 1657=true := by
  decide +kernel

private theorem local_row_1658 : localLineCheck 1658=true := by
  decide +kernel

private theorem local_row_1659 : localLineCheck 1659=true := by
  decide +kernel

private theorem local_row_1660 : localLineCheck 1660=true := by
  decide +kernel

private theorem local_row_1661 : localLineCheck 1661=true := by
  decide +kernel

private theorem local_row_1662 : localLineCheck 1662=true := by
  decide +kernel

private theorem local_row_1663 : localLineCheck 1663=true := by
  decide +kernel

private theorem local_row_1664 : localLineCheck 1664=true := by
  decide +kernel

private theorem local_row_1665 : localLineCheck 1665=true := by
  decide +kernel

private theorem local_row_1666 : localLineCheck 1666=true := by
  decide +kernel

private theorem local_row_1667 : localLineCheck 1667=true := by
  decide +kernel

private theorem local_row_1668 : localLineCheck 1668=true := by
  decide +kernel

private theorem local_row_1669 : localLineCheck 1669=true := by
  decide +kernel

private theorem local_row_1670 : localLineCheck 1670=true := by
  decide +kernel

private theorem local_row_1671 : localLineCheck 1671=true := by
  decide +kernel

private theorem local_row_1672 : localLineCheck 1672=true := by
  decide +kernel

private theorem local_row_1673 : localLineCheck 1673=true := by
  decide +kernel

private theorem local_row_1674 : localLineCheck 1674=true := by
  decide +kernel

private theorem local_row_1675 : localLineCheck 1675=true := by
  decide +kernel

private theorem local_row_1676 : localLineCheck 1676=true := by
  decide +kernel

private theorem local_row_1677 : localLineCheck 1677=true := by
  decide +kernel

private theorem local_row_1678 : localLineCheck 1678=true := by
  decide +kernel

private theorem local_row_1679 : localLineCheck 1679=true := by
  decide +kernel

theorem local_slice_34 : ∀ i : Nat, 1632≤i → i<1680 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1632+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1632
    · exact local_row_1633
    · exact local_row_1634
    · exact local_row_1635
    · exact local_row_1636
    · exact local_row_1637
    · exact local_row_1638
    · exact local_row_1639
    · exact local_row_1640
    · exact local_row_1641
    · exact local_row_1642
    · exact local_row_1643
    · exact local_row_1644
    · exact local_row_1645
    · exact local_row_1646
    · exact local_row_1647
    · exact local_row_1648
    · exact local_row_1649
    · exact local_row_1650
    · exact local_row_1651
    · exact local_row_1652
    · exact local_row_1653
    · exact local_row_1654
    · exact local_row_1655
    · exact local_row_1656
    · exact local_row_1657
    · exact local_row_1658
    · exact local_row_1659
    · exact local_row_1660
    · exact local_row_1661
    · exact local_row_1662
    · exact local_row_1663
    · exact local_row_1664
    · exact local_row_1665
    · exact local_row_1666
    · exact local_row_1667
    · exact local_row_1668
    · exact local_row_1669
    · exact local_row_1670
    · exact local_row_1671
    · exact local_row_1672
    · exact local_row_1673
    · exact local_row_1674
    · exact local_row_1675
    · exact local_row_1676
    · exact local_row_1677
    · exact local_row_1678
    · exact local_row_1679
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1632 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1632+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_34
end X07AdaptiveZeros.CoupledRank
