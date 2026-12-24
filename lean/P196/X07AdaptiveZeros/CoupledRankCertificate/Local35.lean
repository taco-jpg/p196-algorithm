import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1680 : localLineCheck 1680=true := by
  decide +kernel

private theorem local_row_1681 : localLineCheck 1681=true := by
  decide +kernel

private theorem local_row_1682 : localLineCheck 1682=true := by
  decide +kernel

private theorem local_row_1683 : localLineCheck 1683=true := by
  decide +kernel

private theorem local_row_1684 : localLineCheck 1684=true := by
  decide +kernel

private theorem local_row_1685 : localLineCheck 1685=true := by
  decide +kernel

private theorem local_row_1686 : localLineCheck 1686=true := by
  decide +kernel

private theorem local_row_1687 : localLineCheck 1687=true := by
  decide +kernel

private theorem local_row_1688 : localLineCheck 1688=true := by
  decide +kernel

private theorem local_row_1689 : localLineCheck 1689=true := by
  decide +kernel

private theorem local_row_1690 : localLineCheck 1690=true := by
  decide +kernel

private theorem local_row_1691 : localLineCheck 1691=true := by
  decide +kernel

private theorem local_row_1692 : localLineCheck 1692=true := by
  decide +kernel

private theorem local_row_1693 : localLineCheck 1693=true := by
  decide +kernel

private theorem local_row_1694 : localLineCheck 1694=true := by
  decide +kernel

private theorem local_row_1695 : localLineCheck 1695=true := by
  decide +kernel

private theorem local_row_1696 : localLineCheck 1696=true := by
  decide +kernel

private theorem local_row_1697 : localLineCheck 1697=true := by
  decide +kernel

private theorem local_row_1698 : localLineCheck 1698=true := by
  decide +kernel

private theorem local_row_1699 : localLineCheck 1699=true := by
  decide +kernel

private theorem local_row_1700 : localLineCheck 1700=true := by
  decide +kernel

private theorem local_row_1701 : localLineCheck 1701=true := by
  decide +kernel

private theorem local_row_1702 : localLineCheck 1702=true := by
  decide +kernel

private theorem local_row_1703 : localLineCheck 1703=true := by
  decide +kernel

private theorem local_row_1704 : localLineCheck 1704=true := by
  decide +kernel

private theorem local_row_1705 : localLineCheck 1705=true := by
  decide +kernel

private theorem local_row_1706 : localLineCheck 1706=true := by
  decide +kernel

private theorem local_row_1707 : localLineCheck 1707=true := by
  decide +kernel

private theorem local_row_1708 : localLineCheck 1708=true := by
  decide +kernel

private theorem local_row_1709 : localLineCheck 1709=true := by
  decide +kernel

private theorem local_row_1710 : localLineCheck 1710=true := by
  decide +kernel

private theorem local_row_1711 : localLineCheck 1711=true := by
  decide +kernel

private theorem local_row_1712 : localLineCheck 1712=true := by
  decide +kernel

private theorem local_row_1713 : localLineCheck 1713=true := by
  decide +kernel

private theorem local_row_1714 : localLineCheck 1714=true := by
  decide +kernel

private theorem local_row_1715 : localLineCheck 1715=true := by
  decide +kernel

private theorem local_row_1716 : localLineCheck 1716=true := by
  decide +kernel

private theorem local_row_1717 : localLineCheck 1717=true := by
  decide +kernel

private theorem local_row_1718 : localLineCheck 1718=true := by
  decide +kernel

private theorem local_row_1719 : localLineCheck 1719=true := by
  decide +kernel

private theorem local_row_1720 : localLineCheck 1720=true := by
  decide +kernel

private theorem local_row_1721 : localLineCheck 1721=true := by
  decide +kernel

private theorem local_row_1722 : localLineCheck 1722=true := by
  decide +kernel

private theorem local_row_1723 : localLineCheck 1723=true := by
  decide +kernel

private theorem local_row_1724 : localLineCheck 1724=true := by
  decide +kernel

private theorem local_row_1725 : localLineCheck 1725=true := by
  decide +kernel

private theorem local_row_1726 : localLineCheck 1726=true := by
  decide +kernel

private theorem local_row_1727 : localLineCheck 1727=true := by
  decide +kernel

theorem local_slice_35 : ∀ i : Nat, 1680≤i → i<1728 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (1680+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1680
    · exact local_row_1681
    · exact local_row_1682
    · exact local_row_1683
    · exact local_row_1684
    · exact local_row_1685
    · exact local_row_1686
    · exact local_row_1687
    · exact local_row_1688
    · exact local_row_1689
    · exact local_row_1690
    · exact local_row_1691
    · exact local_row_1692
    · exact local_row_1693
    · exact local_row_1694
    · exact local_row_1695
    · exact local_row_1696
    · exact local_row_1697
    · exact local_row_1698
    · exact local_row_1699
    · exact local_row_1700
    · exact local_row_1701
    · exact local_row_1702
    · exact local_row_1703
    · exact local_row_1704
    · exact local_row_1705
    · exact local_row_1706
    · exact local_row_1707
    · exact local_row_1708
    · exact local_row_1709
    · exact local_row_1710
    · exact local_row_1711
    · exact local_row_1712
    · exact local_row_1713
    · exact local_row_1714
    · exact local_row_1715
    · exact local_row_1716
    · exact local_row_1717
    · exact local_row_1718
    · exact local_row_1719
    · exact local_row_1720
    · exact local_row_1721
    · exact local_row_1722
    · exact local_row_1723
    · exact local_row_1724
    · exact local_row_1725
    · exact local_row_1726
    · exact local_row_1727
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1680 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1680+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_35
end X07AdaptiveZeros.CoupledRank
