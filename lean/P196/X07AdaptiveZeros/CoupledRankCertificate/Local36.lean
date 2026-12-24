import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_1728 : localLineCheck 1728=true := by
  decide +kernel

private theorem local_row_1729 : localLineCheck 1729=true := by
  decide +kernel

private theorem local_row_1730 : localLineCheck 1730=true := by
  decide +kernel

private theorem local_row_1731 : localLineCheck 1731=true := by
  decide +kernel

private theorem local_row_1732 : localLineCheck 1732=true := by
  decide +kernel

private theorem local_row_1733 : localLineCheck 1733=true := by
  decide +kernel

private theorem local_row_1734 : localLineCheck 1734=true := by
  decide +kernel

private theorem local_row_1735 : localLineCheck 1735=true := by
  decide +kernel

private theorem local_row_1736 : localLineCheck 1736=true := by
  decide +kernel

private theorem local_row_1737 : localLineCheck 1737=true := by
  decide +kernel

private theorem local_row_1738 : localLineCheck 1738=true := by
  decide +kernel

private theorem local_row_1739 : localLineCheck 1739=true := by
  decide +kernel

private theorem local_row_1740 : localLineCheck 1740=true := by
  decide +kernel

private theorem local_row_1741 : localLineCheck 1741=true := by
  decide +kernel

private theorem local_row_1742 : localLineCheck 1742=true := by
  decide +kernel

private theorem local_row_1743 : localLineCheck 1743=true := by
  decide +kernel

private theorem local_row_1744 : localLineCheck 1744=true := by
  decide +kernel

private theorem local_row_1745 : localLineCheck 1745=true := by
  decide +kernel

private theorem local_row_1746 : localLineCheck 1746=true := by
  decide +kernel

private theorem local_row_1747 : localLineCheck 1747=true := by
  decide +kernel

private theorem local_row_1748 : localLineCheck 1748=true := by
  decide +kernel

private theorem local_row_1749 : localLineCheck 1749=true := by
  decide +kernel

private theorem local_row_1750 : localLineCheck 1750=true := by
  decide +kernel

private theorem local_row_1751 : localLineCheck 1751=true := by
  decide +kernel

private theorem local_row_1752 : localLineCheck 1752=true := by
  decide +kernel

private theorem local_row_1753 : localLineCheck 1753=true := by
  decide +kernel

private theorem local_row_1754 : localLineCheck 1754=true := by
  decide +kernel

private theorem local_row_1755 : localLineCheck 1755=true := by
  decide +kernel

private theorem local_row_1756 : localLineCheck 1756=true := by
  decide +kernel

private theorem local_row_1757 : localLineCheck 1757=true := by
  decide +kernel

private theorem local_row_1758 : localLineCheck 1758=true := by
  decide +kernel

private theorem local_row_1759 : localLineCheck 1759=true := by
  decide +kernel

private theorem local_row_1760 : localLineCheck 1760=true := by
  decide +kernel

theorem local_slice_36 : ∀ i : Nat, 1728≤i → i<1761 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 33, localLineCheck (1728+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_1728
    · exact local_row_1729
    · exact local_row_1730
    · exact local_row_1731
    · exact local_row_1732
    · exact local_row_1733
    · exact local_row_1734
    · exact local_row_1735
    · exact local_row_1736
    · exact local_row_1737
    · exact local_row_1738
    · exact local_row_1739
    · exact local_row_1740
    · exact local_row_1741
    · exact local_row_1742
    · exact local_row_1743
    · exact local_row_1744
    · exact local_row_1745
    · exact local_row_1746
    · exact local_row_1747
    · exact local_row_1748
    · exact local_row_1749
    · exact local_row_1750
    · exact local_row_1751
    · exact local_row_1752
    · exact local_row_1753
    · exact local_row_1754
    · exact local_row_1755
    · exact local_row_1756
    · exact local_row_1757
    · exact local_row_1758
    · exact local_row_1759
    · exact local_row_1760
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    1728 33 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (1728+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_36
end X07AdaptiveZeros.CoupledRank
