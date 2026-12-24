import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_48 : localLineCheck 48=true := by
  decide +kernel

private theorem local_row_49 : localLineCheck 49=true := by
  decide +kernel

private theorem local_row_50 : localLineCheck 50=true := by
  decide +kernel

private theorem local_row_51 : localLineCheck 51=true := by
  decide +kernel

private theorem local_row_52 : localLineCheck 52=true := by
  decide +kernel

private theorem local_row_53 : localLineCheck 53=true := by
  decide +kernel

private theorem local_row_54 : localLineCheck 54=true := by
  decide +kernel

private theorem local_row_55 : localLineCheck 55=true := by
  decide +kernel

private theorem local_row_56 : localLineCheck 56=true := by
  decide +kernel

private theorem local_row_57 : localLineCheck 57=true := by
  decide +kernel

private theorem local_row_58 : localLineCheck 58=true := by
  decide +kernel

private theorem local_row_59 : localLineCheck 59=true := by
  decide +kernel

private theorem local_row_60 : localLineCheck 60=true := by
  decide +kernel

private theorem local_row_61 : localLineCheck 61=true := by
  decide +kernel

private theorem local_row_62 : localLineCheck 62=true := by
  decide +kernel

private theorem local_row_63 : localLineCheck 63=true := by
  decide +kernel

private theorem local_row_64 : localLineCheck 64=true := by
  decide +kernel

private theorem local_row_65 : localLineCheck 65=true := by
  decide +kernel

private theorem local_row_66 : localLineCheck 66=true := by
  decide +kernel

private theorem local_row_67 : localLineCheck 67=true := by
  decide +kernel

private theorem local_row_68 : localLineCheck 68=true := by
  decide +kernel

private theorem local_row_69 : localLineCheck 69=true := by
  decide +kernel

private theorem local_row_70 : localLineCheck 70=true := by
  decide +kernel

private theorem local_row_71 : localLineCheck 71=true := by
  decide +kernel

private theorem local_row_72 : localLineCheck 72=true := by
  decide +kernel

private theorem local_row_73 : localLineCheck 73=true := by
  decide +kernel

private theorem local_row_74 : localLineCheck 74=true := by
  decide +kernel

private theorem local_row_75 : localLineCheck 75=true := by
  decide +kernel

private theorem local_row_76 : localLineCheck 76=true := by
  decide +kernel

private theorem local_row_77 : localLineCheck 77=true := by
  decide +kernel

private theorem local_row_78 : localLineCheck 78=true := by
  decide +kernel

private theorem local_row_79 : localLineCheck 79=true := by
  decide +kernel

private theorem local_row_80 : localLineCheck 80=true := by
  decide +kernel

private theorem local_row_81 : localLineCheck 81=true := by
  decide +kernel

private theorem local_row_82 : localLineCheck 82=true := by
  decide +kernel

private theorem local_row_83 : localLineCheck 83=true := by
  decide +kernel

private theorem local_row_84 : localLineCheck 84=true := by
  decide +kernel

private theorem local_row_85 : localLineCheck 85=true := by
  decide +kernel

private theorem local_row_86 : localLineCheck 86=true := by
  decide +kernel

private theorem local_row_87 : localLineCheck 87=true := by
  decide +kernel

private theorem local_row_88 : localLineCheck 88=true := by
  decide +kernel

private theorem local_row_89 : localLineCheck 89=true := by
  decide +kernel

private theorem local_row_90 : localLineCheck 90=true := by
  decide +kernel

private theorem local_row_91 : localLineCheck 91=true := by
  decide +kernel

private theorem local_row_92 : localLineCheck 92=true := by
  decide +kernel

private theorem local_row_93 : localLineCheck 93=true := by
  decide +kernel

private theorem local_row_94 : localLineCheck 94=true := by
  decide +kernel

private theorem local_row_95 : localLineCheck 95=true := by
  decide +kernel

theorem local_slice_1 : ∀ i : Nat, 48≤i → i<96 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (48+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_48
    · exact local_row_49
    · exact local_row_50
    · exact local_row_51
    · exact local_row_52
    · exact local_row_53
    · exact local_row_54
    · exact local_row_55
    · exact local_row_56
    · exact local_row_57
    · exact local_row_58
    · exact local_row_59
    · exact local_row_60
    · exact local_row_61
    · exact local_row_62
    · exact local_row_63
    · exact local_row_64
    · exact local_row_65
    · exact local_row_66
    · exact local_row_67
    · exact local_row_68
    · exact local_row_69
    · exact local_row_70
    · exact local_row_71
    · exact local_row_72
    · exact local_row_73
    · exact local_row_74
    · exact local_row_75
    · exact local_row_76
    · exact local_row_77
    · exact local_row_78
    · exact local_row_79
    · exact local_row_80
    · exact local_row_81
    · exact local_row_82
    · exact local_row_83
    · exact local_row_84
    · exact local_row_85
    · exact local_row_86
    · exact local_row_87
    · exact local_row_88
    · exact local_row_89
    · exact local_row_90
    · exact local_row_91
    · exact local_row_92
    · exact local_row_93
    · exact local_row_94
    · exact local_row_95
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    48 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (48+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_1
end X07AdaptiveZeros.CoupledRank
