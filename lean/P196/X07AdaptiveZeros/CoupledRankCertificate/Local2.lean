import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_96 : localLineCheck 96=true := by
  decide +kernel

private theorem local_row_97 : localLineCheck 97=true := by
  decide +kernel

private theorem local_row_98 : localLineCheck 98=true := by
  decide +kernel

private theorem local_row_99 : localLineCheck 99=true := by
  decide +kernel

private theorem local_row_100 : localLineCheck 100=true := by
  decide +kernel

private theorem local_row_101 : localLineCheck 101=true := by
  decide +kernel

private theorem local_row_102 : localLineCheck 102=true := by
  decide +kernel

private theorem local_row_103 : localLineCheck 103=true := by
  decide +kernel

private theorem local_row_104 : localLineCheck 104=true := by
  decide +kernel

private theorem local_row_105 : localLineCheck 105=true := by
  decide +kernel

private theorem local_row_106 : localLineCheck 106=true := by
  decide +kernel

private theorem local_row_107 : localLineCheck 107=true := by
  decide +kernel

private theorem local_row_108 : localLineCheck 108=true := by
  decide +kernel

private theorem local_row_109 : localLineCheck 109=true := by
  decide +kernel

private theorem local_row_110 : localLineCheck 110=true := by
  decide +kernel

private theorem local_row_111 : localLineCheck 111=true := by
  decide +kernel

private theorem local_row_112 : localLineCheck 112=true := by
  decide +kernel

private theorem local_row_113 : localLineCheck 113=true := by
  decide +kernel

private theorem local_row_114 : localLineCheck 114=true := by
  decide +kernel

private theorem local_row_115 : localLineCheck 115=true := by
  decide +kernel

private theorem local_row_116 : localLineCheck 116=true := by
  decide +kernel

private theorem local_row_117 : localLineCheck 117=true := by
  decide +kernel

private theorem local_row_118 : localLineCheck 118=true := by
  decide +kernel

private theorem local_row_119 : localLineCheck 119=true := by
  decide +kernel

private theorem local_row_120 : localLineCheck 120=true := by
  decide +kernel

private theorem local_row_121 : localLineCheck 121=true := by
  decide +kernel

private theorem local_row_122 : localLineCheck 122=true := by
  decide +kernel

private theorem local_row_123 : localLineCheck 123=true := by
  decide +kernel

private theorem local_row_124 : localLineCheck 124=true := by
  decide +kernel

private theorem local_row_125 : localLineCheck 125=true := by
  decide +kernel

private theorem local_row_126 : localLineCheck 126=true := by
  decide +kernel

private theorem local_row_127 : localLineCheck 127=true := by
  decide +kernel

private theorem local_row_128 : localLineCheck 128=true := by
  decide +kernel

private theorem local_row_129 : localLineCheck 129=true := by
  decide +kernel

private theorem local_row_130 : localLineCheck 130=true := by
  decide +kernel

private theorem local_row_131 : localLineCheck 131=true := by
  decide +kernel

private theorem local_row_132 : localLineCheck 132=true := by
  decide +kernel

private theorem local_row_133 : localLineCheck 133=true := by
  decide +kernel

private theorem local_row_134 : localLineCheck 134=true := by
  decide +kernel

private theorem local_row_135 : localLineCheck 135=true := by
  decide +kernel

private theorem local_row_136 : localLineCheck 136=true := by
  decide +kernel

private theorem local_row_137 : localLineCheck 137=true := by
  decide +kernel

private theorem local_row_138 : localLineCheck 138=true := by
  decide +kernel

private theorem local_row_139 : localLineCheck 139=true := by
  decide +kernel

private theorem local_row_140 : localLineCheck 140=true := by
  decide +kernel

private theorem local_row_141 : localLineCheck 141=true := by
  decide +kernel

private theorem local_row_142 : localLineCheck 142=true := by
  decide +kernel

private theorem local_row_143 : localLineCheck 143=true := by
  decide +kernel

theorem local_slice_2 : ∀ i : Nat, 96≤i → i<144 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (96+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_96
    · exact local_row_97
    · exact local_row_98
    · exact local_row_99
    · exact local_row_100
    · exact local_row_101
    · exact local_row_102
    · exact local_row_103
    · exact local_row_104
    · exact local_row_105
    · exact local_row_106
    · exact local_row_107
    · exact local_row_108
    · exact local_row_109
    · exact local_row_110
    · exact local_row_111
    · exact local_row_112
    · exact local_row_113
    · exact local_row_114
    · exact local_row_115
    · exact local_row_116
    · exact local_row_117
    · exact local_row_118
    · exact local_row_119
    · exact local_row_120
    · exact local_row_121
    · exact local_row_122
    · exact local_row_123
    · exact local_row_124
    · exact local_row_125
    · exact local_row_126
    · exact local_row_127
    · exact local_row_128
    · exact local_row_129
    · exact local_row_130
    · exact local_row_131
    · exact local_row_132
    · exact local_row_133
    · exact local_row_134
    · exact local_row_135
    · exact local_row_136
    · exact local_row_137
    · exact local_row_138
    · exact local_row_139
    · exact local_row_140
    · exact local_row_141
    · exact local_row_142
    · exact local_row_143
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    96 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (96+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_2
end X07AdaptiveZeros.CoupledRank
