import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_144 : localLineCheck 144=true := by
  decide +kernel

private theorem local_row_145 : localLineCheck 145=true := by
  decide +kernel

private theorem local_row_146 : localLineCheck 146=true := by
  decide +kernel

private theorem local_row_147 : localLineCheck 147=true := by
  decide +kernel

private theorem local_row_148 : localLineCheck 148=true := by
  decide +kernel

private theorem local_row_149 : localLineCheck 149=true := by
  decide +kernel

private theorem local_row_150 : localLineCheck 150=true := by
  decide +kernel

private theorem local_row_151 : localLineCheck 151=true := by
  decide +kernel

private theorem local_row_152 : localLineCheck 152=true := by
  decide +kernel

private theorem local_row_153 : localLineCheck 153=true := by
  decide +kernel

private theorem local_row_154 : localLineCheck 154=true := by
  decide +kernel

private theorem local_row_155 : localLineCheck 155=true := by
  decide +kernel

private theorem local_row_156 : localLineCheck 156=true := by
  decide +kernel

private theorem local_row_157 : localLineCheck 157=true := by
  decide +kernel

private theorem local_row_158 : localLineCheck 158=true := by
  decide +kernel

private theorem local_row_159 : localLineCheck 159=true := by
  decide +kernel

private theorem local_row_160 : localLineCheck 160=true := by
  decide +kernel

private theorem local_row_161 : localLineCheck 161=true := by
  decide +kernel

private theorem local_row_162 : localLineCheck 162=true := by
  decide +kernel

private theorem local_row_163 : localLineCheck 163=true := by
  decide +kernel

private theorem local_row_164 : localLineCheck 164=true := by
  decide +kernel

private theorem local_row_165 : localLineCheck 165=true := by
  decide +kernel

private theorem local_row_166 : localLineCheck 166=true := by
  decide +kernel

private theorem local_row_167 : localLineCheck 167=true := by
  decide +kernel

private theorem local_row_168 : localLineCheck 168=true := by
  decide +kernel

private theorem local_row_169 : localLineCheck 169=true := by
  decide +kernel

private theorem local_row_170 : localLineCheck 170=true := by
  decide +kernel

private theorem local_row_171 : localLineCheck 171=true := by
  decide +kernel

private theorem local_row_172 : localLineCheck 172=true := by
  decide +kernel

private theorem local_row_173 : localLineCheck 173=true := by
  decide +kernel

private theorem local_row_174 : localLineCheck 174=true := by
  decide +kernel

private theorem local_row_175 : localLineCheck 175=true := by
  decide +kernel

private theorem local_row_176 : localLineCheck 176=true := by
  decide +kernel

private theorem local_row_177 : localLineCheck 177=true := by
  decide +kernel

private theorem local_row_178 : localLineCheck 178=true := by
  decide +kernel

private theorem local_row_179 : localLineCheck 179=true := by
  decide +kernel

private theorem local_row_180 : localLineCheck 180=true := by
  decide +kernel

private theorem local_row_181 : localLineCheck 181=true := by
  decide +kernel

private theorem local_row_182 : localLineCheck 182=true := by
  decide +kernel

private theorem local_row_183 : localLineCheck 183=true := by
  decide +kernel

private theorem local_row_184 : localLineCheck 184=true := by
  decide +kernel

private theorem local_row_185 : localLineCheck 185=true := by
  decide +kernel

private theorem local_row_186 : localLineCheck 186=true := by
  decide +kernel

private theorem local_row_187 : localLineCheck 187=true := by
  decide +kernel

private theorem local_row_188 : localLineCheck 188=true := by
  decide +kernel

private theorem local_row_189 : localLineCheck 189=true := by
  decide +kernel

private theorem local_row_190 : localLineCheck 190=true := by
  decide +kernel

private theorem local_row_191 : localLineCheck 191=true := by
  decide +kernel

theorem local_slice_3 : ∀ i : Nat, 144≤i → i<192 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (144+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_144
    · exact local_row_145
    · exact local_row_146
    · exact local_row_147
    · exact local_row_148
    · exact local_row_149
    · exact local_row_150
    · exact local_row_151
    · exact local_row_152
    · exact local_row_153
    · exact local_row_154
    · exact local_row_155
    · exact local_row_156
    · exact local_row_157
    · exact local_row_158
    · exact local_row_159
    · exact local_row_160
    · exact local_row_161
    · exact local_row_162
    · exact local_row_163
    · exact local_row_164
    · exact local_row_165
    · exact local_row_166
    · exact local_row_167
    · exact local_row_168
    · exact local_row_169
    · exact local_row_170
    · exact local_row_171
    · exact local_row_172
    · exact local_row_173
    · exact local_row_174
    · exact local_row_175
    · exact local_row_176
    · exact local_row_177
    · exact local_row_178
    · exact local_row_179
    · exact local_row_180
    · exact local_row_181
    · exact local_row_182
    · exact local_row_183
    · exact local_row_184
    · exact local_row_185
    · exact local_row_186
    · exact local_row_187
    · exact local_row_188
    · exact local_row_189
    · exact local_row_190
    · exact local_row_191
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    144 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (144+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_3
end X07AdaptiveZeros.CoupledRank
