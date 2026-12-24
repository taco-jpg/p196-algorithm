import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_192 : localLineCheck 192=true := by
  decide +kernel

private theorem local_row_193 : localLineCheck 193=true := by
  decide +kernel

private theorem local_row_194 : localLineCheck 194=true := by
  decide +kernel

private theorem local_row_195 : localLineCheck 195=true := by
  decide +kernel

private theorem local_row_196 : localLineCheck 196=true := by
  decide +kernel

private theorem local_row_197 : localLineCheck 197=true := by
  decide +kernel

private theorem local_row_198 : localLineCheck 198=true := by
  decide +kernel

private theorem local_row_199 : localLineCheck 199=true := by
  decide +kernel

private theorem local_row_200 : localLineCheck 200=true := by
  decide +kernel

private theorem local_row_201 : localLineCheck 201=true := by
  decide +kernel

private theorem local_row_202 : localLineCheck 202=true := by
  decide +kernel

private theorem local_row_203 : localLineCheck 203=true := by
  decide +kernel

private theorem local_row_204 : localLineCheck 204=true := by
  decide +kernel

private theorem local_row_205 : localLineCheck 205=true := by
  decide +kernel

private theorem local_row_206 : localLineCheck 206=true := by
  decide +kernel

private theorem local_row_207 : localLineCheck 207=true := by
  decide +kernel

private theorem local_row_208 : localLineCheck 208=true := by
  decide +kernel

private theorem local_row_209 : localLineCheck 209=true := by
  decide +kernel

private theorem local_row_210 : localLineCheck 210=true := by
  decide +kernel

private theorem local_row_211 : localLineCheck 211=true := by
  decide +kernel

private theorem local_row_212 : localLineCheck 212=true := by
  decide +kernel

private theorem local_row_213 : localLineCheck 213=true := by
  decide +kernel

private theorem local_row_214 : localLineCheck 214=true := by
  decide +kernel

private theorem local_row_215 : localLineCheck 215=true := by
  decide +kernel

private theorem local_row_216 : localLineCheck 216=true := by
  decide +kernel

private theorem local_row_217 : localLineCheck 217=true := by
  decide +kernel

private theorem local_row_218 : localLineCheck 218=true := by
  decide +kernel

private theorem local_row_219 : localLineCheck 219=true := by
  decide +kernel

private theorem local_row_220 : localLineCheck 220=true := by
  decide +kernel

private theorem local_row_221 : localLineCheck 221=true := by
  decide +kernel

private theorem local_row_222 : localLineCheck 222=true := by
  decide +kernel

private theorem local_row_223 : localLineCheck 223=true := by
  decide +kernel

private theorem local_row_224 : localLineCheck 224=true := by
  decide +kernel

private theorem local_row_225 : localLineCheck 225=true := by
  decide +kernel

private theorem local_row_226 : localLineCheck 226=true := by
  decide +kernel

private theorem local_row_227 : localLineCheck 227=true := by
  decide +kernel

private theorem local_row_228 : localLineCheck 228=true := by
  decide +kernel

private theorem local_row_229 : localLineCheck 229=true := by
  decide +kernel

private theorem local_row_230 : localLineCheck 230=true := by
  decide +kernel

private theorem local_row_231 : localLineCheck 231=true := by
  decide +kernel

private theorem local_row_232 : localLineCheck 232=true := by
  decide +kernel

private theorem local_row_233 : localLineCheck 233=true := by
  decide +kernel

private theorem local_row_234 : localLineCheck 234=true := by
  decide +kernel

private theorem local_row_235 : localLineCheck 235=true := by
  decide +kernel

private theorem local_row_236 : localLineCheck 236=true := by
  decide +kernel

private theorem local_row_237 : localLineCheck 237=true := by
  decide +kernel

private theorem local_row_238 : localLineCheck 238=true := by
  decide +kernel

private theorem local_row_239 : localLineCheck 239=true := by
  decide +kernel

theorem local_slice_4 : ∀ i : Nat, 192≤i → i<240 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (192+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_192
    · exact local_row_193
    · exact local_row_194
    · exact local_row_195
    · exact local_row_196
    · exact local_row_197
    · exact local_row_198
    · exact local_row_199
    · exact local_row_200
    · exact local_row_201
    · exact local_row_202
    · exact local_row_203
    · exact local_row_204
    · exact local_row_205
    · exact local_row_206
    · exact local_row_207
    · exact local_row_208
    · exact local_row_209
    · exact local_row_210
    · exact local_row_211
    · exact local_row_212
    · exact local_row_213
    · exact local_row_214
    · exact local_row_215
    · exact local_row_216
    · exact local_row_217
    · exact local_row_218
    · exact local_row_219
    · exact local_row_220
    · exact local_row_221
    · exact local_row_222
    · exact local_row_223
    · exact local_row_224
    · exact local_row_225
    · exact local_row_226
    · exact local_row_227
    · exact local_row_228
    · exact local_row_229
    · exact local_row_230
    · exact local_row_231
    · exact local_row_232
    · exact local_row_233
    · exact local_row_234
    · exact local_row_235
    · exact local_row_236
    · exact local_row_237
    · exact local_row_238
    · exact local_row_239
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    192 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (192+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_4
end X07AdaptiveZeros.CoupledRank
