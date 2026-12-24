import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_240 : localLineCheck 240=true := by
  decide +kernel

private theorem local_row_241 : localLineCheck 241=true := by
  decide +kernel

private theorem local_row_242 : localLineCheck 242=true := by
  decide +kernel

private theorem local_row_243 : localLineCheck 243=true := by
  decide +kernel

private theorem local_row_244 : localLineCheck 244=true := by
  decide +kernel

private theorem local_row_245 : localLineCheck 245=true := by
  decide +kernel

private theorem local_row_246 : localLineCheck 246=true := by
  decide +kernel

private theorem local_row_247 : localLineCheck 247=true := by
  decide +kernel

private theorem local_row_248 : localLineCheck 248=true := by
  decide +kernel

private theorem local_row_249 : localLineCheck 249=true := by
  decide +kernel

private theorem local_row_250 : localLineCheck 250=true := by
  decide +kernel

private theorem local_row_251 : localLineCheck 251=true := by
  decide +kernel

private theorem local_row_252 : localLineCheck 252=true := by
  decide +kernel

private theorem local_row_253 : localLineCheck 253=true := by
  decide +kernel

private theorem local_row_254 : localLineCheck 254=true := by
  decide +kernel

private theorem local_row_255 : localLineCheck 255=true := by
  decide +kernel

private theorem local_row_256 : localLineCheck 256=true := by
  decide +kernel

private theorem local_row_257 : localLineCheck 257=true := by
  decide +kernel

private theorem local_row_258 : localLineCheck 258=true := by
  decide +kernel

private theorem local_row_259 : localLineCheck 259=true := by
  decide +kernel

private theorem local_row_260 : localLineCheck 260=true := by
  decide +kernel

private theorem local_row_261 : localLineCheck 261=true := by
  decide +kernel

private theorem local_row_262 : localLineCheck 262=true := by
  decide +kernel

private theorem local_row_263 : localLineCheck 263=true := by
  decide +kernel

private theorem local_row_264 : localLineCheck 264=true := by
  decide +kernel

private theorem local_row_265 : localLineCheck 265=true := by
  decide +kernel

private theorem local_row_266 : localLineCheck 266=true := by
  decide +kernel

private theorem local_row_267 : localLineCheck 267=true := by
  decide +kernel

private theorem local_row_268 : localLineCheck 268=true := by
  decide +kernel

private theorem local_row_269 : localLineCheck 269=true := by
  decide +kernel

private theorem local_row_270 : localLineCheck 270=true := by
  decide +kernel

private theorem local_row_271 : localLineCheck 271=true := by
  decide +kernel

private theorem local_row_272 : localLineCheck 272=true := by
  decide +kernel

private theorem local_row_273 : localLineCheck 273=true := by
  decide +kernel

private theorem local_row_274 : localLineCheck 274=true := by
  decide +kernel

private theorem local_row_275 : localLineCheck 275=true := by
  decide +kernel

private theorem local_row_276 : localLineCheck 276=true := by
  decide +kernel

private theorem local_row_277 : localLineCheck 277=true := by
  decide +kernel

private theorem local_row_278 : localLineCheck 278=true := by
  decide +kernel

private theorem local_row_279 : localLineCheck 279=true := by
  decide +kernel

private theorem local_row_280 : localLineCheck 280=true := by
  decide +kernel

private theorem local_row_281 : localLineCheck 281=true := by
  decide +kernel

private theorem local_row_282 : localLineCheck 282=true := by
  decide +kernel

private theorem local_row_283 : localLineCheck 283=true := by
  decide +kernel

private theorem local_row_284 : localLineCheck 284=true := by
  decide +kernel

private theorem local_row_285 : localLineCheck 285=true := by
  decide +kernel

private theorem local_row_286 : localLineCheck 286=true := by
  decide +kernel

private theorem local_row_287 : localLineCheck 287=true := by
  decide +kernel

theorem local_slice_5 : ∀ i : Nat, 240≤i → i<288 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (240+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_240
    · exact local_row_241
    · exact local_row_242
    · exact local_row_243
    · exact local_row_244
    · exact local_row_245
    · exact local_row_246
    · exact local_row_247
    · exact local_row_248
    · exact local_row_249
    · exact local_row_250
    · exact local_row_251
    · exact local_row_252
    · exact local_row_253
    · exact local_row_254
    · exact local_row_255
    · exact local_row_256
    · exact local_row_257
    · exact local_row_258
    · exact local_row_259
    · exact local_row_260
    · exact local_row_261
    · exact local_row_262
    · exact local_row_263
    · exact local_row_264
    · exact local_row_265
    · exact local_row_266
    · exact local_row_267
    · exact local_row_268
    · exact local_row_269
    · exact local_row_270
    · exact local_row_271
    · exact local_row_272
    · exact local_row_273
    · exact local_row_274
    · exact local_row_275
    · exact local_row_276
    · exact local_row_277
    · exact local_row_278
    · exact local_row_279
    · exact local_row_280
    · exact local_row_281
    · exact local_row_282
    · exact local_row_283
    · exact local_row_284
    · exact local_row_285
    · exact local_row_286
    · exact local_row_287
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    240 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (240+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_5
end X07AdaptiveZeros.CoupledRank
