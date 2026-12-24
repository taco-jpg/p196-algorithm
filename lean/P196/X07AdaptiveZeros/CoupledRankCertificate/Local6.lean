import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_288 : localLineCheck 288=true := by
  decide +kernel

private theorem local_row_289 : localLineCheck 289=true := by
  decide +kernel

private theorem local_row_290 : localLineCheck 290=true := by
  decide +kernel

private theorem local_row_291 : localLineCheck 291=true := by
  decide +kernel

private theorem local_row_292 : localLineCheck 292=true := by
  decide +kernel

private theorem local_row_293 : localLineCheck 293=true := by
  decide +kernel

private theorem local_row_294 : localLineCheck 294=true := by
  decide +kernel

private theorem local_row_295 : localLineCheck 295=true := by
  decide +kernel

private theorem local_row_296 : localLineCheck 296=true := by
  decide +kernel

private theorem local_row_297 : localLineCheck 297=true := by
  decide +kernel

private theorem local_row_298 : localLineCheck 298=true := by
  decide +kernel

private theorem local_row_299 : localLineCheck 299=true := by
  decide +kernel

private theorem local_row_300 : localLineCheck 300=true := by
  decide +kernel

private theorem local_row_301 : localLineCheck 301=true := by
  decide +kernel

private theorem local_row_302 : localLineCheck 302=true := by
  decide +kernel

private theorem local_row_303 : localLineCheck 303=true := by
  decide +kernel

private theorem local_row_304 : localLineCheck 304=true := by
  decide +kernel

private theorem local_row_305 : localLineCheck 305=true := by
  decide +kernel

private theorem local_row_306 : localLineCheck 306=true := by
  decide +kernel

private theorem local_row_307 : localLineCheck 307=true := by
  decide +kernel

private theorem local_row_308 : localLineCheck 308=true := by
  decide +kernel

private theorem local_row_309 : localLineCheck 309=true := by
  decide +kernel

private theorem local_row_310 : localLineCheck 310=true := by
  decide +kernel

private theorem local_row_311 : localLineCheck 311=true := by
  decide +kernel

private theorem local_row_312 : localLineCheck 312=true := by
  decide +kernel

private theorem local_row_313 : localLineCheck 313=true := by
  decide +kernel

private theorem local_row_314 : localLineCheck 314=true := by
  decide +kernel

private theorem local_row_315 : localLineCheck 315=true := by
  decide +kernel

private theorem local_row_316 : localLineCheck 316=true := by
  decide +kernel

private theorem local_row_317 : localLineCheck 317=true := by
  decide +kernel

private theorem local_row_318 : localLineCheck 318=true := by
  decide +kernel

private theorem local_row_319 : localLineCheck 319=true := by
  decide +kernel

private theorem local_row_320 : localLineCheck 320=true := by
  decide +kernel

private theorem local_row_321 : localLineCheck 321=true := by
  decide +kernel

private theorem local_row_322 : localLineCheck 322=true := by
  decide +kernel

private theorem local_row_323 : localLineCheck 323=true := by
  decide +kernel

private theorem local_row_324 : localLineCheck 324=true := by
  decide +kernel

private theorem local_row_325 : localLineCheck 325=true := by
  decide +kernel

private theorem local_row_326 : localLineCheck 326=true := by
  decide +kernel

private theorem local_row_327 : localLineCheck 327=true := by
  decide +kernel

private theorem local_row_328 : localLineCheck 328=true := by
  decide +kernel

private theorem local_row_329 : localLineCheck 329=true := by
  decide +kernel

private theorem local_row_330 : localLineCheck 330=true := by
  decide +kernel

private theorem local_row_331 : localLineCheck 331=true := by
  decide +kernel

private theorem local_row_332 : localLineCheck 332=true := by
  decide +kernel

private theorem local_row_333 : localLineCheck 333=true := by
  decide +kernel

private theorem local_row_334 : localLineCheck 334=true := by
  decide +kernel

private theorem local_row_335 : localLineCheck 335=true := by
  decide +kernel

theorem local_slice_6 : ∀ i : Nat, 288≤i → i<336 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (288+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_288
    · exact local_row_289
    · exact local_row_290
    · exact local_row_291
    · exact local_row_292
    · exact local_row_293
    · exact local_row_294
    · exact local_row_295
    · exact local_row_296
    · exact local_row_297
    · exact local_row_298
    · exact local_row_299
    · exact local_row_300
    · exact local_row_301
    · exact local_row_302
    · exact local_row_303
    · exact local_row_304
    · exact local_row_305
    · exact local_row_306
    · exact local_row_307
    · exact local_row_308
    · exact local_row_309
    · exact local_row_310
    · exact local_row_311
    · exact local_row_312
    · exact local_row_313
    · exact local_row_314
    · exact local_row_315
    · exact local_row_316
    · exact local_row_317
    · exact local_row_318
    · exact local_row_319
    · exact local_row_320
    · exact local_row_321
    · exact local_row_322
    · exact local_row_323
    · exact local_row_324
    · exact local_row_325
    · exact local_row_326
    · exact local_row_327
    · exact local_row_328
    · exact local_row_329
    · exact local_row_330
    · exact local_row_331
    · exact local_row_332
    · exact local_row_333
    · exact local_row_334
    · exact local_row_335
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    288 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (288+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_6
end X07AdaptiveZeros.CoupledRank
