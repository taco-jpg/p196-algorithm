import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_336 : localLineCheck 336=true := by
  decide +kernel

private theorem local_row_337 : localLineCheck 337=true := by
  decide +kernel

private theorem local_row_338 : localLineCheck 338=true := by
  decide +kernel

private theorem local_row_339 : localLineCheck 339=true := by
  decide +kernel

private theorem local_row_340 : localLineCheck 340=true := by
  decide +kernel

private theorem local_row_341 : localLineCheck 341=true := by
  decide +kernel

private theorem local_row_342 : localLineCheck 342=true := by
  decide +kernel

private theorem local_row_343 : localLineCheck 343=true := by
  decide +kernel

private theorem local_row_344 : localLineCheck 344=true := by
  decide +kernel

private theorem local_row_345 : localLineCheck 345=true := by
  decide +kernel

private theorem local_row_346 : localLineCheck 346=true := by
  decide +kernel

private theorem local_row_347 : localLineCheck 347=true := by
  decide +kernel

private theorem local_row_348 : localLineCheck 348=true := by
  decide +kernel

private theorem local_row_349 : localLineCheck 349=true := by
  decide +kernel

private theorem local_row_350 : localLineCheck 350=true := by
  decide +kernel

private theorem local_row_351 : localLineCheck 351=true := by
  decide +kernel

private theorem local_row_352 : localLineCheck 352=true := by
  decide +kernel

private theorem local_row_353 : localLineCheck 353=true := by
  decide +kernel

private theorem local_row_354 : localLineCheck 354=true := by
  decide +kernel

private theorem local_row_355 : localLineCheck 355=true := by
  decide +kernel

private theorem local_row_356 : localLineCheck 356=true := by
  decide +kernel

private theorem local_row_357 : localLineCheck 357=true := by
  decide +kernel

private theorem local_row_358 : localLineCheck 358=true := by
  decide +kernel

private theorem local_row_359 : localLineCheck 359=true := by
  decide +kernel

private theorem local_row_360 : localLineCheck 360=true := by
  decide +kernel

private theorem local_row_361 : localLineCheck 361=true := by
  decide +kernel

private theorem local_row_362 : localLineCheck 362=true := by
  decide +kernel

private theorem local_row_363 : localLineCheck 363=true := by
  decide +kernel

private theorem local_row_364 : localLineCheck 364=true := by
  decide +kernel

private theorem local_row_365 : localLineCheck 365=true := by
  decide +kernel

private theorem local_row_366 : localLineCheck 366=true := by
  decide +kernel

private theorem local_row_367 : localLineCheck 367=true := by
  decide +kernel

private theorem local_row_368 : localLineCheck 368=true := by
  decide +kernel

private theorem local_row_369 : localLineCheck 369=true := by
  decide +kernel

private theorem local_row_370 : localLineCheck 370=true := by
  decide +kernel

private theorem local_row_371 : localLineCheck 371=true := by
  decide +kernel

private theorem local_row_372 : localLineCheck 372=true := by
  decide +kernel

private theorem local_row_373 : localLineCheck 373=true := by
  decide +kernel

private theorem local_row_374 : localLineCheck 374=true := by
  decide +kernel

private theorem local_row_375 : localLineCheck 375=true := by
  decide +kernel

private theorem local_row_376 : localLineCheck 376=true := by
  decide +kernel

private theorem local_row_377 : localLineCheck 377=true := by
  decide +kernel

private theorem local_row_378 : localLineCheck 378=true := by
  decide +kernel

private theorem local_row_379 : localLineCheck 379=true := by
  decide +kernel

private theorem local_row_380 : localLineCheck 380=true := by
  decide +kernel

private theorem local_row_381 : localLineCheck 381=true := by
  decide +kernel

private theorem local_row_382 : localLineCheck 382=true := by
  decide +kernel

private theorem local_row_383 : localLineCheck 383=true := by
  decide +kernel

theorem local_slice_7 : ∀ i : Nat, 336≤i → i<384 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (336+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_336
    · exact local_row_337
    · exact local_row_338
    · exact local_row_339
    · exact local_row_340
    · exact local_row_341
    · exact local_row_342
    · exact local_row_343
    · exact local_row_344
    · exact local_row_345
    · exact local_row_346
    · exact local_row_347
    · exact local_row_348
    · exact local_row_349
    · exact local_row_350
    · exact local_row_351
    · exact local_row_352
    · exact local_row_353
    · exact local_row_354
    · exact local_row_355
    · exact local_row_356
    · exact local_row_357
    · exact local_row_358
    · exact local_row_359
    · exact local_row_360
    · exact local_row_361
    · exact local_row_362
    · exact local_row_363
    · exact local_row_364
    · exact local_row_365
    · exact local_row_366
    · exact local_row_367
    · exact local_row_368
    · exact local_row_369
    · exact local_row_370
    · exact local_row_371
    · exact local_row_372
    · exact local_row_373
    · exact local_row_374
    · exact local_row_375
    · exact local_row_376
    · exact local_row_377
    · exact local_row_378
    · exact local_row_379
    · exact local_row_380
    · exact local_row_381
    · exact local_row_382
    · exact local_row_383
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    336 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (336+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_7
end X07AdaptiveZeros.CoupledRank
