import P196.X07AdaptiveZeros.CoupledRankChecks
import P196.Agent104P620Witness.PrefixCertificate

/-! Complete bounded checks reduced by the ordinary kernel. -/
namespace X07AdaptiveZeros.CoupledRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private theorem local_row_384 : localLineCheck 384=true := by
  decide +kernel

private theorem local_row_385 : localLineCheck 385=true := by
  decide +kernel

private theorem local_row_386 : localLineCheck 386=true := by
  decide +kernel

private theorem local_row_387 : localLineCheck 387=true := by
  decide +kernel

private theorem local_row_388 : localLineCheck 388=true := by
  decide +kernel

private theorem local_row_389 : localLineCheck 389=true := by
  decide +kernel

private theorem local_row_390 : localLineCheck 390=true := by
  decide +kernel

private theorem local_row_391 : localLineCheck 391=true := by
  decide +kernel

private theorem local_row_392 : localLineCheck 392=true := by
  decide +kernel

private theorem local_row_393 : localLineCheck 393=true := by
  decide +kernel

private theorem local_row_394 : localLineCheck 394=true := by
  decide +kernel

private theorem local_row_395 : localLineCheck 395=true := by
  decide +kernel

private theorem local_row_396 : localLineCheck 396=true := by
  decide +kernel

private theorem local_row_397 : localLineCheck 397=true := by
  decide +kernel

private theorem local_row_398 : localLineCheck 398=true := by
  decide +kernel

private theorem local_row_399 : localLineCheck 399=true := by
  decide +kernel

private theorem local_row_400 : localLineCheck 400=true := by
  decide +kernel

private theorem local_row_401 : localLineCheck 401=true := by
  decide +kernel

private theorem local_row_402 : localLineCheck 402=true := by
  decide +kernel

private theorem local_row_403 : localLineCheck 403=true := by
  decide +kernel

private theorem local_row_404 : localLineCheck 404=true := by
  decide +kernel

private theorem local_row_405 : localLineCheck 405=true := by
  decide +kernel

private theorem local_row_406 : localLineCheck 406=true := by
  decide +kernel

private theorem local_row_407 : localLineCheck 407=true := by
  decide +kernel

private theorem local_row_408 : localLineCheck 408=true := by
  decide +kernel

private theorem local_row_409 : localLineCheck 409=true := by
  decide +kernel

private theorem local_row_410 : localLineCheck 410=true := by
  decide +kernel

private theorem local_row_411 : localLineCheck 411=true := by
  decide +kernel

private theorem local_row_412 : localLineCheck 412=true := by
  decide +kernel

private theorem local_row_413 : localLineCheck 413=true := by
  decide +kernel

private theorem local_row_414 : localLineCheck 414=true := by
  decide +kernel

private theorem local_row_415 : localLineCheck 415=true := by
  decide +kernel

private theorem local_row_416 : localLineCheck 416=true := by
  decide +kernel

private theorem local_row_417 : localLineCheck 417=true := by
  decide +kernel

private theorem local_row_418 : localLineCheck 418=true := by
  decide +kernel

private theorem local_row_419 : localLineCheck 419=true := by
  decide +kernel

private theorem local_row_420 : localLineCheck 420=true := by
  decide +kernel

private theorem local_row_421 : localLineCheck 421=true := by
  decide +kernel

private theorem local_row_422 : localLineCheck 422=true := by
  decide +kernel

private theorem local_row_423 : localLineCheck 423=true := by
  decide +kernel

private theorem local_row_424 : localLineCheck 424=true := by
  decide +kernel

private theorem local_row_425 : localLineCheck 425=true := by
  decide +kernel

private theorem local_row_426 : localLineCheck 426=true := by
  decide +kernel

private theorem local_row_427 : localLineCheck 427=true := by
  decide +kernel

private theorem local_row_428 : localLineCheck 428=true := by
  decide +kernel

private theorem local_row_429 : localLineCheck 429=true := by
  decide +kernel

private theorem local_row_430 : localLineCheck 430=true := by
  decide +kernel

private theorem local_row_431 : localLineCheck 431=true := by
  decide +kernel

theorem local_slice_8 : ∀ i : Nat, 384≤i → i<432 →
    ∀ b v : Nat, b≤18 → v≤18 → LocalAt i b v := by
  have hh : ∀ j∈List.range 48, localLineCheck (384+j)=true := by
    intro j hi
    simp only [List.range_succ,List.range_zero,List.mem_append,
      List.mem_singleton,List.not_mem_nil,false_or,or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact local_row_384
    · exact local_row_385
    · exact local_row_386
    · exact local_row_387
    · exact local_row_388
    · exact local_row_389
    · exact local_row_390
    · exact local_row_391
    · exact local_row_392
    · exact local_row_393
    · exact local_row_394
    · exact local_row_395
    · exact local_row_396
    · exact local_row_397
    · exact local_row_398
    · exact local_row_399
    · exact local_row_400
    · exact local_row_401
    · exact local_row_402
    · exact local_row_403
    · exact local_row_404
    · exact local_row_405
    · exact local_row_406
    · exact local_row_407
    · exact local_row_408
    · exact local_row_409
    · exact local_row_410
    · exact local_row_411
    · exact local_row_412
    · exact local_row_413
    · exact local_row_414
    · exact local_row_415
    · exact local_row_416
    · exact local_row_417
    · exact local_row_418
    · exact local_row_419
    · exact local_row_420
    · exact local_row_421
    · exact local_row_422
    · exact local_row_423
    · exact local_row_424
    · exact local_row_425
    · exact local_row_426
    · exact local_row_427
    · exact local_row_428
    · exact local_row_429
    · exact local_row_430
    · exact local_row_431
  intro i hlo hhi
  refine SevenColumn.Certificate.checked_range
    (fun j => ∀ b v : Nat, b≤18 → v≤18 → LocalAt j b v)
    384 48 ?_ i hlo hhi
  intro k b v hb hv
  exact local_line_sound (384+k.val)
    (hh k.val (List.mem_range.mpr k.isLt)) b v (by omega) (by omega)

#print axioms local_slice_8
end X07AdaptiveZeros.CoupledRank
