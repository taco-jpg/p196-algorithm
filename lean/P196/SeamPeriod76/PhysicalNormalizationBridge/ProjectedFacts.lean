import P196.SeamPeriod76.PhysicalNormalizationBridge.OriginalFacts
import P196.SeamPeriod76.PhysicalNormalizationBridge.ProjectedRows

namespace N76PhysicalBridge
open Agent120.Neutral MovingWall N76AssemblyMod11 N76IntervalCertificate
set_option Elab.async false

theorem actual_row_3436 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 376 + 1 * fullVal Q 395 + (-1) * fullVal Q 3611 + 10 * fullVal Q 3666 + (-11) * fullVal Q 377 + 99 * fullVal Q 3667) [((-40), (-40))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_3436 (fullVal Q)
  · have hs := SourceRows.row_3436 Q hQ hE
    refine ⟨(0, 0), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_376, fullVal_377, fullVal_395, fullVal_3611, fullVal_3612, fullVal_3666, fullVal_3667] <;> omega
  · have hs := SourceRows.row_3439 Q hQ hE
    simp only [fullVal_377, fullVal_3612, fullVal_3613, fullVal_3667, fullVal_3668]
    omega
  · exact hf.f3613
  · exact hf.f3668

theorem actual_row_3590 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 392 + 1 * fullVal Q 3718 + (-10) * fullVal Q 411 + 20 * fullVal Q 393 + (-100) * fullVal Q 412 + (-100) * fullVal Q 3775 + 200 * fullVal Q 394 + (-990) * fullVal Q 3776 + (-1000) * fullVal Q 413 + 2000 * fullVal Q 395) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_3590 (fullVal Q)
  · have hs := SourceRows.row_3590 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_392, fullVal_3718, fullVal_3719] <;> omega
  · have hs := SourceRows.row_3595 Q hQ hE
    simp only [fullVal_393, fullVal_411, fullVal_3719, fullVal_3720, fullVal_3775, fullVal_3776]
    omega
  · have hs := SourceRows.row_3598 Q hQ hE
    simp only [fullVal_394, fullVal_412, fullVal_3720, fullVal_3721, fullVal_3776, fullVal_3777]
    omega
  · have hs := SourceRows.row_3601 Q hQ hE
    simp only [fullVal_395, fullVal_413, fullVal_3721, fullVal_3722, fullVal_3777, fullVal_3778]
    omega
  · exact hf.f3777
  · exact hf.f3722
  · exact hf.f3778

theorem actual_row_3766 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 413 + (-10) * fullVal Q 3887) [((-1), 8)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_3766 (fullVal Q)
  · have hs := SourceRows.row_3766 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_413, fullVal_3887, fullVal_3888] <;> omega
  · exact hf.f3888

theorem actual_row_4101 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 448 + 1 * fullVal Q 467 + (-1) * fullVal Q 4052 + 10 * fullVal Q 4107 + (-11) * fullVal Q 449 + 99 * fullVal Q 4108) [((-40), (-40))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4101 (fullVal Q)
  · have hs := SourceRows.row_4101 Q hQ hE
    refine ⟨(0, 0), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_448, fullVal_449, fullVal_467, fullVal_4052, fullVal_4053, fullVal_4107, fullVal_4108] <;> omega
  · have hs := SourceRows.row_4104 Q hQ hE
    simp only [fullVal_449, fullVal_4053, fullVal_4054, fullVal_4108, fullVal_4109]
    omega
  · exact hf.f4054
  · exact hf.f4109

theorem actual_row_4255 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 464 + 1 * fullVal Q 4160 + (-10) * fullVal Q 483 + 20 * fullVal Q 465 + 100 * fullVal Q 485 + (-100) * fullVal Q 503 + (-100) * fullVal Q 4217 + 100 * fullVal Q 4273 + 200 * fullVal Q 466 + (-990) * fullVal Q 4218 + (-1000) * fullVal Q 4328 + 2000 * fullVal Q 467 + (-9900) * fullVal Q 4329) [(1000, 1009)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4255 (fullVal Q)
  · have hs := SourceRows.row_4255 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_464, fullVal_4160, fullVal_4161] <;> omega
  · have hs := SourceRows.row_4260 Q hQ hE
    simp only [fullVal_465, fullVal_483, fullVal_4161, fullVal_4162, fullVal_4217, fullVal_4218]
    omega
  · have hs := SourceRows.row_4263 Q hQ hE
    simp only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219]
    omega
  · have hs := SourceRows.row_4266 Q hQ hE
    simp only [fullVal_467, fullVal_485, fullVal_4163, fullVal_4164, fullVal_4219, fullVal_4220]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4219
  · exact hf.f4164
  · exact hf.f4220
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_4261 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 466 + 1 * fullVal Q 503 + (-1) * fullVal Q 4273 + 10 * fullVal Q 4218 + 10 * fullVal Q 4328 + (-11) * fullVal Q 485 + 99 * fullVal Q 4329) [((-10), (-1))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4261 (fullVal Q)
  · have hs := SourceRows.row_4261 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_466, fullVal_4162, fullVal_4163] <;> omega
  · have hs := SourceRows.row_4263 Q hQ hE
    simp only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4219
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_4262 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 466 + (-10) * fullVal Q 4218) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4262 (fullVal Q)
  · have hs := SourceRows.row_4262 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_466, fullVal_4218, fullVal_4219] <;> omega
  · exact hf.f4219

theorem actual_row_4427 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 483 + 1 * fullVal Q 502 + (-1) * fullVal Q 4328 + 10 * fullVal Q 4327) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4427 (fullVal Q)
  · have hs := SourceRows.row_4427 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_484, fullVal_4272, fullVal_4273] <;> omega
  · have hs := SourceRows.row_4429 Q hQ hE
    simp only [fullVal_483, fullVal_484, fullVal_502, fullVal_4272, fullVal_4273, fullVal_4327, fullVal_4328]
    omega

theorem actual_row_4586 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 500 + 1 * fullVal Q 4380 + (-10) * fullVal Q 519 + 20 * fullVal Q 501 + (-100) * fullVal Q 520 + (-100) * fullVal Q 4437 + 200 * fullVal Q 502 + (-990) * fullVal Q 4438 + (-1000) * fullVal Q 521 + 2000 * fullVal Q 503) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4586 (fullVal Q)
  · have hs := SourceRows.row_4586 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_500, fullVal_4380, fullVal_4381] <;> omega
  · have hs := SourceRows.row_4591 Q hQ hE
    simp only [fullVal_501, fullVal_519, fullVal_4381, fullVal_4382, fullVal_4437, fullVal_4438]
    omega
  · have hs := SourceRows.row_4594 Q hQ hE
    simp only [fullVal_502, fullVal_520, fullVal_4382, fullVal_4383, fullVal_4438, fullVal_4439]
    omega
  · have hs := SourceRows.row_4597 Q hQ hE
    simp only [fullVal_503, fullVal_521, fullVal_4383, fullVal_4384, fullVal_4439, fullVal_4440]
    omega
  · exact hf.f4439
  · exact hf.f4384
  · exact hf.f4440

theorem actual_row_4588 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 518 + (-1) * fullVal Q 4380 + (-2) * fullVal Q 500 + 10 * fullVal Q 519 + 10 * fullVal Q 4436 + (-20) * fullVal Q 501 + 99 * fullVal Q 4437 + 100 * fullVal Q 520 + (-200) * fullVal Q 502 + 990 * fullVal Q 4438 + 1000 * fullVal Q 521 + (-2000) * fullVal Q 503) [(0, 0)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4588 (fullVal Q)
  · have hs := SourceRows.row_4588 Q hQ hE
    refine ⟨(0, 0), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_500, fullVal_518, fullVal_4380, fullVal_4381, fullVal_4436, fullVal_4437] <;> omega
  · have hs := SourceRows.row_4591 Q hQ hE
    simp only [fullVal_501, fullVal_519, fullVal_4381, fullVal_4382, fullVal_4437, fullVal_4438]
    omega
  · have hs := SourceRows.row_4594 Q hQ hE
    simp only [fullVal_502, fullVal_520, fullVal_4382, fullVal_4383, fullVal_4438, fullVal_4439]
    omega
  · have hs := SourceRows.row_4597 Q hQ hE
    simp only [fullVal_503, fullVal_521, fullVal_4383, fullVal_4384, fullVal_4439, fullVal_4440]
    omega
  · exact hf.f4439
  · exact hf.f4384
  · exact hf.f4440

theorem actual_row_4593 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 502 + (-10) * fullVal Q 4438) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4593 (fullVal Q)
  · have hs := SourceRows.row_4593 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_502, fullVal_4438, fullVal_4439] <;> omega
  · exact hf.f4439

theorem actual_row_4749 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 4489 + (-10) * fullVal Q 536 + 11 * fullVal Q 517 + (-100) * fullVal Q 537 + (-100) * fullVal Q 4545 + 110 * fullVal Q 518 + (-990) * fullVal Q 4546 + 1000 * fullVal Q 520 + (-1000) * fullVal Q 538 + 1000 * fullVal Q 4548 + 1100 * fullVal Q 519 + (-9900) * fullVal Q 4547 + (-10000) * fullVal Q 4493) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4749 (fullVal Q)
  · have hs := SourceRows.row_4749 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_517, fullVal_4489, fullVal_4490] <;> omega
  · have hs := SourceRows.row_4754 Q hQ hE
    simp only [fullVal_517, fullVal_518, fullVal_536, fullVal_4490, fullVal_4491, fullVal_4545, fullVal_4546]
    omega
  · have hs := SourceRows.row_4757 Q hQ hE
    simp only [fullVal_518, fullVal_519, fullVal_537, fullVal_4491, fullVal_4492, fullVal_4546, fullVal_4547]
    omega
  · have hs := SourceRows.row_4760 Q hQ hE
    simp only [fullVal_519, fullVal_520, fullVal_538, fullVal_4492, fullVal_4493, fullVal_4547, fullVal_4548]
    omega

theorem actual_row_4758 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 519 + 1 * fullVal Q 538 + (-1) * fullVal Q 4548 + 10 * fullVal Q 4547) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4758 (fullVal Q)
  · have hs := SourceRows.row_4758 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_520, fullVal_4492, fullVal_4493] <;> omega
  · have hs := SourceRows.row_4760 Q hQ hE
    simp only [fullVal_519, fullVal_520, fullVal_538, fullVal_4492, fullVal_4493, fullVal_4547, fullVal_4548]
    omega

theorem actual_row_4763 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 520 + 1 * fullVal Q 539 + (-1) * fullVal Q 4493 + 10 * fullVal Q 4548 + (-11) * fullVal Q 521 + 99 * fullVal Q 4549) [((-10), (-10))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4763 (fullVal Q)
  · have hs := SourceRows.row_4763 Q hQ hE
    refine ⟨(0, 0), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_520, fullVal_521, fullVal_539, fullVal_4493, fullVal_4494, fullVal_4548, fullVal_4549] <;> omega
  · have hs := SourceRows.row_4766 Q hQ hE
    simp only [fullVal_521, fullVal_4494, fullVal_4495, fullVal_4549, fullVal_4550]
    omega
  · exact hf.f4495
  · exact hf.f4550

theorem actual_row_4920 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 537 + 1 * fullVal Q 4601 + (-10) * fullVal Q 556 + 20 * fullVal Q 538 + (-100) * fullVal Q 557 + (-100) * fullVal Q 4658 + 200 * fullVal Q 539) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4920 (fullVal Q)
  · have hs := SourceRows.row_4920 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_537, fullVal_4601, fullVal_4602] <;> omega
  · have hs := SourceRows.row_4925 Q hQ hE
    simp only [fullVal_538, fullVal_556, fullVal_4602, fullVal_4603, fullVal_4658, fullVal_4659]
    omega
  · have hs := SourceRows.row_4928 Q hQ hE
    simp only [fullVal_539, fullVal_557, fullVal_4603, fullVal_4604, fullVal_4659, fullVal_4660]
    omega
  · exact hf.f4659
  · exact hf.f4604
  · exact hf.f4660

theorem actual_row_4922 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 555 + (-1) * fullVal Q 4601 + (-2) * fullVal Q 537 + 10 * fullVal Q 556 + 10 * fullVal Q 4657 + (-20) * fullVal Q 538 + 99 * fullVal Q 4658 + 100 * fullVal Q 557 + (-200) * fullVal Q 539) [(0, 0)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4922 (fullVal Q)
  · have hs := SourceRows.row_4922 Q hQ hE
    refine ⟨(0, 0), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_537, fullVal_555, fullVal_4601, fullVal_4602, fullVal_4657, fullVal_4658] <;> omega
  · have hs := SourceRows.row_4925 Q hQ hE
    simp only [fullVal_538, fullVal_556, fullVal_4602, fullVal_4603, fullVal_4658, fullVal_4659]
    omega
  · have hs := SourceRows.row_4928 Q hQ hE
    simp only [fullVal_539, fullVal_557, fullVal_4603, fullVal_4604, fullVal_4659, fullVal_4660]
    omega
  · exact hf.f4659
  · exact hf.f4604
  · exact hf.f4660

theorem actual_row_4924 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 538 + (-10) * fullVal Q 4658) [(0, 9)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_4924 (fullVal Q)
  · have hs := SourceRows.row_4924 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_538, fullVal_4658, fullVal_4659] <;> omega
  · exact hf.f4659

theorem actual_row_5093 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 557 + (-10) * fullVal Q 4769) [((-1), 8)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_5093 (fullVal Q)
  · have hs := SourceRows.row_5093 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_557, fullVal_4769, fullVal_4770] <;> omega
  · exact hf.f4770

theorem actual_row_5254 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 573 + 1 * fullVal Q 4822 + (-10) * fullVal Q 592 + 20 * fullVal Q 556 + 20 * fullVal Q 4713 + (-100) * fullVal Q 593 + (-100) * fullVal Q 4879 + (-200) * fullVal Q 4768 + 220 * fullVal Q 557 + (-1980) * fullVal Q 4769) [((-200), (-191))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_5254 (fullVal Q)
  · have hs := SourceRows.row_5254 Q hQ hE
    refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
      dsimp only <;> simp only [fullVal_573, fullVal_4822, fullVal_4823] <;> omega
  · have hs := SourceRows.row_5259 Q hQ hE
    simp only [fullVal_574, fullVal_592, fullVal_4823, fullVal_4824, fullVal_4879, fullVal_4880]
    omega
  · have hs := SourceRows.row_5262 Q hQ hE
    simp only [fullVal_575, fullVal_593, fullVal_4824, fullVal_4825, fullVal_4880, fullVal_4881]
    omega
  · have hs := SourceRows.row_5097 Q hQ hE
    simp only [fullVal_557, fullVal_575, fullVal_4714, fullVal_4715, fullVal_4769, fullVal_4770]
    omega
  · have hs := SourceRows.row_5094 Q hQ hE
    simp only [fullVal_556, fullVal_557, fullVal_574, fullVal_4713, fullVal_4714, fullVal_4768, fullVal_4769]
    omega
  · exact hf.f4880
  · exact hf.f4825
  · exact hf.f4881
  · exact hf.f4715
  · exact hf.f4770

theorem actual_row_13191 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 557 + 1 * fullVal Q 4714 + (-10) * fullVal Q 4769) [((-1), (-1)), (4, 4)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_13191 (fullVal Q)
  · have hd := N76NarrowedWitness.domain575 (fullVal Q) ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hz | hz
    · exact ⟨(0, 0), by simp, by omega, by omega⟩
    · exact ⟨(5, 5), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_5097 Q hQ hE
    simp only [fullVal_557, fullVal_575, fullVal_4714, fullVal_4715, fullVal_4769, fullVal_4770]
    omega
  · exact hf.f4715
  · exact hf.f4770

theorem actual_row_16777 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 483 + (-2) * fullVal Q 465 + (-10) * fullVal Q 485 + 10 * fullVal Q 503 + 10 * fullVal Q 4217 + (-10) * fullVal Q 4273 + (-20) * fullVal Q 466 + 99 * fullVal Q 4218 + 100 * fullVal Q 4328 + (-200) * fullVal Q 467 + 990 * fullVal Q 4329) [((-100), (-99))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_16777 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4161) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4260 Q hQ hE
    simp only [fullVal_465, fullVal_483, fullVal_4161, fullVal_4162, fullVal_4217, fullVal_4218]
    omega
  · have hs := SourceRows.row_4263 Q hQ hE
    simp only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219]
    omega
  · have hs := SourceRows.row_4266 Q hQ hE
    simp only [fullVal_467, fullVal_485, fullVal_4163, fullVal_4164, fullVal_4219, fullVal_4220]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4219
  · exact hf.f4164
  · exact hf.f4220
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_16778 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 485 + 1 * fullVal Q 503 + (-1) * fullVal Q 4273 + (-2) * fullVal Q 466 + 10 * fullVal Q 4218 + 10 * fullVal Q 4328 + (-20) * fullVal Q 467 + 99 * fullVal Q 4329) [((-10), (-9))] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_16778 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4162) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4263 Q hQ hE
    simp only [fullVal_466, fullVal_484, fullVal_4162, fullVal_4163, fullVal_4218, fullVal_4219]
    omega
  · have hs := SourceRows.row_4266 Q hQ hE
    simp only [fullVal_467, fullVal_485, fullVal_4163, fullVal_4164, fullVal_4219, fullVal_4220]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4219
  · exact hf.f4164
  · exact hf.f4220
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_16887 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 482 + 1 * fullVal Q 501 + 10 * fullVal Q 502 + (-10) * fullVal Q 503 + 10 * fullVal Q 4326 + (-11) * fullVal Q 483 + 99 * fullVal Q 4327 + 110 * fullVal Q 485 + 110 * fullVal Q 4273 + (-110) * fullVal Q 4328 + (-990) * fullVal Q 4329) [(100, 101)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_16887 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4271) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4426 Q hQ hE
    simp only [fullVal_482, fullVal_483, fullVal_501, fullVal_4271, fullVal_4272, fullVal_4326, fullVal_4327]
    omega
  · have hs := SourceRows.row_4429 Q hQ hE
    simp only [fullVal_483, fullVal_484, fullVal_502, fullVal_4272, fullVal_4273, fullVal_4327, fullVal_4328]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_16888 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 483 + 1 * fullVal Q 502 + (-1) * fullVal Q 503 + 10 * fullVal Q 4327 + 11 * fullVal Q 485 + 11 * fullVal Q 4273 + (-11) * fullVal Q 4328 + (-99) * fullVal Q 4329) [(10, 11)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_16888 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4272) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4429 Q hQ hE
    simp only [fullVal_483, fullVal_484, fullVal_502, fullVal_4272, fullVal_4273, fullVal_4327, fullVal_4328]
    omega
  · have hs := SourceRows.row_4432 Q hQ hE
    simp only [fullVal_484, fullVal_485, fullVal_503, fullVal_4273, fullVal_4274, fullVal_4328, fullVal_4329]
    omega
  · have hs := SourceRows.row_4435 Q hQ hE
    simp only [fullVal_485, fullVal_4274, fullVal_4275, fullVal_4329, fullVal_4330]
    omega
  · exact hf.f4275
  · exact hf.f4330

theorem actual_row_16998 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 520 + (-2) * fullVal Q 502 + 10 * fullVal Q 521 + 10 * fullVal Q 4438 + (-20) * fullVal Q 503) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_16998 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4382) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4594 Q hQ hE
    simp only [fullVal_502, fullVal_520, fullVal_4382, fullVal_4383, fullVal_4438, fullVal_4439]
    omega
  · have hs := SourceRows.row_4597 Q hQ hE
    simp only [fullVal_503, fullVal_521, fullVal_4383, fullVal_4384, fullVal_4439, fullVal_4440]
    omega
  · exact hf.f4439
  · exact hf.f4384
  · exact hf.f4440

theorem actual_row_17106 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 517 + 1 * fullVal Q 536 + 10 * fullVal Q 537 + 10 * fullVal Q 4545 + (-11) * fullVal Q 518 + 99 * fullVal Q 4546 + (-100) * fullVal Q 520 + 100 * fullVal Q 538 + (-100) * fullVal Q 4548 + (-110) * fullVal Q 519 + 990 * fullVal Q 4547 + 1000 * fullVal Q 4493) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17106 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4490) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4754 Q hQ hE
    simp only [fullVal_517, fullVal_518, fullVal_536, fullVal_4490, fullVal_4491, fullVal_4545, fullVal_4546]
    omega
  · have hs := SourceRows.row_4757 Q hQ hE
    simp only [fullVal_518, fullVal_519, fullVal_537, fullVal_4491, fullVal_4492, fullVal_4546, fullVal_4547]
    omega
  · have hs := SourceRows.row_4760 Q hQ hE
    simp only [fullVal_519, fullVal_520, fullVal_538, fullVal_4492, fullVal_4493, fullVal_4547, fullVal_4548]
    omega

theorem actual_row_17107 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 518 + 1 * fullVal Q 537 + (-10) * fullVal Q 520 + 10 * fullVal Q 538 + 10 * fullVal Q 4546 + (-10) * fullVal Q 4548 + (-11) * fullVal Q 519 + 99 * fullVal Q 4547 + 100 * fullVal Q 4493) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17107 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4491) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4757 Q hQ hE
    simp only [fullVal_518, fullVal_519, fullVal_537, fullVal_4491, fullVal_4492, fullVal_4546, fullVal_4547]
    omega
  · have hs := SourceRows.row_4760 Q hQ hE
    simp only [fullVal_519, fullVal_520, fullVal_538, fullVal_4492, fullVal_4493, fullVal_4547, fullVal_4548]
    omega

theorem actual_row_17108 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 519 + (-1) * fullVal Q 520 + 1 * fullVal Q 538 + (-1) * fullVal Q 4548 + 10 * fullVal Q 4493 + 10 * fullVal Q 4547) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17108 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4492) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4760 Q hQ hE
    simp only [fullVal_519, fullVal_520, fullVal_538, fullVal_4492, fullVal_4493, fullVal_4547, fullVal_4548]
    omega

theorem actual_row_17219 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 557 + (-2) * fullVal Q 539) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17219 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4603) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_4928 Q hQ hE
    simp only [fullVal_539, fullVal_557, fullVal_4603, fullVal_4604, fullVal_4659, fullVal_4660]
    omega
  · exact hf.f4604
  · exact hf.f4660
  · exact hf.f4659

theorem actual_row_17327 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + (-1) * fullVal Q 554 + 1 * fullVal Q 572 + (-10) * fullVal Q 556 + 10 * fullVal Q 573 + 10 * fullVal Q 4766 + (-10) * fullVal Q 4768 + (-11) * fullVal Q 555 + 99 * fullVal Q 4767 + 100 * fullVal Q 4713) [(0, 1)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17327 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4711) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_5088 Q hQ hE
    simp only [fullVal_554, fullVal_555, fullVal_572, fullVal_4711, fullVal_4712, fullVal_4766, fullVal_4767]
    omega
  · have hs := SourceRows.row_5091 Q hQ hE
    simp only [fullVal_555, fullVal_556, fullVal_573, fullVal_4712, fullVal_4713, fullVal_4767, fullVal_4768]
    omega

theorem actual_row_17440 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 593 + (-2) * fullVal Q 557 + (-2) * fullVal Q 4714 + 20 * fullVal Q 4769) [(2, 3)] := by
  have ho := actual_original_facts Q hQ hE
  have hf := N76NarrowedWitness.fixed_carries (fullVal Q) ho
  apply N76Projected.row_17440 (fullVal Q)
  · have hb := fullVal_carry_bounds Q hE (j := 4824) (by decide)
    exact ⟨(0, 1), by simp, by omega, by omega⟩
  · have hs := SourceRows.row_5262 Q hQ hE
    simp only [fullVal_575, fullVal_593, fullVal_4824, fullVal_4825, fullVal_4880, fullVal_4881]
    omega
  · have hs := SourceRows.row_5097 Q hQ hE
    simp only [fullVal_557, fullVal_575, fullVal_4714, fullVal_4715, fullVal_4769, fullVal_4770]
    omega
  · exact hf.f4825
  · exact hf.f4881
  · exact hf.f4880
  · exact hf.f4715
  · exact hf.f4770

theorem actual_row_3432 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 376 + 1 * fullVal Q 3667 + (-10) * fullVal Q 3666) [(0, 9)] := by
  have hlen : (edge Q 20).J.length = 21 :=
    source_length Q 20 (by decide) (hQ 20 (by decide))
  have hv : (edge Q 20).V.length = 3 := by change (pieces 20).V.length = 3; decide
  have hs := source_high_interval Q 20 40 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 20 40 + highAt Q 20 41 - 10 * highAt Q 20 40 ∧ coefficientAt Q 20 40 + highAt Q 20 41 - 10 * highAt Q 20 40 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_376, fullVal_3666, fullVal_3667] <;> omega

theorem actual_row_4097 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 448 + 1 * fullVal Q 4108 + (-10) * fullVal Q 4107) [(0, 9)] := by
  have hlen : (edge Q 24).J.length = 21 :=
    source_length Q 24 (by decide) (hQ 24 (by decide))
  have hv : (edge Q 24).V.length = 3 := by change (pieces 24).V.length = 3; decide
  have hs := source_high_interval Q 24 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 24 41 + highAt Q 24 42 - 10 * highAt Q 24 41 ∧ coefficientAt Q 24 41 + highAt Q 24 42 - 10 * highAt Q 24 41 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_448, fullVal_4107, fullVal_4108] <;> omega

theorem actual_row_4425 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 483 + 1 * fullVal Q 4328 + (-10) * fullVal Q 4327) [(0, 9)] := by
  have hlen : (edge Q 26).J.length = 21 :=
    source_length Q 26 (by decide) (hQ 26 (by decide))
  have hv : (edge Q 26).V.length = 3 := by change (pieces 26).V.length = 3; decide
  have hs := source_high_interval Q 26 40 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 26 40 + highAt Q 26 41 - 10 * highAt Q 26 40 ∧ coefficientAt Q 26 40 + highAt Q 26 41 - 10 * highAt Q 26 40 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_483, fullVal_4327, fullVal_4328] <;> omega

theorem actual_row_4756 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 519 + 1 * fullVal Q 4548 + (-10) * fullVal Q 4547) [(0, 9)] := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have hs := source_high_interval Q 28 40 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 40 + highAt Q 28 41 - 10 * highAt Q 28 40 ∧ coefficientAt Q 28 40 + highAt Q 28 41 - 10 * highAt Q 28 40 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_519, fullVal_4547, fullVal_4548] <;> omega

theorem actual_row_4759 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 520 + 1 * fullVal Q 4549 + (-10) * fullVal Q 4548) [(0, 9)] := by
  have hlen : (edge Q 28).J.length = 21 :=
    source_length Q 28 (by decide) (hQ 28 (by decide))
  have hv : (edge Q 28).V.length = 3 := by change (pieces 28).V.length = 3; decide
  have hs := source_high_interval Q 28 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 28 41 + highAt Q 28 42 - 10 * highAt Q 28 41 ∧ coefficientAt Q 28 41 + highAt Q 28 42 - 10 * highAt Q 28 41 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_520, fullVal_4548, fullVal_4549] <;> omega

theorem actual_row_5090 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 556 + 1 * fullVal Q 4769 + (-10) * fullVal Q 4768) [(0, 9)] := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hv : (edge Q 30).V.length = 3 := by change (pieces 30).V.length = 3; decide
  have hs := source_high_interval Q 30 41 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 30 41 + highAt Q 30 42 - 10 * highAt Q 30 41 ∧ coefficientAt Q 30 41 + highAt Q 30 42 - 10 * highAt Q 30 41 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_556, fullVal_4768, fullVal_4769] <;> omega

theorem actual_row_5092 (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    Covered (0 + 1 * fullVal Q 557 + 1 * fullVal Q 4713 + (-10) * fullVal Q 4714) [(0, 9)] := by
  have hlen : (edge Q 30).J.length = 21 :=
    source_length Q 30 (by decide) (hQ 30 (by decide))
  have hv : (edge Q 30).V.length = 3 := by change (pieces 30).V.length = 3; decide
  have hs := source_low_interval Q 30 42 (by decide)
    (by simp only [List.length_append, hlen, hv]; decide)
  change 0 ≤ coefficientAt Q 30 42 + lowAt Q 30 42 - 10 * lowAt Q 30 43 ∧ coefficientAt Q 30 42 + lowAt Q 30 42 - 10 * lowAt Q 30 43 ≤ 9 at hs
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;>
    dsimp only <;> simp only [fullVal_557, fullVal_4713, fullVal_4714] <;> omega

end N76PhysicalBridge
