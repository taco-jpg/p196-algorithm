import P196.Boundaries.Seam76.Leaf162Checked.IntervalCertificate

/-! Exact affine consequences for the 31 saved N76 projected rows.
Original model SHA256: ff1c08f1f6ee6d1d571bd7b21ff60ac7ecb58ef40d752768483ff07aa501b4b3
Saved projection SHA256: ac42ae6f64e7506eca58f53f8fbe258ad36072bfae2abdf4330dc337238ca2ec
These theorems discharge the algebraic projection step. Their hypotheses
are literal original model rows and explicitly listed fixed carry values.
The physical edge-to-original-row and narrowed-domain implications are
separate obligations; no physical extraction is assumed proved here. -/

namespace N76Projected
open N76IntervalCertificate

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/- Saved row 3436: original row plus 10 times row 3439; equality RHS shift 50, fixed-value shift 90. -/
theorem row_3436 (x : Nat → Int)
    (h3436 : Covered (0 + (-1) * x 376 + (-1) * x 377 + 1 * x 395 + (-1) * x 3611 + 10 * x 3612 + 10 * x 3666 + (-1) * x 3667) [(0, 0)])
    (h3439 : 0 + (-1) * x 377 + (-1) * x 3612 + 10 * x 3613 + 10 * x 3667 + (-1) * x 3668 = 5)
    (f3613 : x 3613 = 1)
    (f3668 : x 3668 = 1)
    : Covered (0 + (-1) * x 376 + 1 * x 395 + (-1) * x 3611 + 10 * x 3666 + (-11) * x 377 + 99 * x 3667) [((-40), (-40))] := by
  obtain ⟨r, hr, hl, hu⟩ := h3436
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-40), (-40)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_3436

/- Saved row 3590: original row plus -10 times row 3595, -100 times row 3598, -1000 times row 3601; equality RHS shift 0, fixed-value shift 0. -/
theorem row_3590 (x : Nat → Int)
    (h3590 : Covered (0 + 1 * x 392 + 1 * x 3718 + (-10) * x 3719) [(0, 9)])
    (h3595 : 0 + (-2) * x 393 + 1 * x 411 + (-1) * x 3719 + 10 * x 3720 + 10 * x 3775 + (-1) * x 3776 = 0)
    (h3598 : 0 + (-2) * x 394 + 1 * x 412 + (-1) * x 3720 + 10 * x 3721 + 10 * x 3776 + (-1) * x 3777 = 0)
    (h3601 : 0 + (-2) * x 395 + 1 * x 413 + (-1) * x 3721 + 10 * x 3722 + 10 * x 3777 + (-1) * x 3778 = 0)
    (f3777 : x 3777 = 0)
    (f3722 : x 3722 = 0)
    (f3778 : x 3778 = 0)
    : Covered (0 + 1 * x 392 + 1 * x 3718 + (-10) * x 411 + 20 * x 393 + (-100) * x 412 + (-100) * x 3775 + 200 * x 394 + (-990) * x 3776 + (-1000) * x 413 + 2000 * x 395) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h3590
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_3590

/- Saved row 3766: original row plus ; equality RHS shift 0, fixed-value shift 1. -/
theorem row_3766 (x : Nat → Int)
    (h3766 : Covered (0 + 1 * x 413 + (-10) * x 3887 + 1 * x 3888) [(0, 9)])
    (f3888 : x 3888 = 1)
    : Covered (0 + 1 * x 413 + (-10) * x 3887) [((-1), 8)] := by
  obtain ⟨r, hr, hl, hu⟩ := h3766
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-1), 8), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_3766

/- Saved row 4101: original row plus 10 times row 4104; equality RHS shift 50, fixed-value shift 90. -/
theorem row_4101 (x : Nat → Int)
    (h4101 : Covered (0 + (-1) * x 448 + (-1) * x 449 + 1 * x 467 + (-1) * x 4052 + 10 * x 4053 + 10 * x 4107 + (-1) * x 4108) [(0, 0)])
    (h4104 : 0 + (-1) * x 449 + (-1) * x 4053 + 10 * x 4054 + 10 * x 4108 + (-1) * x 4109 = 5)
    (f4054 : x 4054 = 1)
    (f4109 : x 4109 = 1)
    : Covered (0 + (-1) * x 448 + 1 * x 467 + (-1) * x 4052 + 10 * x 4107 + (-11) * x 449 + 99 * x 4108) [((-40), (-40))] := by
  obtain ⟨r, hr, hl, hu⟩ := h4101
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-40), (-40)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4101

/- Saved row 4255: original row plus -10 times row 4260, -100 times row 4263, -1000 times row 4266, -100 times row 4432, -1000 times row 4435; equality RHS shift -8000, fixed-value shift -9000. -/
theorem row_4255 (x : Nat → Int)
    (h4255 : Covered (0 + 1 * x 464 + 1 * x 4160 + (-10) * x 4161) [(0, 9)])
    (h4260 : 0 + (-2) * x 465 + 1 * x 483 + (-1) * x 4161 + 10 * x 4162 + 10 * x 4217 + (-1) * x 4218 = 0)
    (h4263 : 0 + (-2) * x 466 + 1 * x 484 + (-1) * x 4162 + 10 * x 4163 + 10 * x 4218 + (-1) * x 4219 = 0)
    (h4266 : 0 + (-2) * x 467 + 1 * x 485 + (-1) * x 4163 + 10 * x 4164 + 10 * x 4219 + (-1) * x 4220 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4219 : x 4219 = 0)
    (f4164 : x 4164 = 0)
    (f4220 : x 4220 = 0)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + 1 * x 464 + 1 * x 4160 + (-10) * x 483 + 20 * x 465 + 100 * x 485 + (-100) * x 503 + (-100) * x 4217 + 100 * x 4273 + 200 * x 466 + (-990) * x 4218 + (-1000) * x 4328 + 2000 * x 467 + (-9900) * x 4329) [(1000, 1009)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4255
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(1000, 1009), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4255

/- Saved row 4261: original row plus 1 times row 4263, 1 times row 4432, 10 times row 4435; equality RHS shift 80, fixed-value shift 90. -/
theorem row_4261 (x : Nat → Int)
    (h4261 : Covered (0 + 1 * x 466 + 1 * x 4162 + (-10) * x 4163) [(0, 9)])
    (h4263 : 0 + (-2) * x 466 + 1 * x 484 + (-1) * x 4162 + 10 * x 4163 + 10 * x 4218 + (-1) * x 4219 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4219 : x 4219 = 0)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + (-1) * x 466 + 1 * x 503 + (-1) * x 4273 + 10 * x 4218 + 10 * x 4328 + (-11) * x 485 + 99 * x 4329) [((-10), (-1))] := by
  obtain ⟨r, hr, hl, hu⟩ := h4261
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-10), (-1)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4261

/- Saved row 4262: original row plus ; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4262 (x : Nat → Int)
    (h4262 : Covered (0 + 1 * x 466 + (-10) * x 4218 + 1 * x 4219) [(0, 9)])
    (f4219 : x 4219 = 0)
    : Covered (0 + 1 * x 466 + (-10) * x 4218) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4262
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4262

/- Saved row 4427: original row plus 1 times row 4429; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4427 (x : Nat → Int)
    (h4427 : Covered (0 + 1 * x 484 + 1 * x 4272 + (-10) * x 4273) [(0, 9)])
    (h4429 : 0 + (-1) * x 483 + (-1) * x 484 + 1 * x 502 + (-1) * x 4272 + 10 * x 4273 + 10 * x 4327 + (-1) * x 4328 = 0)
    : Covered (0 + (-1) * x 483 + 1 * x 502 + (-1) * x 4328 + 10 * x 4327) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4427
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4427

/- Saved row 4586: original row plus -10 times row 4591, -100 times row 4594, -1000 times row 4597; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4586 (x : Nat → Int)
    (h4586 : Covered (0 + 1 * x 500 + 1 * x 4380 + (-10) * x 4381) [(0, 9)])
    (h4591 : 0 + (-2) * x 501 + 1 * x 519 + (-1) * x 4381 + 10 * x 4382 + 10 * x 4437 + (-1) * x 4438 = 0)
    (h4594 : 0 + (-2) * x 502 + 1 * x 520 + (-1) * x 4382 + 10 * x 4383 + 10 * x 4438 + (-1) * x 4439 = 0)
    (h4597 : 0 + (-2) * x 503 + 1 * x 521 + (-1) * x 4383 + 10 * x 4384 + 10 * x 4439 + (-1) * x 4440 = 0)
    (f4439 : x 4439 = 0)
    (f4384 : x 4384 = 0)
    (f4440 : x 4440 = 0)
    : Covered (0 + 1 * x 500 + 1 * x 4380 + (-10) * x 519 + 20 * x 501 + (-100) * x 520 + (-100) * x 4437 + 200 * x 502 + (-990) * x 4438 + (-1000) * x 521 + 2000 * x 503) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4586
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4586

/- Saved row 4588: original row plus 10 times row 4591, 100 times row 4594, 1000 times row 4597; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4588 (x : Nat → Int)
    (h4588 : Covered (0 + (-2) * x 500 + 1 * x 518 + (-1) * x 4380 + 10 * x 4381 + 10 * x 4436 + (-1) * x 4437) [(0, 0)])
    (h4591 : 0 + (-2) * x 501 + 1 * x 519 + (-1) * x 4381 + 10 * x 4382 + 10 * x 4437 + (-1) * x 4438 = 0)
    (h4594 : 0 + (-2) * x 502 + 1 * x 520 + (-1) * x 4382 + 10 * x 4383 + 10 * x 4438 + (-1) * x 4439 = 0)
    (h4597 : 0 + (-2) * x 503 + 1 * x 521 + (-1) * x 4383 + 10 * x 4384 + 10 * x 4439 + (-1) * x 4440 = 0)
    (f4439 : x 4439 = 0)
    (f4384 : x 4384 = 0)
    (f4440 : x 4440 = 0)
    : Covered (0 + 1 * x 518 + (-1) * x 4380 + (-2) * x 500 + 10 * x 519 + 10 * x 4436 + (-20) * x 501 + 99 * x 4437 + 100 * x 520 + (-200) * x 502 + 990 * x 4438 + 1000 * x 521 + (-2000) * x 503) [(0, 0)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4588
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 0), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4588

/- Saved row 4593: original row plus ; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4593 (x : Nat → Int)
    (h4593 : Covered (0 + 1 * x 502 + (-10) * x 4438 + 1 * x 4439) [(0, 9)])
    (f4439 : x 4439 = 0)
    : Covered (0 + 1 * x 502 + (-10) * x 4438) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4593
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4593

/- Saved row 4749: original row plus -10 times row 4754, -100 times row 4757, -1000 times row 4760; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4749 (x : Nat → Int)
    (h4749 : Covered (0 + 1 * x 517 + 1 * x 4489 + (-10) * x 4490) [(0, 9)])
    (h4754 : 0 + (-1) * x 517 + (-1) * x 518 + 1 * x 536 + (-1) * x 4490 + 10 * x 4491 + 10 * x 4545 + (-1) * x 4546 = 0)
    (h4757 : 0 + (-1) * x 518 + (-1) * x 519 + 1 * x 537 + (-1) * x 4491 + 10 * x 4492 + 10 * x 4546 + (-1) * x 4547 = 0)
    (h4760 : 0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4492 + 10 * x 4493 + 10 * x 4547 + (-1) * x 4548 = 0)
    : Covered (0 + 1 * x 4489 + (-10) * x 536 + 11 * x 517 + (-100) * x 537 + (-100) * x 4545 + 110 * x 518 + (-990) * x 4546 + 1000 * x 520 + (-1000) * x 538 + 1000 * x 4548 + 1100 * x 519 + (-9900) * x 4547 + (-10000) * x 4493) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4749
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4749

/- Saved row 4758: original row plus 1 times row 4760; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4758 (x : Nat → Int)
    (h4758 : Covered (0 + 1 * x 520 + 1 * x 4492 + (-10) * x 4493) [(0, 9)])
    (h4760 : 0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4492 + 10 * x 4493 + 10 * x 4547 + (-1) * x 4548 = 0)
    : Covered (0 + (-1) * x 519 + 1 * x 538 + (-1) * x 4548 + 10 * x 4547) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4758
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4758

/- Saved row 4763: original row plus 10 times row 4766; equality RHS shift -10, fixed-value shift 0. -/
theorem row_4763 (x : Nat → Int)
    (h4763 : Covered (0 + (-1) * x 520 + (-1) * x 521 + 1 * x 539 + (-1) * x 4493 + 10 * x 4494 + 10 * x 4548 + (-1) * x 4549) [(0, 0)])
    (h4766 : 0 + (-1) * x 521 + (-1) * x 4494 + 10 * x 4495 + 10 * x 4549 + (-1) * x 4550 = (-1))
    (f4495 : x 4495 = 0)
    (f4550 : x 4550 = 0)
    : Covered (0 + (-1) * x 520 + 1 * x 539 + (-1) * x 4493 + 10 * x 4548 + (-11) * x 521 + 99 * x 4549) [((-10), (-10))] := by
  obtain ⟨r, hr, hl, hu⟩ := h4763
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-10), (-10)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4763

/- Saved row 4920: original row plus -10 times row 4925, -100 times row 4928; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4920 (x : Nat → Int)
    (h4920 : Covered (0 + 1 * x 537 + 1 * x 4601 + (-10) * x 4602) [(0, 9)])
    (h4925 : 0 + (-2) * x 538 + 1 * x 556 + (-1) * x 4602 + 10 * x 4603 + 10 * x 4658 + (-1) * x 4659 = 0)
    (h4928 : 0 + (-2) * x 539 + 1 * x 557 + (-1) * x 4603 + 10 * x 4604 + 10 * x 4659 + (-1) * x 4660 = 0)
    (f4659 : x 4659 = 0)
    (f4604 : x 4604 = 0)
    (f4660 : x 4660 = 0)
    : Covered (0 + 1 * x 537 + 1 * x 4601 + (-10) * x 556 + 20 * x 538 + (-100) * x 557 + (-100) * x 4658 + 200 * x 539) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4920
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4920

/- Saved row 4922: original row plus 10 times row 4925, 100 times row 4928; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4922 (x : Nat → Int)
    (h4922 : Covered (0 + (-2) * x 537 + 1 * x 555 + (-1) * x 4601 + 10 * x 4602 + 10 * x 4657 + (-1) * x 4658) [(0, 0)])
    (h4925 : 0 + (-2) * x 538 + 1 * x 556 + (-1) * x 4602 + 10 * x 4603 + 10 * x 4658 + (-1) * x 4659 = 0)
    (h4928 : 0 + (-2) * x 539 + 1 * x 557 + (-1) * x 4603 + 10 * x 4604 + 10 * x 4659 + (-1) * x 4660 = 0)
    (f4659 : x 4659 = 0)
    (f4604 : x 4604 = 0)
    (f4660 : x 4660 = 0)
    : Covered (0 + 1 * x 555 + (-1) * x 4601 + (-2) * x 537 + 10 * x 556 + 10 * x 4657 + (-20) * x 538 + 99 * x 4658 + 100 * x 557 + (-200) * x 539) [(0, 0)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4922
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 0), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4922

/- Saved row 4924: original row plus ; equality RHS shift 0, fixed-value shift 0. -/
theorem row_4924 (x : Nat → Int)
    (h4924 : Covered (0 + 1 * x 538 + (-10) * x 4658 + 1 * x 4659) [(0, 9)])
    (f4659 : x 4659 = 0)
    : Covered (0 + 1 * x 538 + (-10) * x 4658) [(0, 9)] := by
  obtain ⟨r, hr, hl, hu⟩ := h4924
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 9), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_4924

/- Saved row 5093: original row plus ; equality RHS shift 0, fixed-value shift 1. -/
theorem row_5093 (x : Nat → Int)
    (h5093 : Covered (0 + 1 * x 557 + (-10) * x 4769 + 1 * x 4770) [(0, 9)])
    (f4770 : x 4770 = 1)
    : Covered (0 + 1 * x 557 + (-10) * x 4769) [((-1), 8)] := by
  obtain ⟨r, hr, hl, hu⟩ := h5093
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-1), 8), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_5093

/- Saved row 5254: original row plus -10 times row 5259, -100 times row 5262, -200 times row 5097, -20 times row 5094; equality RHS shift -2000, fixed-value shift -1800. -/
theorem row_5254 (x : Nat → Int)
    (h5254 : Covered (0 + 1 * x 573 + 1 * x 4822 + (-10) * x 4823) [(0, 9)])
    (h5259 : 0 + (-2) * x 574 + 1 * x 592 + (-1) * x 4823 + 10 * x 4824 + 10 * x 4879 + (-1) * x 4880 = 0)
    (h5262 : 0 + (-2) * x 575 + 1 * x 593 + (-1) * x 4824 + 10 * x 4825 + 10 * x 4880 + (-1) * x 4881 = 0)
    (h5097 : 0 + (-1) * x 557 + 1 * x 575 + (-1) * x 4714 + 10 * x 4715 + 10 * x 4769 + (-1) * x 4770 = 10)
    (h5094 : 0 + (-1) * x 556 + (-1) * x 557 + 1 * x 574 + (-1) * x 4713 + 10 * x 4714 + 10 * x 4768 + (-1) * x 4769 = 0)
    (f4880 : x 4880 = 0)
    (f4825 : x 4825 = 0)
    (f4881 : x 4881 = 0)
    (f4715 : x 4715 = 1)
    (f4770 : x 4770 = 1)
    : Covered (0 + 1 * x 573 + 1 * x 4822 + (-10) * x 592 + 20 * x 556 + 20 * x 4713 + (-100) * x 593 + (-100) * x 4879 + (-200) * x 4768 + 220 * x 557 + (-1980) * x 4769) [((-200), (-191))] := by
  obtain ⟨r, hr, hl, hu⟩ := h5254
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-200), (-191)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_5254

/- Saved row 13191: original row plus -1 times row 5097; equality RHS shift -10, fixed-value shift -9. -/
theorem row_13191 (x : Nat → Int)
    (h13191 : Covered (0 + 1 * x 575) [(0, 0), (5, 5)])
    (h5097 : 0 + (-1) * x 557 + 1 * x 575 + (-1) * x 4714 + 10 * x 4715 + 10 * x 4769 + (-1) * x 4770 = 10)
    (f4715 : x 4715 = 1)
    (f4770 : x 4770 = 1)
    : Covered (0 + 1 * x 557 + 1 * x 4714 + (-10) * x 4769) [((-1), (-1)), (4, 4)] := by
  obtain ⟨r, hr, hl, hu⟩ := h13191
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine ⟨((-1), (-1)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
  · refine ⟨(4, 4), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_13191

/- Saved row 16777: original row plus 1 times row 4260, 10 times row 4263, 100 times row 4266, 10 times row 4432, 100 times row 4435; equality RHS shift 800, fixed-value shift 900. -/
theorem row_16777 (x : Nat → Int)
    (h16777 : Covered (0 + 1 * x 4161) [(0, 1)])
    (h4260 : 0 + (-2) * x 465 + 1 * x 483 + (-1) * x 4161 + 10 * x 4162 + 10 * x 4217 + (-1) * x 4218 = 0)
    (h4263 : 0 + (-2) * x 466 + 1 * x 484 + (-1) * x 4162 + 10 * x 4163 + 10 * x 4218 + (-1) * x 4219 = 0)
    (h4266 : 0 + (-2) * x 467 + 1 * x 485 + (-1) * x 4163 + 10 * x 4164 + 10 * x 4219 + (-1) * x 4220 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4219 : x 4219 = 0)
    (f4164 : x 4164 = 0)
    (f4220 : x 4220 = 0)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + 1 * x 483 + (-2) * x 465 + (-10) * x 485 + 10 * x 503 + 10 * x 4217 + (-10) * x 4273 + (-20) * x 466 + 99 * x 4218 + 100 * x 4328 + (-200) * x 467 + 990 * x 4329) [((-100), (-99))] := by
  obtain ⟨r, hr, hl, hu⟩ := h16777
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-100), (-99)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_16777

/- Saved row 16778: original row plus 1 times row 4263, 10 times row 4266, 1 times row 4432, 10 times row 4435; equality RHS shift 80, fixed-value shift 90. -/
theorem row_16778 (x : Nat → Int)
    (h16778 : Covered (0 + 1 * x 4162) [(0, 1)])
    (h4263 : 0 + (-2) * x 466 + 1 * x 484 + (-1) * x 4162 + 10 * x 4163 + 10 * x 4218 + (-1) * x 4219 = 0)
    (h4266 : 0 + (-2) * x 467 + 1 * x 485 + (-1) * x 4163 + 10 * x 4164 + 10 * x 4219 + (-1) * x 4220 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4219 : x 4219 = 0)
    (f4164 : x 4164 = 0)
    (f4220 : x 4220 = 0)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + (-2) * x 466 + 10 * x 4218 + 10 * x 4328 + (-20) * x 467 + 99 * x 4329) [((-10), (-9))] := by
  obtain ⟨r, hr, hl, hu⟩ := h16778
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨((-10), (-9)), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_16778

/- Saved row 16887: original row plus 1 times row 4426, 10 times row 4429, -10 times row 4432, -100 times row 4435; equality RHS shift -800, fixed-value shift -900. -/
theorem row_16887 (x : Nat → Int)
    (h16887 : Covered (0 + 1 * x 4271) [(0, 1)])
    (h4426 : 0 + (-1) * x 482 + (-1) * x 483 + 1 * x 501 + (-1) * x 4271 + 10 * x 4272 + 10 * x 4326 + (-1) * x 4327 = 0)
    (h4429 : 0 + (-1) * x 483 + (-1) * x 484 + 1 * x 502 + (-1) * x 4272 + 10 * x 4273 + 10 * x 4327 + (-1) * x 4328 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + (-1) * x 482 + 1 * x 501 + 10 * x 502 + (-10) * x 503 + 10 * x 4326 + (-11) * x 483 + 99 * x 4327 + 110 * x 485 + 110 * x 4273 + (-110) * x 4328 + (-990) * x 4329) [(100, 101)] := by
  obtain ⟨r, hr, hl, hu⟩ := h16887
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(100, 101), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_16887

/- Saved row 16888: original row plus 1 times row 4429, -1 times row 4432, -10 times row 4435; equality RHS shift -80, fixed-value shift -90. -/
theorem row_16888 (x : Nat → Int)
    (h16888 : Covered (0 + 1 * x 4272) [(0, 1)])
    (h4429 : 0 + (-1) * x 483 + (-1) * x 484 + 1 * x 502 + (-1) * x 4272 + 10 * x 4273 + 10 * x 4327 + (-1) * x 4328 = 0)
    (h4432 : 0 + (-1) * x 484 + (-1) * x 485 + 1 * x 503 + (-1) * x 4273 + 10 * x 4274 + 10 * x 4328 + (-1) * x 4329 = 0)
    (h4435 : 0 + (-1) * x 485 + (-1) * x 4274 + 10 * x 4275 + 10 * x 4329 + (-1) * x 4330 = 8)
    (f4275 : x 4275 = 1)
    (f4330 : x 4330 = 1)
    : Covered (0 + (-1) * x 483 + 1 * x 502 + (-1) * x 503 + 10 * x 4327 + 11 * x 485 + 11 * x 4273 + (-11) * x 4328 + (-99) * x 4329) [(10, 11)] := by
  obtain ⟨r, hr, hl, hu⟩ := h16888
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(10, 11), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_16888

/- Saved row 16998: original row plus 1 times row 4594, 10 times row 4597; equality RHS shift 0, fixed-value shift 0. -/
theorem row_16998 (x : Nat → Int)
    (h16998 : Covered (0 + 1 * x 4382) [(0, 1)])
    (h4594 : 0 + (-2) * x 502 + 1 * x 520 + (-1) * x 4382 + 10 * x 4383 + 10 * x 4438 + (-1) * x 4439 = 0)
    (h4597 : 0 + (-2) * x 503 + 1 * x 521 + (-1) * x 4383 + 10 * x 4384 + 10 * x 4439 + (-1) * x 4440 = 0)
    (f4439 : x 4439 = 0)
    (f4384 : x 4384 = 0)
    (f4440 : x 4440 = 0)
    : Covered (0 + 1 * x 520 + (-2) * x 502 + 10 * x 521 + 10 * x 4438 + (-20) * x 503) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h16998
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_16998

/- Saved row 17106: original row plus 1 times row 4754, 10 times row 4757, 100 times row 4760; equality RHS shift 0, fixed-value shift 0. -/
theorem row_17106 (x : Nat → Int)
    (h17106 : Covered (0 + 1 * x 4490) [(0, 1)])
    (h4754 : 0 + (-1) * x 517 + (-1) * x 518 + 1 * x 536 + (-1) * x 4490 + 10 * x 4491 + 10 * x 4545 + (-1) * x 4546 = 0)
    (h4757 : 0 + (-1) * x 518 + (-1) * x 519 + 1 * x 537 + (-1) * x 4491 + 10 * x 4492 + 10 * x 4546 + (-1) * x 4547 = 0)
    (h4760 : 0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4492 + 10 * x 4493 + 10 * x 4547 + (-1) * x 4548 = 0)
    : Covered (0 + (-1) * x 517 + 1 * x 536 + 10 * x 537 + 10 * x 4545 + (-11) * x 518 + 99 * x 4546 + (-100) * x 520 + 100 * x 538 + (-100) * x 4548 + (-110) * x 519 + 990 * x 4547 + 1000 * x 4493) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17106
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17106

/- Saved row 17107: original row plus 1 times row 4757, 10 times row 4760; equality RHS shift 0, fixed-value shift 0. -/
theorem row_17107 (x : Nat → Int)
    (h17107 : Covered (0 + 1 * x 4491) [(0, 1)])
    (h4757 : 0 + (-1) * x 518 + (-1) * x 519 + 1 * x 537 + (-1) * x 4491 + 10 * x 4492 + 10 * x 4546 + (-1) * x 4547 = 0)
    (h4760 : 0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4492 + 10 * x 4493 + 10 * x 4547 + (-1) * x 4548 = 0)
    : Covered (0 + (-1) * x 518 + 1 * x 537 + (-10) * x 520 + 10 * x 538 + 10 * x 4546 + (-10) * x 4548 + (-11) * x 519 + 99 * x 4547 + 100 * x 4493) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17107
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17107

/- Saved row 17108: original row plus 1 times row 4760; equality RHS shift 0, fixed-value shift 0. -/
theorem row_17108 (x : Nat → Int)
    (h17108 : Covered (0 + 1 * x 4492) [(0, 1)])
    (h4760 : 0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4492 + 10 * x 4493 + 10 * x 4547 + (-1) * x 4548 = 0)
    : Covered (0 + (-1) * x 519 + (-1) * x 520 + 1 * x 538 + (-1) * x 4548 + 10 * x 4493 + 10 * x 4547) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17108
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17108

/- Saved row 17219: original row plus 1 times row 4928; equality RHS shift 0, fixed-value shift 0. -/
theorem row_17219 (x : Nat → Int)
    (h17219 : Covered (0 + 1 * x 4603) [(0, 1)])
    (h4928 : 0 + (-2) * x 539 + 1 * x 557 + (-1) * x 4603 + 10 * x 4604 + 10 * x 4659 + (-1) * x 4660 = 0)
    (f4604 : x 4604 = 0)
    (f4660 : x 4660 = 0)
    (f4659 : x 4659 = 0)
    : Covered (0 + 1 * x 557 + (-2) * x 539) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17219
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17219

/- Saved row 17327: original row plus 1 times row 5088, 10 times row 5091; equality RHS shift 0, fixed-value shift 0. -/
theorem row_17327 (x : Nat → Int)
    (h17327 : Covered (0 + 1 * x 4711) [(0, 1)])
    (h5088 : 0 + (-1) * x 554 + (-1) * x 555 + 1 * x 572 + (-1) * x 4711 + 10 * x 4712 + 10 * x 4766 + (-1) * x 4767 = 0)
    (h5091 : 0 + (-1) * x 555 + (-1) * x 556 + 1 * x 573 + (-1) * x 4712 + 10 * x 4713 + 10 * x 4767 + (-1) * x 4768 = 0)
    : Covered (0 + (-1) * x 554 + 1 * x 572 + (-10) * x 556 + 10 * x 573 + 10 * x 4766 + (-10) * x 4768 + (-11) * x 555 + 99 * x 4767 + 100 * x 4713) [(0, 1)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17327
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(0, 1), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17327

/- Saved row 17440: original row plus 1 times row 5262, 2 times row 5097; equality RHS shift 20, fixed-value shift 18. -/
theorem row_17440 (x : Nat → Int)
    (h17440 : Covered (0 + 1 * x 4824) [(0, 1)])
    (h5262 : 0 + (-2) * x 575 + 1 * x 593 + (-1) * x 4824 + 10 * x 4825 + 10 * x 4880 + (-1) * x 4881 = 0)
    (h5097 : 0 + (-1) * x 557 + 1 * x 575 + (-1) * x 4714 + 10 * x 4715 + 10 * x 4769 + (-1) * x 4770 = 10)
    (f4825 : x 4825 = 0)
    (f4881 : x 4881 = 0)
    (f4880 : x 4880 = 0)
    (f4715 : x 4715 = 1)
    (f4770 : x 4770 = 1)
    : Covered (0 + 1 * x 593 + (-2) * x 557 + (-2) * x 4714 + 20 * x 4769) [(2, 3)] := by
  obtain ⟨r, hr, hl, hu⟩ := h17440
  simp only [List.mem_singleton] at hr
  subst r
  refine ⟨(2, 3), by simp, ?_, ?_⟩ <;> dsimp at * <;> omega
#print axioms row_17440

end N76Projected
