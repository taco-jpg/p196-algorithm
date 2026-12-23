import Std

/-! Fixed N76 algebraic witnesses for the sixteen saved baseline domains.
Every hypothesis is an unchanged original integer-model row or its original
coefficient/carry bound. No narrowed-domain premise, projected row, modular
probe, or search result is assumed. The interpretation of these additional
indexed facts as actual physical quantities is a separate bridge obligation. -/
namespace N76NarrowedWitness
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def coefficientIDs : List Nat := [376, 377, 395, 413, 431, 448, 449, 466, 467, 484, 485, 503, 520, 521, 539, 557, 575, 592, 593, 611, 629]
def carryIDs : List Nat := [3611, 3612, 3613, 3666, 3667, 3668, 3669, 3721, 3722, 3723, 3777, 3778, 3779, 3832, 3833, 3887, 3888, 3889, 3942, 3943, 3944, 3998, 3999, 4000, 4052, 4053, 4054, 4107, 4108, 4109, 4110, 4162, 4163, 4164, 4165, 4218, 4219, 4220, 4221, 4273, 4274, 4275, 4328, 4329, 4330, 4331, 4383, 4384, 4385, 4439, 4440, 4441, 4493, 4494, 4495, 4548, 4549, 4550, 4551, 4603, 4604, 4605, 4659, 4660, 4661, 4714, 4715, 4769, 4770, 4771, 4824, 4825, 4826, 4880, 4881, 4882, 4934, 4935, 4936, 4989, 4990, 4991, 4992, 5045, 5046, 5047, 5101, 5102, 5103, 5155, 5156, 5157, 5211, 5212, 5213]

structure OriginalFacts (x : Nat → Int) : Prop where
  coefficients : ∀ j ∈ coefficientIDs, 0 ≤ x j ∧ x j ≤ 18
  carries : ∀ j ∈ carryIDs, 0 ≤ x j ∧ x j ≤ 1
  r3434 : 0 ≤ (1 * x 377 + 1 * x 3611 + (-10) * x 3612) ∧ (1 * x 377 + 1 * x 3611 + (-10) * x 3612) ≤ 9
  r3436 : (1 * x 395 + (-1) * x 377 + (-1) * x 3611 + 10 * x 3612 + (-1) * x 376 + (-1) * x 3667 + 10 * x 3666) = 0
  r3437 : (-10) ≤ (1 * x 3612 + (-10) * x 3613) ∧ (1 * x 3612 + (-10) * x 3613) ≤ (-1)
  r3438 : (-10) ≤ (1 * x 3669 + (-10) * x 3668) ∧ (1 * x 3669 + (-10) * x 3668) ≤ (-1)
  r3439 : ((-1) * x 3612 + 10 * x 3613 + (-1) * x 377 + (-1) * x 3668 + 10 * x 3667) = 5
  r3599 : 0 ≤ (1 * x 395 + 1 * x 3721 + (-10) * x 3722) ∧ (1 * x 395 + 1 * x 3721 + (-10) * x 3722) ≤ 9
  r3600 : 0 ≤ (1 * x 395 + 1 * x 3778 + (-10) * x 3777) ∧ (1 * x 395 + 1 * x 3778 + (-10) * x 3777) ≤ 9
  r3601 : (1 * x 413 + (-2) * x 395 + (-1) * x 3721 + 10 * x 3722 + (-1) * x 3778 + 10 * x 3777) = 0
  r3602 : (-5) ≤ (1 * x 3722 + (-10) * x 3723) ∧ (1 * x 3722 + (-10) * x 3723) ≤ 4
  r3603 : (-5) ≤ (1 * x 3779 + (-10) * x 3778) ∧ (1 * x 3779 + (-10) * x 3778) ≤ 4
  r3604 : ((-1) * x 3722 + 10 * x 3723 + (-1) * x 3779 + 10 * x 3778) = 0
  r3768 : (-10) ≤ (1 * x 3832 + (-10) * x 3833) ∧ (1 * x 3832 + (-10) * x 3833) ≤ (-1)
  r3769 : (-10) ≤ (1 * x 3889 + (-10) * x 3888) ∧ (1 * x 3889 + (-10) * x 3888) ≤ (-1)
  r3770 : (1 * x 431 + (-1) * x 3832 + 10 * x 3833 + (-1) * x 413 + (-1) * x 3888 + 10 * x 3887) = 10
  r3933 : 0 ≤ (1 * x 431 + 1 * x 3942 + (-10) * x 3943) ∧ (1 * x 431 + 1 * x 3942 + (-10) * x 3943) ≤ 9
  r3934 : 0 ≤ (1 * x 431 + 1 * x 3999 + (-10) * x 3998) ∧ (1 * x 431 + 1 * x 3999 + (-10) * x 3998) ≤ 9
  r3935 : (1 * x 449 + (-2) * x 431 + (-1) * x 3942 + 10 * x 3943 + (-1) * x 3999 + 10 * x 3998) = 0
  r3936 : (-5) ≤ (1 * x 3943 + (-10) * x 3944) ∧ (1 * x 3943 + (-10) * x 3944) ≤ 4
  r3937 : (-5) ≤ (1 * x 4000 + (-10) * x 3999) ∧ (1 * x 4000 + (-10) * x 3999) ≤ 4
  r3938 : ((-1) * x 3943 + 10 * x 3944 + (-1) * x 4000 + 10 * x 3999) = 0
  r4099 : 0 ≤ (1 * x 449 + 1 * x 4052 + (-10) * x 4053) ∧ (1 * x 449 + 1 * x 4052 + (-10) * x 4053) ≤ 9
  r4101 : (1 * x 467 + (-1) * x 449 + (-1) * x 4052 + 10 * x 4053 + (-1) * x 448 + (-1) * x 4108 + 10 * x 4107) = 0
  r4102 : (-10) ≤ (1 * x 4053 + (-10) * x 4054) ∧ (1 * x 4053 + (-10) * x 4054) ≤ (-1)
  r4103 : (-10) ≤ (1 * x 4110 + (-10) * x 4109) ∧ (1 * x 4110 + (-10) * x 4109) ≤ (-1)
  r4104 : ((-1) * x 4053 + 10 * x 4054 + (-1) * x 449 + (-1) * x 4109 + 10 * x 4108) = 5
  r4263 : (1 * x 484 + (-2) * x 466 + (-1) * x 4162 + 10 * x 4163 + (-1) * x 4219 + 10 * x 4218) = 0
  r4264 : 0 ≤ (1 * x 467 + 1 * x 4163 + (-10) * x 4164) ∧ (1 * x 467 + 1 * x 4163 + (-10) * x 4164) ≤ 9
  r4265 : 0 ≤ (1 * x 467 + 1 * x 4220 + (-10) * x 4219) ∧ (1 * x 467 + 1 * x 4220 + (-10) * x 4219) ≤ 9
  r4266 : (1 * x 485 + (-2) * x 467 + (-1) * x 4163 + 10 * x 4164 + (-1) * x 4220 + 10 * x 4219) = 0
  r4267 : (-5) ≤ (1 * x 4164 + (-10) * x 4165) ∧ (1 * x 4164 + (-10) * x 4165) ≤ 4
  r4268 : (-5) ≤ (1 * x 4221 + (-10) * x 4220) ∧ (1 * x 4221 + (-10) * x 4220) ≤ 4
  r4269 : ((-1) * x 4164 + 10 * x 4165 + (-1) * x 4221 + 10 * x 4220) = 0
  r4430 : 0 ≤ (1 * x 485 + 1 * x 4273 + (-10) * x 4274) ∧ (1 * x 485 + 1 * x 4273 + (-10) * x 4274) ≤ 9
  r4432 : (1 * x 503 + (-1) * x 485 + (-1) * x 4273 + 10 * x 4274 + (-1) * x 484 + (-1) * x 4329 + 10 * x 4328) = 0
  r4433 : (-10) ≤ (1 * x 4274 + (-10) * x 4275) ∧ (1 * x 4274 + (-10) * x 4275) ≤ (-1)
  r4434 : (-10) ≤ (1 * x 4331 + (-10) * x 4330) ∧ (1 * x 4331 + (-10) * x 4330) ≤ (-1)
  r4435 : ((-1) * x 4274 + 10 * x 4275 + (-1) * x 485 + (-1) * x 4330 + 10 * x 4329) = 8
  r4595 : 0 ≤ (1 * x 503 + 1 * x 4383 + (-10) * x 4384) ∧ (1 * x 503 + 1 * x 4383 + (-10) * x 4384) ≤ 9
  r4596 : 0 ≤ (1 * x 503 + 1 * x 4440 + (-10) * x 4439) ∧ (1 * x 503 + 1 * x 4440 + (-10) * x 4439) ≤ 9
  r4597 : (1 * x 521 + (-2) * x 503 + (-1) * x 4383 + 10 * x 4384 + (-1) * x 4440 + 10 * x 4439) = 0
  r4598 : (-2) ≤ (1 * x 4384 + (-10) * x 4385) ∧ (1 * x 4384 + (-10) * x 4385) ≤ 7
  r4599 : (-2) ≤ (1 * x 4441 + (-10) * x 4440) ∧ (1 * x 4441 + (-10) * x 4440) ≤ 7
  r4600 : ((-1) * x 4384 + 10 * x 4385 + (-1) * x 4441 + 10 * x 4440) = 0
  r4761 : 0 ≤ (1 * x 521 + 1 * x 4493 + (-10) * x 4494) ∧ (1 * x 521 + 1 * x 4493 + (-10) * x 4494) ≤ 9
  r4763 : (1 * x 539 + (-1) * x 521 + (-1) * x 4493 + 10 * x 4494 + (-1) * x 520 + (-1) * x 4549 + 10 * x 4548) = 0
  r4764 : (-4) ≤ (1 * x 4494 + (-10) * x 4495) ∧ (1 * x 4494 + (-10) * x 4495) ≤ 5
  r4765 : (-4) ≤ (1 * x 4551 + (-10) * x 4550) ∧ (1 * x 4551 + (-10) * x 4550) ≤ 5
  r4766 : ((-1) * x 4494 + 10 * x 4495 + (-1) * x 521 + (-1) * x 4550 + 10 * x 4549) = (-1)
  r4926 : 0 ≤ (1 * x 539 + 1 * x 4603 + (-10) * x 4604) ∧ (1 * x 539 + 1 * x 4603 + (-10) * x 4604) ≤ 9
  r4927 : 0 ≤ (1 * x 539 + 1 * x 4660 + (-10) * x 4659) ∧ (1 * x 539 + 1 * x 4660 + (-10) * x 4659) ≤ 9
  r4928 : (1 * x 557 + (-2) * x 539 + (-1) * x 4603 + 10 * x 4604 + (-1) * x 4660 + 10 * x 4659) = 0
  r4929 : (-5) ≤ (1 * x 4604 + (-10) * x 4605) ∧ (1 * x 4604 + (-10) * x 4605) ≤ 4
  r4930 : (-5) ≤ (1 * x 4661 + (-10) * x 4660) ∧ (1 * x 4661 + (-10) * x 4660) ≤ 4
  r4931 : ((-1) * x 4604 + 10 * x 4605 + (-1) * x 4661 + 10 * x 4660) = 0
  r5095 : (-10) ≤ (1 * x 4714 + (-10) * x 4715) ∧ (1 * x 4714 + (-10) * x 4715) ≤ (-1)
  r5096 : (-10) ≤ (1 * x 4771 + (-10) * x 4770) ∧ (1 * x 4771 + (-10) * x 4770) ≤ (-1)
  r5097 : (1 * x 575 + (-1) * x 4714 + 10 * x 4715 + (-1) * x 557 + (-1) * x 4770 + 10 * x 4769) = 10
  r5260 : 0 ≤ (1 * x 575 + 1 * x 4824 + (-10) * x 4825) ∧ (1 * x 575 + 1 * x 4824 + (-10) * x 4825) ≤ 9
  r5261 : 0 ≤ (1 * x 575 + 1 * x 4881 + (-10) * x 4880) ∧ (1 * x 575 + 1 * x 4881 + (-10) * x 4880) ≤ 9
  r5262 : (1 * x 593 + (-2) * x 575 + (-1) * x 4824 + 10 * x 4825 + (-1) * x 4881 + 10 * x 4880) = 0
  r5263 : (-2) ≤ (1 * x 4825 + (-10) * x 4826) ∧ (1 * x 4825 + (-10) * x 4826) ≤ 7
  r5264 : (-2) ≤ (1 * x 4882 + (-10) * x 4881) ∧ (1 * x 4882 + (-10) * x 4881) ≤ 7
  r5265 : ((-1) * x 4825 + 10 * x 4826 + (-1) * x 4882 + 10 * x 4881) = 0
  r5426 : 0 ≤ (1 * x 593 + 1 * x 4934 + (-10) * x 4935) ∧ (1 * x 593 + 1 * x 4934 + (-10) * x 4935) ≤ 9
  r5428 : (1 * x 611 + (-1) * x 593 + (-1) * x 4934 + 10 * x 4935 + (-1) * x 592 + (-1) * x 4990 + 10 * x 4989) = 0
  r5429 : (-4) ≤ (1 * x 4935 + (-10) * x 4936) ∧ (1 * x 4935 + (-10) * x 4936) ≤ 5
  r5430 : (-4) ≤ (1 * x 4992 + (-10) * x 4991) ∧ (1 * x 4992 + (-10) * x 4991) ≤ 5
  r5431 : ((-1) * x 4935 + 10 * x 4936 + (-1) * x 593 + (-1) * x 4991 + 10 * x 4990) = (-1)
  r5591 : 0 ≤ (1 * x 611 + 1 * x 5045 + (-10) * x 5046) ∧ (1 * x 611 + 1 * x 5045 + (-10) * x 5046) ≤ 9
  r5592 : 0 ≤ (1 * x 611 + 1 * x 5102 + (-10) * x 5101) ∧ (1 * x 611 + 1 * x 5102 + (-10) * x 5101) ≤ 9
  r5593 : (1 * x 629 + (-2) * x 611 + (-1) * x 5045 + 10 * x 5046 + (-1) * x 5102 + 10 * x 5101) = 0
  r5594 : (-5) ≤ (1 * x 5046 + (-10) * x 5047) ∧ (1 * x 5046 + (-10) * x 5047) ≤ 4
  r5595 : (-5) ≤ (1 * x 5103 + (-10) * x 5102) ∧ (1 * x 5103 + (-10) * x 5102) ≤ 4
  r5596 : ((-1) * x 5046 + 10 * x 5047 + (-1) * x 5103 + 10 * x 5102) = 0
  r5757 : 0 ≤ (1 * x 629 + 1 * x 5155 + (-10) * x 5156) ∧ (1 * x 629 + 1 * x 5155 + (-10) * x 5156) ≤ 9
  r5760 : (-10) ≤ (1 * x 5156 + (-10) * x 5157) ∧ (1 * x 5156 + (-10) * x 5157) ≤ (-1)
  r5761 : (-10) ≤ (1 * x 5213 + (-10) * x 5212) ∧ (1 * x 5213 + (-10) * x 5212) ≤ (-1)
  r5762 : ((-1) * x 5156 + 10 * x 5157 + (-1) * x 629 + (-1) * x 5212 + 10 * x 5211) = 5

theorem cap377 (x : Nat → Int) (h : OriginalFacts x) :
    x 377 + x 3612 - 10*x 3667 = 4 ∧ x 377 ∈ ([4, 13] : List Int) := by
  have b3611 := h.carries 3611 (by decide)
  have b3612 := h.carries 3612 (by decide)
  have b3613 := h.carries 3613 (by decide)
  have b3667 := h.carries 3667 (by decide)
  have b3668 := h.carries 3668 (by decide)
  have b3669 := h.carries 3669 (by decide)
  have r3434 := h.r3434
  have r3437 := h.r3437
  have r3438 := h.r3438
  have r3439 := h.r3439
  have ha : x 3613 = 1 := by omega
  have hb : x 3668 = 1 := by omega
  have he : x 377 + x 3612 - 10*x 3667 = 4 := by omega
  have hbcase : x 3667 = 0 ∨ x 3667 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem cap449 (x : Nat → Int) (h : OriginalFacts x) :
    x 449 + x 4053 - 10*x 4108 = 4 ∧ x 449 ∈ ([4, 13] : List Int) := by
  have b4052 := h.carries 4052 (by decide)
  have b4053 := h.carries 4053 (by decide)
  have b4054 := h.carries 4054 (by decide)
  have b4108 := h.carries 4108 (by decide)
  have b4109 := h.carries 4109 (by decide)
  have b4110 := h.carries 4110 (by decide)
  have r4099 := h.r4099
  have r4102 := h.r4102
  have r4103 := h.r4103
  have r4104 := h.r4104
  have ha : x 4054 = 1 := by omega
  have hb : x 4109 = 1 := by omega
  have he : x 449 + x 4053 - 10*x 4108 = 4 := by omega
  have hbcase : x 4108 = 0 ∨ x 4108 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem cap485 (x : Nat → Int) (h : OriginalFacts x) :
    x 485 + x 4274 - 10*x 4329 = 1 ∧ x 485 ∈ ([1, 10] : List Int) := by
  have b4273 := h.carries 4273 (by decide)
  have b4274 := h.carries 4274 (by decide)
  have b4275 := h.carries 4275 (by decide)
  have b4329 := h.carries 4329 (by decide)
  have b4330 := h.carries 4330 (by decide)
  have b4331 := h.carries 4331 (by decide)
  have r4430 := h.r4430
  have r4433 := h.r4433
  have r4434 := h.r4434
  have r4435 := h.r4435
  have ha : x 4275 = 1 := by omega
  have hb : x 4330 = 1 := by omega
  have he : x 485 + x 4274 - 10*x 4329 = 1 := by omega
  have hbcase : x 4329 = 0 ∨ x 4329 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem cap521 (x : Nat → Int) (h : OriginalFacts x) :
    x 521 + x 4494 - 10*x 4549 = 1 ∧ x 521 ∈ ([1, 10] : List Int) := by
  have b4493 := h.carries 4493 (by decide)
  have b4494 := h.carries 4494 (by decide)
  have b4495 := h.carries 4495 (by decide)
  have b4549 := h.carries 4549 (by decide)
  have b4550 := h.carries 4550 (by decide)
  have b4551 := h.carries 4551 (by decide)
  have r4761 := h.r4761
  have r4764 := h.r4764
  have r4765 := h.r4765
  have r4766 := h.r4766
  have ha : x 4495 = 0 := by omega
  have hb : x 4550 = 0 := by omega
  have he : x 521 + x 4494 - 10*x 4549 = 1 := by omega
  have hbcase : x 4549 = 0 ∨ x 4549 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem cap593 (x : Nat → Int) (h : OriginalFacts x) :
    x 593 + x 4935 - 10*x 4990 = 1 ∧ x 593 ∈ ([1, 10] : List Int) := by
  have b4934 := h.carries 4934 (by decide)
  have b4935 := h.carries 4935 (by decide)
  have b4936 := h.carries 4936 (by decide)
  have b4990 := h.carries 4990 (by decide)
  have b4991 := h.carries 4991 (by decide)
  have b4992 := h.carries 4992 (by decide)
  have r5426 := h.r5426
  have r5429 := h.r5429
  have r5430 := h.r5430
  have r5431 := h.r5431
  have ha : x 4936 = 0 := by omega
  have hb : x 4991 = 0 := by omega
  have he : x 593 + x 4935 - 10*x 4990 = 1 := by omega
  have hbcase : x 4990 = 0 ∨ x 4990 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem cap629 (x : Nat → Int) (h : OriginalFacts x) :
    x 629 + x 5156 - 10*x 5211 = 4 ∧ x 629 ∈ ([4, 13] : List Int) := by
  have b5155 := h.carries 5155 (by decide)
  have b5156 := h.carries 5156 (by decide)
  have b5157 := h.carries 5157 (by decide)
  have b5211 := h.carries 5211 (by decide)
  have b5212 := h.carries 5212 (by decide)
  have b5213 := h.carries 5213 (by decide)
  have r5757 := h.r5757
  have r5760 := h.r5760
  have r5761 := h.r5761
  have r5762 := h.r5762
  have ha : x 5157 = 1 := by omega
  have hb : x 5212 = 1 := by omega
  have he : x 629 + x 5156 - 10*x 5211 = 4 := by omega
  have hbcase : x 5211 = 0 ∨ x 5211 = 1 := by omega
  refine ⟨he, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases hbcase with hz | ho <;> omega

theorem fold395 (x : Nat → Int) (h : OriginalFacts x) :
    x 3722 = 0 ∧ x 3778 = 0 ∧ x 3777 = 0 ∧ x 413 = 2*x 395 + x 3721 := by
  have b3721 := h.carries 3721 (by decide)
  have b3722 := h.carries 3722 (by decide)
  have b3723 := h.carries 3723 (by decide)
  have b3777 := h.carries 3777 (by decide)
  have b3778 := h.carries 3778 (by decide)
  have b3779 := h.carries 3779 (by decide)
  have r3599 := h.r3599
  have r3600 := h.r3600
  have r3601 := h.r3601
  have r3602 := h.r3602
  have r3603 := h.r3603
  have r3604 := h.r3604
  have ha2 : x 3723 = 0 := by omega
  have hb1 : x 3778 = 0 := by omega
  have ha1 : x 3722 = 0 := by omega
  have hp : x 395 ≤ 9 := by omega
  have hb0 : x 3777 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold431 (x : Nat → Int) (h : OriginalFacts x) :
    x 3943 = 0 ∧ x 3999 = 0 ∧ x 3998 = 0 ∧ x 449 = 2*x 431 + x 3942 := by
  have b3942 := h.carries 3942 (by decide)
  have b3943 := h.carries 3943 (by decide)
  have b3944 := h.carries 3944 (by decide)
  have b3998 := h.carries 3998 (by decide)
  have b3999 := h.carries 3999 (by decide)
  have b4000 := h.carries 4000 (by decide)
  have r3933 := h.r3933
  have r3934 := h.r3934
  have r3935 := h.r3935
  have r3936 := h.r3936
  have r3937 := h.r3937
  have r3938 := h.r3938
  have ha2 : x 3944 = 0 := by omega
  have hb1 : x 3999 = 0 := by omega
  have ha1 : x 3943 = 0 := by omega
  have hp : x 431 ≤ 9 := by omega
  have hb0 : x 3998 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold467 (x : Nat → Int) (h : OriginalFacts x) :
    x 4164 = 0 ∧ x 4220 = 0 ∧ x 4219 = 0 ∧ x 485 = 2*x 467 + x 4163 := by
  have b4163 := h.carries 4163 (by decide)
  have b4164 := h.carries 4164 (by decide)
  have b4165 := h.carries 4165 (by decide)
  have b4219 := h.carries 4219 (by decide)
  have b4220 := h.carries 4220 (by decide)
  have b4221 := h.carries 4221 (by decide)
  have r4264 := h.r4264
  have r4265 := h.r4265
  have r4266 := h.r4266
  have r4267 := h.r4267
  have r4268 := h.r4268
  have r4269 := h.r4269
  have ha2 : x 4165 = 0 := by omega
  have hb1 : x 4220 = 0 := by omega
  have ha1 : x 4164 = 0 := by omega
  have hp : x 467 ≤ 9 := by omega
  have hb0 : x 4219 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold503 (x : Nat → Int) (h : OriginalFacts x) :
    x 4384 = 0 ∧ x 4440 = 0 ∧ x 4439 = 0 ∧ x 521 = 2*x 503 + x 4383 := by
  have b4383 := h.carries 4383 (by decide)
  have b4384 := h.carries 4384 (by decide)
  have b4385 := h.carries 4385 (by decide)
  have b4439 := h.carries 4439 (by decide)
  have b4440 := h.carries 4440 (by decide)
  have b4441 := h.carries 4441 (by decide)
  have r4595 := h.r4595
  have r4596 := h.r4596
  have r4597 := h.r4597
  have r4598 := h.r4598
  have r4599 := h.r4599
  have r4600 := h.r4600
  have ha2 : x 4385 = 0 := by omega
  have hb1 : x 4440 = 0 := by omega
  have ha1 : x 4384 = 0 := by omega
  have hp : x 503 ≤ 9 := by omega
  have hb0 : x 4439 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold539 (x : Nat → Int) (h : OriginalFacts x) :
    x 4604 = 0 ∧ x 4660 = 0 ∧ x 4659 = 0 ∧ x 557 = 2*x 539 + x 4603 := by
  have b4603 := h.carries 4603 (by decide)
  have b4604 := h.carries 4604 (by decide)
  have b4605 := h.carries 4605 (by decide)
  have b4659 := h.carries 4659 (by decide)
  have b4660 := h.carries 4660 (by decide)
  have b4661 := h.carries 4661 (by decide)
  have r4926 := h.r4926
  have r4927 := h.r4927
  have r4928 := h.r4928
  have r4929 := h.r4929
  have r4930 := h.r4930
  have r4931 := h.r4931
  have ha2 : x 4605 = 0 := by omega
  have hb1 : x 4660 = 0 := by omega
  have ha1 : x 4604 = 0 := by omega
  have hp : x 539 ≤ 9 := by omega
  have hb0 : x 4659 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold575 (x : Nat → Int) (h : OriginalFacts x) :
    x 4825 = 0 ∧ x 4881 = 0 ∧ x 4880 = 0 ∧ x 593 = 2*x 575 + x 4824 := by
  have b4824 := h.carries 4824 (by decide)
  have b4825 := h.carries 4825 (by decide)
  have b4826 := h.carries 4826 (by decide)
  have b4880 := h.carries 4880 (by decide)
  have b4881 := h.carries 4881 (by decide)
  have b4882 := h.carries 4882 (by decide)
  have r5260 := h.r5260
  have r5261 := h.r5261
  have r5262 := h.r5262
  have r5263 := h.r5263
  have r5264 := h.r5264
  have r5265 := h.r5265
  have ha2 : x 4826 = 0 := by omega
  have hb1 : x 4881 = 0 := by omega
  have ha1 : x 4825 = 0 := by omega
  have hp : x 575 ≤ 9 := by omega
  have hb0 : x 4880 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem fold611 (x : Nat → Int) (h : OriginalFacts x) :
    x 5046 = 0 ∧ x 5102 = 0 ∧ x 5101 = 0 ∧ x 629 = 2*x 611 + x 5045 := by
  have b5045 := h.carries 5045 (by decide)
  have b5046 := h.carries 5046 (by decide)
  have b5047 := h.carries 5047 (by decide)
  have b5101 := h.carries 5101 (by decide)
  have b5102 := h.carries 5102 (by decide)
  have b5103 := h.carries 5103 (by decide)
  have r5591 := h.r5591
  have r5592 := h.r5592
  have r5593 := h.r5593
  have r5594 := h.r5594
  have r5595 := h.r5595
  have r5596 := h.r5596
  have ha2 : x 5047 = 0 := by omega
  have hb1 : x 5102 = 0 := by omega
  have ha1 : x 5046 = 0 := by omega
  have hp : x 611 ≤ 9 := by omega
  have hb0 : x 5101 = 0 := by omega
  exact ⟨ha1, hb1, hb0, by omega⟩

theorem domain377 (x : Nat → Int) (h : OriginalFacts x) : x 377 ∈ ([4, 13] : List Int) :=
  (cap377 x h).2

theorem domain449 (x : Nat → Int) (h : OriginalFacts x) : x 449 ∈ ([4, 13] : List Int) :=
  (cap449 x h).2

theorem domain485 (x : Nat → Int) (h : OriginalFacts x) : x 485 ∈ ([1, 10] : List Int) :=
  (cap485 x h).2

theorem domain521 (x : Nat → Int) (h : OriginalFacts x) : x 521 ∈ ([1, 10] : List Int) :=
  (cap521 x h).2

theorem domain593 (x : Nat → Int) (h : OriginalFacts x) : x 593 ∈ ([1, 10] : List Int) :=
  (cap593 x h).2

theorem domain629 (x : Nat → Int) (h : OriginalFacts x) : x 629 ∈ ([4, 13] : List Int) :=
  (cap629 x h).2

theorem domain431 (x : Nat → Int) (h : OriginalFacts x) : x 431 ∈ ([2, 6] : List Int) := by
  have hd := domain449 x h
  have he := (fold431 x h).2.2.2
  have b3942 := h.carries 3942 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain467 (x : Nat → Int) (h : OriginalFacts x) : x 467 ∈ ([0, 5] : List Int) := by
  have hd := domain485 x h
  have he := (fold467 x h).2.2.2
  have b4163 := h.carries 4163 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain503 (x : Nat → Int) (h : OriginalFacts x) : x 503 ∈ ([0, 5] : List Int) := by
  have hd := domain521 x h
  have he := (fold503 x h).2.2.2
  have b4383 := h.carries 4383 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain575 (x : Nat → Int) (h : OriginalFacts x) : x 575 ∈ ([0, 5] : List Int) := by
  have hd := domain593 x h
  have he := (fold575 x h).2.2.2
  have b4824 := h.carries 4824 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain611 (x : Nat → Int) (h : OriginalFacts x) : x 611 ∈ ([2, 6] : List Int) := by
  have hd := domain629 x h
  have he := (fold611 x h).2.2.2
  have b5045 := h.carries 5045 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain413 (x : Nat → Int) (h : OriginalFacts x) : x 413 ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int) := by
  have hd := domain431 x h
  have b3832 := h.carries 3832 (by decide)
  have b3833 := h.carries 3833 (by decide)
  have b3887 := h.carries 3887 (by decide)
  have b3888 := h.carries 3888 (by decide)
  have b3889 := h.carries 3889 (by decide)
  have p413 := h.coefficients 413 (by decide)
  have r3768 := h.r3768
  have r3769 := h.r3769
  have r3770 := h.r3770
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain557 (x : Nat → Int) (h : OriginalFacts x) : x 557 ∈ ([3, 4, 8, 9, 13, 14] : List Int) := by
  have hd := domain575 x h
  have b4714 := h.carries 4714 (by decide)
  have b4715 := h.carries 4715 (by decide)
  have b4769 := h.carries 4769 (by decide)
  have b4770 := h.carries 4770 (by decide)
  have b4771 := h.carries 4771 (by decide)
  have p557 := h.coefficients 557 (by decide)
  have r5095 := h.r5095
  have r5096 := h.r5096
  have r5097 := h.r5097
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain395 (x : Nat → Int) (h : OriginalFacts x) : x 395 ∈ ([0, 2, 5, 7] : List Int) := by
  have hd := domain413 x h
  have he := (fold395 x h).2.2.2
  have b3721 := h.carries 3721 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain539 (x : Nat → Int) (h : OriginalFacts x) : x 539 ∈ ([1, 2, 4, 6, 7] : List Int) := by
  have hd := domain557 x h
  have he := (fold539 x h).2.2.2
  have b4603 := h.carries 4603 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

theorem domain376 (x : Nat → Int) (h : OriginalFacts x) : x 376 ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] : List Int) := by
  have hq := domain395 x h
  have hc := cap377 x h
  have b3611 := h.carries 3611 (by decide)
  have b3612 := h.carries 3612 (by decide)
  have b3666 := h.carries 3666 (by decide)
  have b3667 := h.carries 3667 (by decide)
  have p376 := h.coefficients 376 (by decide)
  have r3436 := h.r3436
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hc ⊢
  omega

theorem domain448 (x : Nat → Int) (h : OriginalFacts x) : x 448 ∈ ([0, 1, 5, 6, 10, 11] : List Int) := by
  have hq := domain467 x h
  have hc := cap449 x h
  have b4052 := h.carries 4052 (by decide)
  have b4053 := h.carries 4053 (by decide)
  have b4107 := h.carries 4107 (by decide)
  have b4108 := h.carries 4108 (by decide)
  have p448 := h.coefficients 448 (by decide)
  have r4101 := h.r4101
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hc ⊢
  omega

theorem domain520 (x : Nat → Int) (h : OriginalFacts x) : x 520 ∈ ([0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] : List Int) := by
  have hq := domain539 x h
  have hc := cap521 x h
  have b4493 := h.carries 4493 (by decide)
  have b4494 := h.carries 4494 (by decide)
  have b4548 := h.carries 4548 (by decide)
  have b4549 := h.carries 4549 (by decide)
  have p520 := h.coefficients 520 (by decide)
  have r4763 := h.r4763
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hc ⊢
  omega

theorem domain592 (x : Nat → Int) (h : OriginalFacts x) : x 592 ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int) := by
  have hq := domain611 x h
  have hc := cap593 x h
  have b4934 := h.carries 4934 (by decide)
  have b4935 := h.carries 4935 (by decide)
  have b4989 := h.carries 4989 (by decide)
  have b4990 := h.carries 4990 (by decide)
  have p592 := h.coefficients 592 (by decide)
  have r5428 := h.r5428
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hc ⊢
  omega

theorem domain484 (x : Nat → Int) (h : OriginalFacts x) :
    x 484 ∈ ([3,4,8,9,13,14] : List Int) := by
  have hq := domain503 x h
  have hc := cap485 x h
  have b4273 := h.carries 4273 (by decide)
  have b4274 := h.carries 4274 (by decide)
  have b4328 := h.carries 4328 (by decide)
  have b4329 := h.carries 4329 (by decide)
  have p484 := h.coefficients 484 (by decide)
  have r4432 := h.r4432
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hc ⊢
  omega

theorem domain466 (x : Nat → Int) (h : OriginalFacts x) :
    x 466 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17] : List Int) := by
  have hd := domain484 x h
  have hz := (fold467 x h).2.2.1
  have b4162 := h.carries 4162 (by decide)
  have b4163 := h.carries 4163 (by decide)
  have b4218 := h.carries 4218 (by decide)
  have p466 := h.coefficients 466 (by decide)
  have r4263 := h.r4263
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  omega

structure NarrowedDomains (x : Nat → Int) : Prop where
  d376 : x 376 ∈ ([0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] : List Int)
  d377 : x 377 ∈ ([4, 13] : List Int)
  d395 : x 395 ∈ ([0, 2, 5, 7] : List Int)
  d413 : x 413 ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int)
  d448 : x 448 ∈ ([0, 1, 5, 6, 10, 11] : List Int)
  d449 : x 449 ∈ ([4, 13] : List Int)
  d466 : x 466 ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] : List Int)
  d467 : x 467 ∈ ([0, 5] : List Int)
  d485 : x 485 ∈ ([1, 10] : List Int)
  d503 : x 503 ∈ ([0, 5] : List Int)
  d520 : x 520 ∈ ([0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] : List Int)
  d521 : x 521 ∈ ([1, 10] : List Int)
  d539 : x 539 ∈ ([1, 2, 4, 6, 7] : List Int)
  d557 : x 557 ∈ ([3, 4, 8, 9, 13, 14] : List Int)
  d592 : x 592 ∈ ([0, 1, 4, 5, 10, 11, 14, 15] : List Int)
  d593 : x 593 ∈ ([1, 10] : List Int)

theorem narrowed_domains (x : Nat → Int) (h : OriginalFacts x) : NarrowedDomains x where
  d376 := domain376 x h
  d377 := domain377 x h
  d395 := domain395 x h
  d413 := domain413 x h
  d448 := domain448 x h
  d449 := domain449 x h
  d466 := domain466 x h
  d467 := domain467 x h
  d485 := domain485 x h
  d503 := domain503 x h
  d520 := domain520 x h
  d521 := domain521 x h
  d539 := domain539 x h
  d557 := domain557 x h
  d592 := domain592 x h
  d593 := domain593 x h

#print axioms narrowed_domains
#print axioms domain575
end N76NarrowedWitness
