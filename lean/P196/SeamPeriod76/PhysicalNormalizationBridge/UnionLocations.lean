import P196.SeamPeriod76.PhysicalNormalizationBridge.Padding

/-! Exact union of the selected leaf, projected-row, and narrowed-domain variable IDs.
Original names.json SHA256: 073c2dd74aa1ae20c05af471a34c2d3f24c83bbfa4c1a02f9963e06a3d692228
Only mapping, finite coverage, coordinate and basic bound facts are proved. -/

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace N76PhysicalBridge
open Agent120.Neutral MovingWall N76AssemblyMod11

def unionIDs : List Nat := [376, 377, 392, 393, 394, 395, 411, 412, 413, 431, 448, 449, 464, 465, 466, 467, 482, 483, 484, 485, 500, 501, 502, 503, 517, 518, 519, 520, 521, 536, 537, 538, 539, 554, 555, 556, 557, 572, 573, 574, 575, 592, 593, 611, 629, 3611, 3612, 3613, 3666, 3667, 3668, 3669, 3718, 3719, 3720, 3721, 3722, 3723, 3775, 3776, 3777, 3778, 3779, 3832, 3833, 3887, 3888, 3889, 3942, 3943, 3944, 3998, 3999, 4000, 4052, 4053, 4054, 4107, 4108, 4109, 4110, 4160, 4161, 4162, 4163, 4164, 4165, 4217, 4218, 4219, 4220, 4221, 4271, 4272, 4273, 4274, 4275, 4326, 4327, 4328, 4329, 4330, 4331, 4380, 4381, 4382, 4383, 4384, 4385, 4436, 4437, 4438, 4439, 4440, 4441, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4545, 4546, 4547, 4548, 4549, 4550, 4551, 4601, 4602, 4603, 4604, 4605, 4657, 4658, 4659, 4660, 4661, 4711, 4712, 4713, 4714, 4715, 4766, 4767, 4768, 4769, 4770, 4771, 4822, 4823, 4824, 4825, 4826, 4879, 4880, 4881, 4882, 4934, 4935, 4936, 4989, 4990, 4991, 4992, 5045, 5046, 5047, 5101, 5102, 5103, 5155, 5156, 5157, 5211, 5212, 5213]
def projectedRequiredIDs : List Nat := [376, 377, 392, 393, 394, 395, 411, 412, 413, 448, 449, 464, 465, 466, 467, 482, 483, 484, 485, 500, 501, 502, 503, 517, 518, 519, 520, 521, 536, 537, 538, 539, 554, 555, 556, 557, 572, 573, 574, 575, 592, 593, 3611, 3612, 3613, 3666, 3667, 3668, 3718, 3719, 3720, 3721, 3722, 3775, 3776, 3777, 3778, 3887, 3888, 4052, 4053, 4054, 4107, 4108, 4109, 4160, 4161, 4162, 4163, 4164, 4217, 4218, 4219, 4220, 4271, 4272, 4273, 4274, 4275, 4326, 4327, 4328, 4329, 4330, 4380, 4381, 4382, 4383, 4384, 4436, 4437, 4438, 4439, 4440, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4545, 4546, 4547, 4548, 4549, 4550, 4601, 4602, 4603, 4604, 4657, 4658, 4659, 4660, 4711, 4712, 4713, 4714, 4715, 4766, 4767, 4768, 4769, 4770, 4822, 4823, 4824, 4825, 4879, 4880, 4881]
def narrowedRequiredIDs : List Nat := [376, 377, 395, 413, 431, 448, 449, 466, 467, 484, 485, 503, 520, 521, 539, 557, 575, 592, 593, 611, 629, 3611, 3612, 3613, 3666, 3667, 3668, 3669, 3721, 3722, 3723, 3777, 3778, 3779, 3832, 3833, 3887, 3888, 3889, 3942, 3943, 3944, 3998, 3999, 4000, 4052, 4053, 4054, 4107, 4108, 4109, 4110, 4162, 4163, 4164, 4165, 4218, 4219, 4220, 4221, 4273, 4274, 4275, 4328, 4329, 4330, 4331, 4383, 4384, 4385, 4439, 4440, 4441, 4493, 4494, 4495, 4548, 4549, 4550, 4551, 4603, 4604, 4605, 4659, 4660, 4661, 4714, 4715, 4769, 4770, 4771, 4824, 4825, 4826, 4880, 4881, 4882, 4934, 4935, 4936, 4989, 4990, 4991, 4992, 5045, 5046, 5047, 5101, 5102, 5103, 5155, 5156, 5157, 5211, 5212, 5213]
def unionCoefficientIDs : List Nat := [376, 377, 392, 393, 394, 395, 411, 412, 413, 431, 448, 449, 464, 465, 466, 467, 482, 483, 484, 485, 500, 501, 502, 503, 517, 518, 519, 520, 521, 536, 537, 538, 539, 554, 555, 556, 557, 572, 573, 574, 575, 592, 593, 611, 629]
def unionCarryIDs : List Nat := [3611, 3612, 3613, 3666, 3667, 3668, 3669, 3718, 3719, 3720, 3721, 3722, 3723, 3775, 3776, 3777, 3778, 3779, 3832, 3833, 3887, 3888, 3889, 3942, 3943, 3944, 3998, 3999, 4000, 4052, 4053, 4054, 4107, 4108, 4109, 4110, 4160, 4161, 4162, 4163, 4164, 4165, 4217, 4218, 4219, 4220, 4221, 4271, 4272, 4273, 4274, 4275, 4326, 4327, 4328, 4329, 4330, 4331, 4380, 4381, 4382, 4383, 4384, 4385, 4436, 4437, 4438, 4439, 4440, 4441, 4489, 4490, 4491, 4492, 4493, 4494, 4495, 4545, 4546, 4547, 4548, 4549, 4550, 4551, 4601, 4602, 4603, 4604, 4605, 4657, 4658, 4659, 4660, 4661, 4711, 4712, 4713, 4714, 4715, 4766, 4767, 4768, 4769, 4770, 4771, 4822, 4823, 4824, 4825, 4826, 4879, 4880, 4881, 4882, 4934, 4935, 4936, 4989, 4990, 4991, 4992, 5045, 5046, 5047, 5101, 5102, 5103, 5155, 5156, 5157, 5211, 5212, 5213]

def unionLocation : Nat → Option Location
  | 376 => some ⟨.p, 20, 40⟩
  | 377 => some ⟨.p, 20, 41⟩
  | 392 => some ⟨.p, 21, 38⟩
  | 393 => some ⟨.p, 21, 39⟩
  | 394 => some ⟨.p, 21, 40⟩
  | 395 => some ⟨.p, 21, 41⟩
  | 411 => some ⟨.p, 22, 39⟩
  | 412 => some ⟨.p, 22, 40⟩
  | 413 => some ⟨.p, 22, 41⟩
  | 431 => some ⟨.p, 23, 42⟩
  | 448 => some ⟨.p, 24, 41⟩
  | 449 => some ⟨.p, 24, 42⟩
  | 464 => some ⟨.p, 25, 39⟩
  | 465 => some ⟨.p, 25, 40⟩
  | 466 => some ⟨.p, 25, 41⟩
  | 467 => some ⟨.p, 25, 42⟩
  | 482 => some ⟨.p, 26, 39⟩
  | 483 => some ⟨.p, 26, 40⟩
  | 484 => some ⟨.p, 26, 41⟩
  | 485 => some ⟨.p, 26, 42⟩
  | 500 => some ⟨.p, 27, 39⟩
  | 501 => some ⟨.p, 27, 40⟩
  | 502 => some ⟨.p, 27, 41⟩
  | 503 => some ⟨.p, 27, 42⟩
  | 517 => some ⟨.p, 28, 38⟩
  | 518 => some ⟨.p, 28, 39⟩
  | 519 => some ⟨.p, 28, 40⟩
  | 520 => some ⟨.p, 28, 41⟩
  | 521 => some ⟨.p, 28, 42⟩
  | 536 => some ⟨.p, 29, 39⟩
  | 537 => some ⟨.p, 29, 40⟩
  | 538 => some ⟨.p, 29, 41⟩
  | 539 => some ⟨.p, 29, 42⟩
  | 554 => some ⟨.p, 30, 39⟩
  | 555 => some ⟨.p, 30, 40⟩
  | 556 => some ⟨.p, 30, 41⟩
  | 557 => some ⟨.p, 30, 42⟩
  | 572 => some ⟨.p, 31, 40⟩
  | 573 => some ⟨.p, 31, 41⟩
  | 574 => some ⟨.p, 31, 42⟩
  | 575 => some ⟨.p, 31, 43⟩
  | 592 => some ⟨.p, 32, 42⟩
  | 593 => some ⟨.p, 32, 43⟩
  | 611 => some ⟨.p, 33, 43⟩
  | 629 => some ⟨.p, 34, 43⟩
  | 3611 => some ⟨.a, 20, 41⟩
  | 3612 => some ⟨.a, 20, 42⟩
  | 3613 => some ⟨.a, 20, 43⟩
  | 3666 => some ⟨.b, 20, 40⟩
  | 3667 => some ⟨.b, 20, 41⟩
  | 3668 => some ⟨.b, 20, 42⟩
  | 3669 => some ⟨.b, 20, 43⟩
  | 3718 => some ⟨.a, 21, 38⟩
  | 3719 => some ⟨.a, 21, 39⟩
  | 3720 => some ⟨.a, 21, 40⟩
  | 3721 => some ⟨.a, 21, 41⟩
  | 3722 => some ⟨.a, 21, 42⟩
  | 3723 => some ⟨.a, 21, 43⟩
  | 3775 => some ⟨.b, 21, 39⟩
  | 3776 => some ⟨.b, 21, 40⟩
  | 3777 => some ⟨.b, 21, 41⟩
  | 3778 => some ⟨.b, 21, 42⟩
  | 3779 => some ⟨.b, 21, 43⟩
  | 3832 => some ⟨.a, 22, 42⟩
  | 3833 => some ⟨.a, 22, 43⟩
  | 3887 => some ⟨.b, 22, 41⟩
  | 3888 => some ⟨.b, 22, 42⟩
  | 3889 => some ⟨.b, 22, 43⟩
  | 3942 => some ⟨.a, 23, 42⟩
  | 3943 => some ⟨.a, 23, 43⟩
  | 3944 => some ⟨.a, 23, 44⟩
  | 3998 => some ⟨.b, 23, 42⟩
  | 3999 => some ⟨.b, 23, 43⟩
  | 4000 => some ⟨.b, 23, 44⟩
  | 4052 => some ⟨.a, 24, 42⟩
  | 4053 => some ⟨.a, 24, 43⟩
  | 4054 => some ⟨.a, 24, 44⟩
  | 4107 => some ⟨.b, 24, 41⟩
  | 4108 => some ⟨.b, 24, 42⟩
  | 4109 => some ⟨.b, 24, 43⟩
  | 4110 => some ⟨.b, 24, 44⟩
  | 4160 => some ⟨.a, 25, 39⟩
  | 4161 => some ⟨.a, 25, 40⟩
  | 4162 => some ⟨.a, 25, 41⟩
  | 4163 => some ⟨.a, 25, 42⟩
  | 4164 => some ⟨.a, 25, 43⟩
  | 4165 => some ⟨.a, 25, 44⟩
  | 4217 => some ⟨.b, 25, 40⟩
  | 4218 => some ⟨.b, 25, 41⟩
  | 4219 => some ⟨.b, 25, 42⟩
  | 4220 => some ⟨.b, 25, 43⟩
  | 4221 => some ⟨.b, 25, 44⟩
  | 4271 => some ⟨.a, 26, 40⟩
  | 4272 => some ⟨.a, 26, 41⟩
  | 4273 => some ⟨.a, 26, 42⟩
  | 4274 => some ⟨.a, 26, 43⟩
  | 4275 => some ⟨.a, 26, 44⟩
  | 4326 => some ⟨.b, 26, 39⟩
  | 4327 => some ⟨.b, 26, 40⟩
  | 4328 => some ⟨.b, 26, 41⟩
  | 4329 => some ⟨.b, 26, 42⟩
  | 4330 => some ⟨.b, 26, 43⟩
  | 4331 => some ⟨.b, 26, 44⟩
  | 4380 => some ⟨.a, 27, 39⟩
  | 4381 => some ⟨.a, 27, 40⟩
  | 4382 => some ⟨.a, 27, 41⟩
  | 4383 => some ⟨.a, 27, 42⟩
  | 4384 => some ⟨.a, 27, 43⟩
  | 4385 => some ⟨.a, 27, 44⟩
  | 4436 => some ⟨.b, 27, 39⟩
  | 4437 => some ⟨.b, 27, 40⟩
  | 4438 => some ⟨.b, 27, 41⟩
  | 4439 => some ⟨.b, 27, 42⟩
  | 4440 => some ⟨.b, 27, 43⟩
  | 4441 => some ⟨.b, 27, 44⟩
  | 4489 => some ⟨.a, 28, 38⟩
  | 4490 => some ⟨.a, 28, 39⟩
  | 4491 => some ⟨.a, 28, 40⟩
  | 4492 => some ⟨.a, 28, 41⟩
  | 4493 => some ⟨.a, 28, 42⟩
  | 4494 => some ⟨.a, 28, 43⟩
  | 4495 => some ⟨.a, 28, 44⟩
  | 4545 => some ⟨.b, 28, 38⟩
  | 4546 => some ⟨.b, 28, 39⟩
  | 4547 => some ⟨.b, 28, 40⟩
  | 4548 => some ⟨.b, 28, 41⟩
  | 4549 => some ⟨.b, 28, 42⟩
  | 4550 => some ⟨.b, 28, 43⟩
  | 4551 => some ⟨.b, 28, 44⟩
  | 4601 => some ⟨.a, 29, 40⟩
  | 4602 => some ⟨.a, 29, 41⟩
  | 4603 => some ⟨.a, 29, 42⟩
  | 4604 => some ⟨.a, 29, 43⟩
  | 4605 => some ⟨.a, 29, 44⟩
  | 4657 => some ⟨.b, 29, 40⟩
  | 4658 => some ⟨.b, 29, 41⟩
  | 4659 => some ⟨.b, 29, 42⟩
  | 4660 => some ⟨.b, 29, 43⟩
  | 4661 => some ⟨.b, 29, 44⟩
  | 4711 => some ⟨.a, 30, 40⟩
  | 4712 => some ⟨.a, 30, 41⟩
  | 4713 => some ⟨.a, 30, 42⟩
  | 4714 => some ⟨.a, 30, 43⟩
  | 4715 => some ⟨.a, 30, 44⟩
  | 4766 => some ⟨.b, 30, 39⟩
  | 4767 => some ⟨.b, 30, 40⟩
  | 4768 => some ⟨.b, 30, 41⟩
  | 4769 => some ⟨.b, 30, 42⟩
  | 4770 => some ⟨.b, 30, 43⟩
  | 4771 => some ⟨.b, 30, 44⟩
  | 4822 => some ⟨.a, 31, 41⟩
  | 4823 => some ⟨.a, 31, 42⟩
  | 4824 => some ⟨.a, 31, 43⟩
  | 4825 => some ⟨.a, 31, 44⟩
  | 4826 => some ⟨.a, 31, 45⟩
  | 4879 => some ⟨.b, 31, 42⟩
  | 4880 => some ⟨.b, 31, 43⟩
  | 4881 => some ⟨.b, 31, 44⟩
  | 4882 => some ⟨.b, 31, 45⟩
  | 4934 => some ⟨.a, 32, 43⟩
  | 4935 => some ⟨.a, 32, 44⟩
  | 4936 => some ⟨.a, 32, 45⟩
  | 4989 => some ⟨.b, 32, 42⟩
  | 4990 => some ⟨.b, 32, 43⟩
  | 4991 => some ⟨.b, 32, 44⟩
  | 4992 => some ⟨.b, 32, 45⟩
  | 5045 => some ⟨.a, 33, 43⟩
  | 5046 => some ⟨.a, 33, 44⟩
  | 5047 => some ⟨.a, 33, 45⟩
  | 5101 => some ⟨.b, 33, 43⟩
  | 5102 => some ⟨.b, 33, 44⟩
  | 5103 => some ⟨.b, 33, 45⟩
  | 5155 => some ⟨.a, 34, 43⟩
  | 5156 => some ⟨.a, 34, 44⟩
  | 5157 => some ⟨.a, 34, 45⟩
  | 5211 => some ⟨.b, 34, 43⟩
  | 5212 => some ⟨.b, 34, 44⟩
  | 5213 => some ⟨.b, 34, 45⟩
  | _ => none

def fullVal (Q : Nat → List Nat) (j : Nat) : Int :=
  match unionLocation j with
  | some l =>
    match l.kind with
    | .p => coefficientAt Q l.phase l.column
    | .a => lowAt Q l.phase l.column
    | .b => highAt Q l.phase l.column
  | none => 0

@[simp] theorem fullVal_376 (Q : Nat → List Nat) :
    fullVal Q 376 = coefficientAt Q 20 40 := rfl
@[simp] theorem fullVal_377 (Q : Nat → List Nat) :
    fullVal Q 377 = coefficientAt Q 20 41 := rfl
@[simp] theorem fullVal_392 (Q : Nat → List Nat) :
    fullVal Q 392 = coefficientAt Q 21 38 := rfl
@[simp] theorem fullVal_393 (Q : Nat → List Nat) :
    fullVal Q 393 = coefficientAt Q 21 39 := rfl
@[simp] theorem fullVal_394 (Q : Nat → List Nat) :
    fullVal Q 394 = coefficientAt Q 21 40 := rfl
@[simp] theorem fullVal_395 (Q : Nat → List Nat) :
    fullVal Q 395 = coefficientAt Q 21 41 := rfl
@[simp] theorem fullVal_411 (Q : Nat → List Nat) :
    fullVal Q 411 = coefficientAt Q 22 39 := rfl
@[simp] theorem fullVal_412 (Q : Nat → List Nat) :
    fullVal Q 412 = coefficientAt Q 22 40 := rfl
@[simp] theorem fullVal_413 (Q : Nat → List Nat) :
    fullVal Q 413 = coefficientAt Q 22 41 := rfl
@[simp] theorem fullVal_431 (Q : Nat → List Nat) :
    fullVal Q 431 = coefficientAt Q 23 42 := rfl
@[simp] theorem fullVal_448 (Q : Nat → List Nat) :
    fullVal Q 448 = coefficientAt Q 24 41 := rfl
@[simp] theorem fullVal_449 (Q : Nat → List Nat) :
    fullVal Q 449 = coefficientAt Q 24 42 := rfl
@[simp] theorem fullVal_464 (Q : Nat → List Nat) :
    fullVal Q 464 = coefficientAt Q 25 39 := rfl
@[simp] theorem fullVal_465 (Q : Nat → List Nat) :
    fullVal Q 465 = coefficientAt Q 25 40 := rfl
@[simp] theorem fullVal_466 (Q : Nat → List Nat) :
    fullVal Q 466 = coefficientAt Q 25 41 := rfl
@[simp] theorem fullVal_467 (Q : Nat → List Nat) :
    fullVal Q 467 = coefficientAt Q 25 42 := rfl
@[simp] theorem fullVal_482 (Q : Nat → List Nat) :
    fullVal Q 482 = coefficientAt Q 26 39 := rfl
@[simp] theorem fullVal_483 (Q : Nat → List Nat) :
    fullVal Q 483 = coefficientAt Q 26 40 := rfl
@[simp] theorem fullVal_484 (Q : Nat → List Nat) :
    fullVal Q 484 = coefficientAt Q 26 41 := rfl
@[simp] theorem fullVal_485 (Q : Nat → List Nat) :
    fullVal Q 485 = coefficientAt Q 26 42 := rfl
@[simp] theorem fullVal_500 (Q : Nat → List Nat) :
    fullVal Q 500 = coefficientAt Q 27 39 := rfl
@[simp] theorem fullVal_501 (Q : Nat → List Nat) :
    fullVal Q 501 = coefficientAt Q 27 40 := rfl
@[simp] theorem fullVal_502 (Q : Nat → List Nat) :
    fullVal Q 502 = coefficientAt Q 27 41 := rfl
@[simp] theorem fullVal_503 (Q : Nat → List Nat) :
    fullVal Q 503 = coefficientAt Q 27 42 := rfl
@[simp] theorem fullVal_517 (Q : Nat → List Nat) :
    fullVal Q 517 = coefficientAt Q 28 38 := rfl
@[simp] theorem fullVal_518 (Q : Nat → List Nat) :
    fullVal Q 518 = coefficientAt Q 28 39 := rfl
@[simp] theorem fullVal_519 (Q : Nat → List Nat) :
    fullVal Q 519 = coefficientAt Q 28 40 := rfl
@[simp] theorem fullVal_520 (Q : Nat → List Nat) :
    fullVal Q 520 = coefficientAt Q 28 41 := rfl
@[simp] theorem fullVal_521 (Q : Nat → List Nat) :
    fullVal Q 521 = coefficientAt Q 28 42 := rfl
@[simp] theorem fullVal_536 (Q : Nat → List Nat) :
    fullVal Q 536 = coefficientAt Q 29 39 := rfl
@[simp] theorem fullVal_537 (Q : Nat → List Nat) :
    fullVal Q 537 = coefficientAt Q 29 40 := rfl
@[simp] theorem fullVal_538 (Q : Nat → List Nat) :
    fullVal Q 538 = coefficientAt Q 29 41 := rfl
@[simp] theorem fullVal_539 (Q : Nat → List Nat) :
    fullVal Q 539 = coefficientAt Q 29 42 := rfl
@[simp] theorem fullVal_554 (Q : Nat → List Nat) :
    fullVal Q 554 = coefficientAt Q 30 39 := rfl
@[simp] theorem fullVal_555 (Q : Nat → List Nat) :
    fullVal Q 555 = coefficientAt Q 30 40 := rfl
@[simp] theorem fullVal_556 (Q : Nat → List Nat) :
    fullVal Q 556 = coefficientAt Q 30 41 := rfl
@[simp] theorem fullVal_557 (Q : Nat → List Nat) :
    fullVal Q 557 = coefficientAt Q 30 42 := rfl
@[simp] theorem fullVal_572 (Q : Nat → List Nat) :
    fullVal Q 572 = coefficientAt Q 31 40 := rfl
@[simp] theorem fullVal_573 (Q : Nat → List Nat) :
    fullVal Q 573 = coefficientAt Q 31 41 := rfl
@[simp] theorem fullVal_574 (Q : Nat → List Nat) :
    fullVal Q 574 = coefficientAt Q 31 42 := rfl
@[simp] theorem fullVal_575 (Q : Nat → List Nat) :
    fullVal Q 575 = coefficientAt Q 31 43 := rfl
@[simp] theorem fullVal_592 (Q : Nat → List Nat) :
    fullVal Q 592 = coefficientAt Q 32 42 := rfl
@[simp] theorem fullVal_593 (Q : Nat → List Nat) :
    fullVal Q 593 = coefficientAt Q 32 43 := rfl
@[simp] theorem fullVal_611 (Q : Nat → List Nat) :
    fullVal Q 611 = coefficientAt Q 33 43 := rfl
@[simp] theorem fullVal_629 (Q : Nat → List Nat) :
    fullVal Q 629 = coefficientAt Q 34 43 := rfl
@[simp] theorem fullVal_3611 (Q : Nat → List Nat) :
    fullVal Q 3611 = lowAt Q 20 41 := rfl
@[simp] theorem fullVal_3612 (Q : Nat → List Nat) :
    fullVal Q 3612 = lowAt Q 20 42 := rfl
@[simp] theorem fullVal_3613 (Q : Nat → List Nat) :
    fullVal Q 3613 = lowAt Q 20 43 := rfl
@[simp] theorem fullVal_3666 (Q : Nat → List Nat) :
    fullVal Q 3666 = highAt Q 20 40 := rfl
@[simp] theorem fullVal_3667 (Q : Nat → List Nat) :
    fullVal Q 3667 = highAt Q 20 41 := rfl
@[simp] theorem fullVal_3668 (Q : Nat → List Nat) :
    fullVal Q 3668 = highAt Q 20 42 := rfl
@[simp] theorem fullVal_3669 (Q : Nat → List Nat) :
    fullVal Q 3669 = highAt Q 20 43 := rfl
@[simp] theorem fullVal_3718 (Q : Nat → List Nat) :
    fullVal Q 3718 = lowAt Q 21 38 := rfl
@[simp] theorem fullVal_3719 (Q : Nat → List Nat) :
    fullVal Q 3719 = lowAt Q 21 39 := rfl
@[simp] theorem fullVal_3720 (Q : Nat → List Nat) :
    fullVal Q 3720 = lowAt Q 21 40 := rfl
@[simp] theorem fullVal_3721 (Q : Nat → List Nat) :
    fullVal Q 3721 = lowAt Q 21 41 := rfl
@[simp] theorem fullVal_3722 (Q : Nat → List Nat) :
    fullVal Q 3722 = lowAt Q 21 42 := rfl
@[simp] theorem fullVal_3723 (Q : Nat → List Nat) :
    fullVal Q 3723 = lowAt Q 21 43 := rfl
@[simp] theorem fullVal_3775 (Q : Nat → List Nat) :
    fullVal Q 3775 = highAt Q 21 39 := rfl
@[simp] theorem fullVal_3776 (Q : Nat → List Nat) :
    fullVal Q 3776 = highAt Q 21 40 := rfl
@[simp] theorem fullVal_3777 (Q : Nat → List Nat) :
    fullVal Q 3777 = highAt Q 21 41 := rfl
@[simp] theorem fullVal_3778 (Q : Nat → List Nat) :
    fullVal Q 3778 = highAt Q 21 42 := rfl
@[simp] theorem fullVal_3779 (Q : Nat → List Nat) :
    fullVal Q 3779 = highAt Q 21 43 := rfl
@[simp] theorem fullVal_3832 (Q : Nat → List Nat) :
    fullVal Q 3832 = lowAt Q 22 42 := rfl
@[simp] theorem fullVal_3833 (Q : Nat → List Nat) :
    fullVal Q 3833 = lowAt Q 22 43 := rfl
@[simp] theorem fullVal_3887 (Q : Nat → List Nat) :
    fullVal Q 3887 = highAt Q 22 41 := rfl
@[simp] theorem fullVal_3888 (Q : Nat → List Nat) :
    fullVal Q 3888 = highAt Q 22 42 := rfl
@[simp] theorem fullVal_3889 (Q : Nat → List Nat) :
    fullVal Q 3889 = highAt Q 22 43 := rfl
@[simp] theorem fullVal_3942 (Q : Nat → List Nat) :
    fullVal Q 3942 = lowAt Q 23 42 := rfl
@[simp] theorem fullVal_3943 (Q : Nat → List Nat) :
    fullVal Q 3943 = lowAt Q 23 43 := rfl
@[simp] theorem fullVal_3944 (Q : Nat → List Nat) :
    fullVal Q 3944 = lowAt Q 23 44 := rfl
@[simp] theorem fullVal_3998 (Q : Nat → List Nat) :
    fullVal Q 3998 = highAt Q 23 42 := rfl
@[simp] theorem fullVal_3999 (Q : Nat → List Nat) :
    fullVal Q 3999 = highAt Q 23 43 := rfl
@[simp] theorem fullVal_4000 (Q : Nat → List Nat) :
    fullVal Q 4000 = highAt Q 23 44 := rfl
@[simp] theorem fullVal_4052 (Q : Nat → List Nat) :
    fullVal Q 4052 = lowAt Q 24 42 := rfl
@[simp] theorem fullVal_4053 (Q : Nat → List Nat) :
    fullVal Q 4053 = lowAt Q 24 43 := rfl
@[simp] theorem fullVal_4054 (Q : Nat → List Nat) :
    fullVal Q 4054 = lowAt Q 24 44 := rfl
@[simp] theorem fullVal_4107 (Q : Nat → List Nat) :
    fullVal Q 4107 = highAt Q 24 41 := rfl
@[simp] theorem fullVal_4108 (Q : Nat → List Nat) :
    fullVal Q 4108 = highAt Q 24 42 := rfl
@[simp] theorem fullVal_4109 (Q : Nat → List Nat) :
    fullVal Q 4109 = highAt Q 24 43 := rfl
@[simp] theorem fullVal_4110 (Q : Nat → List Nat) :
    fullVal Q 4110 = highAt Q 24 44 := rfl
@[simp] theorem fullVal_4160 (Q : Nat → List Nat) :
    fullVal Q 4160 = lowAt Q 25 39 := rfl
@[simp] theorem fullVal_4161 (Q : Nat → List Nat) :
    fullVal Q 4161 = lowAt Q 25 40 := rfl
@[simp] theorem fullVal_4162 (Q : Nat → List Nat) :
    fullVal Q 4162 = lowAt Q 25 41 := rfl
@[simp] theorem fullVal_4163 (Q : Nat → List Nat) :
    fullVal Q 4163 = lowAt Q 25 42 := rfl
@[simp] theorem fullVal_4164 (Q : Nat → List Nat) :
    fullVal Q 4164 = lowAt Q 25 43 := rfl
@[simp] theorem fullVal_4165 (Q : Nat → List Nat) :
    fullVal Q 4165 = lowAt Q 25 44 := rfl
@[simp] theorem fullVal_4217 (Q : Nat → List Nat) :
    fullVal Q 4217 = highAt Q 25 40 := rfl
@[simp] theorem fullVal_4218 (Q : Nat → List Nat) :
    fullVal Q 4218 = highAt Q 25 41 := rfl
@[simp] theorem fullVal_4219 (Q : Nat → List Nat) :
    fullVal Q 4219 = highAt Q 25 42 := rfl
@[simp] theorem fullVal_4220 (Q : Nat → List Nat) :
    fullVal Q 4220 = highAt Q 25 43 := rfl
@[simp] theorem fullVal_4221 (Q : Nat → List Nat) :
    fullVal Q 4221 = highAt Q 25 44 := rfl
@[simp] theorem fullVal_4271 (Q : Nat → List Nat) :
    fullVal Q 4271 = lowAt Q 26 40 := rfl
@[simp] theorem fullVal_4272 (Q : Nat → List Nat) :
    fullVal Q 4272 = lowAt Q 26 41 := rfl
@[simp] theorem fullVal_4273 (Q : Nat → List Nat) :
    fullVal Q 4273 = lowAt Q 26 42 := rfl
@[simp] theorem fullVal_4274 (Q : Nat → List Nat) :
    fullVal Q 4274 = lowAt Q 26 43 := rfl
@[simp] theorem fullVal_4275 (Q : Nat → List Nat) :
    fullVal Q 4275 = lowAt Q 26 44 := rfl
@[simp] theorem fullVal_4326 (Q : Nat → List Nat) :
    fullVal Q 4326 = highAt Q 26 39 := rfl
@[simp] theorem fullVal_4327 (Q : Nat → List Nat) :
    fullVal Q 4327 = highAt Q 26 40 := rfl
@[simp] theorem fullVal_4328 (Q : Nat → List Nat) :
    fullVal Q 4328 = highAt Q 26 41 := rfl
@[simp] theorem fullVal_4329 (Q : Nat → List Nat) :
    fullVal Q 4329 = highAt Q 26 42 := rfl
@[simp] theorem fullVal_4330 (Q : Nat → List Nat) :
    fullVal Q 4330 = highAt Q 26 43 := rfl
@[simp] theorem fullVal_4331 (Q : Nat → List Nat) :
    fullVal Q 4331 = highAt Q 26 44 := rfl
@[simp] theorem fullVal_4380 (Q : Nat → List Nat) :
    fullVal Q 4380 = lowAt Q 27 39 := rfl
@[simp] theorem fullVal_4381 (Q : Nat → List Nat) :
    fullVal Q 4381 = lowAt Q 27 40 := rfl
@[simp] theorem fullVal_4382 (Q : Nat → List Nat) :
    fullVal Q 4382 = lowAt Q 27 41 := rfl
@[simp] theorem fullVal_4383 (Q : Nat → List Nat) :
    fullVal Q 4383 = lowAt Q 27 42 := rfl
@[simp] theorem fullVal_4384 (Q : Nat → List Nat) :
    fullVal Q 4384 = lowAt Q 27 43 := rfl
@[simp] theorem fullVal_4385 (Q : Nat → List Nat) :
    fullVal Q 4385 = lowAt Q 27 44 := rfl
@[simp] theorem fullVal_4436 (Q : Nat → List Nat) :
    fullVal Q 4436 = highAt Q 27 39 := rfl
@[simp] theorem fullVal_4437 (Q : Nat → List Nat) :
    fullVal Q 4437 = highAt Q 27 40 := rfl
@[simp] theorem fullVal_4438 (Q : Nat → List Nat) :
    fullVal Q 4438 = highAt Q 27 41 := rfl
@[simp] theorem fullVal_4439 (Q : Nat → List Nat) :
    fullVal Q 4439 = highAt Q 27 42 := rfl
@[simp] theorem fullVal_4440 (Q : Nat → List Nat) :
    fullVal Q 4440 = highAt Q 27 43 := rfl
@[simp] theorem fullVal_4441 (Q : Nat → List Nat) :
    fullVal Q 4441 = highAt Q 27 44 := rfl
@[simp] theorem fullVal_4489 (Q : Nat → List Nat) :
    fullVal Q 4489 = lowAt Q 28 38 := rfl
@[simp] theorem fullVal_4490 (Q : Nat → List Nat) :
    fullVal Q 4490 = lowAt Q 28 39 := rfl
@[simp] theorem fullVal_4491 (Q : Nat → List Nat) :
    fullVal Q 4491 = lowAt Q 28 40 := rfl
@[simp] theorem fullVal_4492 (Q : Nat → List Nat) :
    fullVal Q 4492 = lowAt Q 28 41 := rfl
@[simp] theorem fullVal_4493 (Q : Nat → List Nat) :
    fullVal Q 4493 = lowAt Q 28 42 := rfl
@[simp] theorem fullVal_4494 (Q : Nat → List Nat) :
    fullVal Q 4494 = lowAt Q 28 43 := rfl
@[simp] theorem fullVal_4495 (Q : Nat → List Nat) :
    fullVal Q 4495 = lowAt Q 28 44 := rfl
@[simp] theorem fullVal_4545 (Q : Nat → List Nat) :
    fullVal Q 4545 = highAt Q 28 38 := rfl
@[simp] theorem fullVal_4546 (Q : Nat → List Nat) :
    fullVal Q 4546 = highAt Q 28 39 := rfl
@[simp] theorem fullVal_4547 (Q : Nat → List Nat) :
    fullVal Q 4547 = highAt Q 28 40 := rfl
@[simp] theorem fullVal_4548 (Q : Nat → List Nat) :
    fullVal Q 4548 = highAt Q 28 41 := rfl
@[simp] theorem fullVal_4549 (Q : Nat → List Nat) :
    fullVal Q 4549 = highAt Q 28 42 := rfl
@[simp] theorem fullVal_4550 (Q : Nat → List Nat) :
    fullVal Q 4550 = highAt Q 28 43 := rfl
@[simp] theorem fullVal_4551 (Q : Nat → List Nat) :
    fullVal Q 4551 = highAt Q 28 44 := rfl
@[simp] theorem fullVal_4601 (Q : Nat → List Nat) :
    fullVal Q 4601 = lowAt Q 29 40 := rfl
@[simp] theorem fullVal_4602 (Q : Nat → List Nat) :
    fullVal Q 4602 = lowAt Q 29 41 := rfl
@[simp] theorem fullVal_4603 (Q : Nat → List Nat) :
    fullVal Q 4603 = lowAt Q 29 42 := rfl
@[simp] theorem fullVal_4604 (Q : Nat → List Nat) :
    fullVal Q 4604 = lowAt Q 29 43 := rfl
@[simp] theorem fullVal_4605 (Q : Nat → List Nat) :
    fullVal Q 4605 = lowAt Q 29 44 := rfl
@[simp] theorem fullVal_4657 (Q : Nat → List Nat) :
    fullVal Q 4657 = highAt Q 29 40 := rfl
@[simp] theorem fullVal_4658 (Q : Nat → List Nat) :
    fullVal Q 4658 = highAt Q 29 41 := rfl
@[simp] theorem fullVal_4659 (Q : Nat → List Nat) :
    fullVal Q 4659 = highAt Q 29 42 := rfl
@[simp] theorem fullVal_4660 (Q : Nat → List Nat) :
    fullVal Q 4660 = highAt Q 29 43 := rfl
@[simp] theorem fullVal_4661 (Q : Nat → List Nat) :
    fullVal Q 4661 = highAt Q 29 44 := rfl
@[simp] theorem fullVal_4711 (Q : Nat → List Nat) :
    fullVal Q 4711 = lowAt Q 30 40 := rfl
@[simp] theorem fullVal_4712 (Q : Nat → List Nat) :
    fullVal Q 4712 = lowAt Q 30 41 := rfl
@[simp] theorem fullVal_4713 (Q : Nat → List Nat) :
    fullVal Q 4713 = lowAt Q 30 42 := rfl
@[simp] theorem fullVal_4714 (Q : Nat → List Nat) :
    fullVal Q 4714 = lowAt Q 30 43 := rfl
@[simp] theorem fullVal_4715 (Q : Nat → List Nat) :
    fullVal Q 4715 = lowAt Q 30 44 := rfl
@[simp] theorem fullVal_4766 (Q : Nat → List Nat) :
    fullVal Q 4766 = highAt Q 30 39 := rfl
@[simp] theorem fullVal_4767 (Q : Nat → List Nat) :
    fullVal Q 4767 = highAt Q 30 40 := rfl
@[simp] theorem fullVal_4768 (Q : Nat → List Nat) :
    fullVal Q 4768 = highAt Q 30 41 := rfl
@[simp] theorem fullVal_4769 (Q : Nat → List Nat) :
    fullVal Q 4769 = highAt Q 30 42 := rfl
@[simp] theorem fullVal_4770 (Q : Nat → List Nat) :
    fullVal Q 4770 = highAt Q 30 43 := rfl
@[simp] theorem fullVal_4771 (Q : Nat → List Nat) :
    fullVal Q 4771 = highAt Q 30 44 := rfl
@[simp] theorem fullVal_4822 (Q : Nat → List Nat) :
    fullVal Q 4822 = lowAt Q 31 41 := rfl
@[simp] theorem fullVal_4823 (Q : Nat → List Nat) :
    fullVal Q 4823 = lowAt Q 31 42 := rfl
@[simp] theorem fullVal_4824 (Q : Nat → List Nat) :
    fullVal Q 4824 = lowAt Q 31 43 := rfl
@[simp] theorem fullVal_4825 (Q : Nat → List Nat) :
    fullVal Q 4825 = lowAt Q 31 44 := rfl
@[simp] theorem fullVal_4826 (Q : Nat → List Nat) :
    fullVal Q 4826 = lowAt Q 31 45 := rfl
@[simp] theorem fullVal_4879 (Q : Nat → List Nat) :
    fullVal Q 4879 = highAt Q 31 42 := rfl
@[simp] theorem fullVal_4880 (Q : Nat → List Nat) :
    fullVal Q 4880 = highAt Q 31 43 := rfl
@[simp] theorem fullVal_4881 (Q : Nat → List Nat) :
    fullVal Q 4881 = highAt Q 31 44 := rfl
@[simp] theorem fullVal_4882 (Q : Nat → List Nat) :
    fullVal Q 4882 = highAt Q 31 45 := rfl
@[simp] theorem fullVal_4934 (Q : Nat → List Nat) :
    fullVal Q 4934 = lowAt Q 32 43 := rfl
@[simp] theorem fullVal_4935 (Q : Nat → List Nat) :
    fullVal Q 4935 = lowAt Q 32 44 := rfl
@[simp] theorem fullVal_4936 (Q : Nat → List Nat) :
    fullVal Q 4936 = lowAt Q 32 45 := rfl
@[simp] theorem fullVal_4989 (Q : Nat → List Nat) :
    fullVal Q 4989 = highAt Q 32 42 := rfl
@[simp] theorem fullVal_4990 (Q : Nat → List Nat) :
    fullVal Q 4990 = highAt Q 32 43 := rfl
@[simp] theorem fullVal_4991 (Q : Nat → List Nat) :
    fullVal Q 4991 = highAt Q 32 44 := rfl
@[simp] theorem fullVal_4992 (Q : Nat → List Nat) :
    fullVal Q 4992 = highAt Q 32 45 := rfl
@[simp] theorem fullVal_5045 (Q : Nat → List Nat) :
    fullVal Q 5045 = lowAt Q 33 43 := rfl
@[simp] theorem fullVal_5046 (Q : Nat → List Nat) :
    fullVal Q 5046 = lowAt Q 33 44 := rfl
@[simp] theorem fullVal_5047 (Q : Nat → List Nat) :
    fullVal Q 5047 = lowAt Q 33 45 := rfl
@[simp] theorem fullVal_5101 (Q : Nat → List Nat) :
    fullVal Q 5101 = highAt Q 33 43 := rfl
@[simp] theorem fullVal_5102 (Q : Nat → List Nat) :
    fullVal Q 5102 = highAt Q 33 44 := rfl
@[simp] theorem fullVal_5103 (Q : Nat → List Nat) :
    fullVal Q 5103 = highAt Q 33 45 := rfl
@[simp] theorem fullVal_5155 (Q : Nat → List Nat) :
    fullVal Q 5155 = lowAt Q 34 43 := rfl
@[simp] theorem fullVal_5156 (Q : Nat → List Nat) :
    fullVal Q 5156 = lowAt Q 34 44 := rfl
@[simp] theorem fullVal_5157 (Q : Nat → List Nat) :
    fullVal Q 5157 = lowAt Q 34 45 := rfl
@[simp] theorem fullVal_5211 (Q : Nat → List Nat) :
    fullVal Q 5211 = highAt Q 34 43 := rfl
@[simp] theorem fullVal_5212 (Q : Nat → List Nat) :
    fullVal Q 5212 = highAt Q 34 44 := rfl
@[simp] theorem fullVal_5213 (Q : Nat → List Nat) :
    fullVal Q 5213 = highAt Q 34 45 := rfl

def fullWordSize (t : Nat) : Nat := junctionSize t + (pieces t).V.length

def UnionCoordinateValid (l : Location) : Prop :=
  20 ≤ l.phase ∧ l.phase ≤ 34 ∧ 22 ≤ l.column ∧
  l.column - 22 < fullWordSize l.phase

instance (l : Location) : Decidable (UnionCoordinateValid l) := by
  unfold UnionCoordinateValid
  infer_instance

theorem union_coordinates_checked : unionIDs.all (fun j =>
    match unionLocation j with
    | some l => decide (UnionCoordinateValid l)
    | none => false) = true := by decide +kernel

theorem union_location_valid {j : Nat} (hj : j ∈ unionIDs) :
    ∃ l, unionLocation j = some l ∧ UnionCoordinateValid l := by
  have h := List.all_eq_true.mp union_coordinates_checked j hj
  cases hl : unionLocation j with
  | none => simp only [hl, Bool.false_eq_true] at h
  | some l =>
    exact ⟨l, rfl, of_decide_eq_true (by simpa only [hl] using h)⟩

theorem fullWord_length (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (t : Nat) (ht : t < 76) :
    ((edge Q t).J ++ (edge Q t).V).length = fullWordSize t := by
  rw [List.length_append, source_length Q t ht (hQ t ht)]
  rfl

theorem union_coordinates_inside (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    {j : Nat} (hj : j ∈ unionIDs) :
    ∃ l, unionLocation j = some l ∧ 20 ≤ l.phase ∧ l.phase ≤ 34 ∧
      22 ≤ l.column ∧
      l.column - 22 < ((edge Q l.phase).J ++ (edge Q l.phase).V).length := by
  obtain ⟨l, hl, hv⟩ := union_location_valid hj
  rcases hv with ⟨ht0, ht1, hc, hi⟩
  refine ⟨l, hl, ht0, ht1, hc, ?_⟩
  rw [fullWord_length Q hQ l.phase (by omega)]
  exact hi

theorem selected_subset_union : ∀ j ∈ selectedIDs, j ∈ unionIDs := by
  have h : selectedIDs.all (fun j => unionIDs.contains j) = true := by decide +kernel
  intro j hj
  exact List.contains_iff.mp (List.all_eq_true.mp h j hj)

theorem projected_subset_union : ∀ j ∈ projectedRequiredIDs, j ∈ unionIDs := by
  have h : projectedRequiredIDs.all (fun j => unionIDs.contains j) = true := by decide +kernel
  intro j hj
  exact List.contains_iff.mp (List.all_eq_true.mp h j hj)

theorem narrowed_subset_union : ∀ j ∈ narrowedRequiredIDs, j ∈ unionIDs := by
  have h : narrowedRequiredIDs.all (fun j => unionIDs.contains j) = true := by decide +kernel
  intro j hj
  exact List.contains_iff.mp (List.all_eq_true.mp h j hj)

theorem coefficient_subset_union : ∀ j ∈ unionCoefficientIDs, j ∈ unionIDs := by
  have h : unionCoefficientIDs.all (fun j => unionIDs.contains j) = true := by decide +kernel
  intro j hj
  exact List.contains_iff.mp (List.all_eq_true.mp h j hj)

theorem carry_subset_union : ∀ j ∈ unionCarryIDs, j ∈ unionIDs := by
  have h : unionCarryIDs.all (fun j => unionIDs.contains j) = true := by decide +kernel
  intro j hj
  exact List.contains_iff.mp (List.all_eq_true.mp h j hj)

private theorem coefficient_kinds_checked : unionCoefficientIDs.all (fun j =>
    match unionLocation j with
    | some l => decide (l.kind = .p)
    | none => false) = true := by decide +kernel

private theorem carry_kinds_checked : unionCarryIDs.all (fun j =>
    match unionLocation j with
    | some l => decide (l.kind ≠ .p)
    | none => false) = true := by decide +kernel

theorem fullVal_coefficient_bounds (Q : Nat → List Nat)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    {j : Nat} (hj : j ∈ unionCoefficientIDs) :
    0 ≤ fullVal Q j ∧ fullVal Q j ≤ 18 := by
  obtain ⟨l, hl, ht0, ht1, hc, hi⟩ := union_location_valid (coefficient_subset_union j hj)
  have hk := List.all_eq_true.mp coefficient_kinds_checked j hj
  have hp : l.kind = .p := of_decide_eq_true (by simpa only [hl] using hk)
  simpa only [fullVal, hl, hp] using coefficientAt_bounds Q l.phase l.column (hE l.phase (by omega))

theorem fullVal_carry_bounds (Q : Nat → List Nat)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true)
    {j : Nat} (hj : j ∈ unionCarryIDs) :
    0 ≤ fullVal Q j ∧ fullVal Q j ≤ 1 := by
  obtain ⟨l, hl, ht0, ht1, hc, hi⟩ := union_location_valid (carry_subset_union j hj)
  have hk := List.all_eq_true.mp carry_kinds_checked j hj
  have hp : l.kind ≠ .p := of_decide_eq_true (by simpa only [hl] using hk)
  cases hkind : l.kind with
  | p => exact False.elim (hp hkind)
  | a =>
    simpa only [fullVal, hl, hkind] using lowAt_bounds Q l.phase l.column (hE l.phase (by omega))
  | b =>
    simpa only [fullVal, hl, hkind] using highAt_bounds Q l.phase l.column (hE l.phase (by omega))

#print axioms union_coordinates_checked
#print axioms union_location_valid
#print axioms fullWord_length
#print axioms union_coordinates_inside
#print axioms selected_subset_union
#print axioms projected_subset_union
#print axioms narrowed_subset_union
#print axioms fullVal_coefficient_bounds
#print axioms fullVal_carry_bounds

end N76PhysicalBridge
