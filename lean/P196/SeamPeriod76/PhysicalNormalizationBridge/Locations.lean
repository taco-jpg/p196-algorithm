import P196.SeamPeriod76.PhysicalNormalizationBridge.Core

/-! The 79 IDs are copied from the original N76 names.json, SHA256
073c2dd74aa1ae20c05af471a34c2d3f24c83bbfa4c1a02f9963e06a3d692228.
For phases 20..32 the emitter starts the junction at physical column 22.
The valuation extracts actual normalization carries from the accepted edge. -/

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11

inductive Kind where | p | a | b
  deriving DecidableEq, Repr

structure Location where
  kind : Kind
  phase : Nat
  column : Nat
  deriving DecidableEq, Repr

def location : Nat → Option Location
  | 376 => some ⟨.p, 20, 40⟩
  | 377 => some ⟨.p, 20, 41⟩
  | 392 => some ⟨.p, 21, 38⟩
  | 393 => some ⟨.p, 21, 39⟩
  | 394 => some ⟨.p, 21, 40⟩
  | 395 => some ⟨.p, 21, 41⟩
  | 411 => some ⟨.p, 22, 39⟩
  | 412 => some ⟨.p, 22, 40⟩
  | 413 => some ⟨.p, 22, 41⟩
  | 448 => some ⟨.p, 24, 41⟩
  | 449 => some ⟨.p, 24, 42⟩
  | 464 => some ⟨.p, 25, 39⟩
  | 465 => some ⟨.p, 25, 40⟩
  | 466 => some ⟨.p, 25, 41⟩
  | 467 => some ⟨.p, 25, 42⟩
  | 482 => some ⟨.p, 26, 39⟩
  | 483 => some ⟨.p, 26, 40⟩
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
  | 592 => some ⟨.p, 32, 42⟩
  | 593 => some ⟨.p, 32, 43⟩
  | 3611 => some ⟨.a, 20, 41⟩
  | 3666 => some ⟨.b, 20, 40⟩
  | 3667 => some ⟨.b, 20, 41⟩
  | 3718 => some ⟨.a, 21, 38⟩
  | 3775 => some ⟨.b, 21, 39⟩
  | 3776 => some ⟨.b, 21, 40⟩
  | 3887 => some ⟨.b, 22, 41⟩
  | 4052 => some ⟨.a, 24, 42⟩
  | 4107 => some ⟨.b, 24, 41⟩
  | 4108 => some ⟨.b, 24, 42⟩
  | 4160 => some ⟨.a, 25, 39⟩
  | 4217 => some ⟨.b, 25, 40⟩
  | 4218 => some ⟨.b, 25, 41⟩
  | 4273 => some ⟨.a, 26, 42⟩
  | 4326 => some ⟨.b, 26, 39⟩
  | 4327 => some ⟨.b, 26, 40⟩
  | 4328 => some ⟨.b, 26, 41⟩
  | 4329 => some ⟨.b, 26, 42⟩
  | 4380 => some ⟨.a, 27, 39⟩
  | 4436 => some ⟨.b, 27, 39⟩
  | 4437 => some ⟨.b, 27, 40⟩
  | 4438 => some ⟨.b, 27, 41⟩
  | 4489 => some ⟨.a, 28, 38⟩
  | 4493 => some ⟨.a, 28, 42⟩
  | 4545 => some ⟨.b, 28, 38⟩
  | 4546 => some ⟨.b, 28, 39⟩
  | 4547 => some ⟨.b, 28, 40⟩
  | 4548 => some ⟨.b, 28, 41⟩
  | 4549 => some ⟨.b, 28, 42⟩
  | 4601 => some ⟨.a, 29, 40⟩
  | 4657 => some ⟨.b, 29, 40⟩
  | 4658 => some ⟨.b, 29, 41⟩
  | 4713 => some ⟨.a, 30, 42⟩
  | 4714 => some ⟨.a, 30, 43⟩
  | 4766 => some ⟨.b, 30, 39⟩
  | 4767 => some ⟨.b, 30, 40⟩
  | 4768 => some ⟨.b, 30, 41⟩
  | 4769 => some ⟨.b, 30, 42⟩
  | 4822 => some ⟨.a, 31, 41⟩
  | 4879 => some ⟨.b, 31, 42⟩
  | _ => none

def evaluate (Q : Nat → List Nat) (l : Location) : Nat :=
  let E := edge Q l.phase
  let i := l.column - 22
  match l.kind with
  | .p => coeff E i
  | .a => lowCarry E i
  | .b => highCarry E i

def valuation (Q : Nat → List Nat) (j : Nat) : Int :=
  match location j with
  | some l => evaluate Q l
  | none => 0

def fullCoefficientIDs : List Nat := [392, 393, 394, 411, 412, 464, 465, 482, 483, 500, 501, 502, 517, 518, 519, 536, 537, 538, 554, 555, 556, 572, 573]
def carryIDs : List Nat := [3611, 3666, 3667, 3718, 3775, 3776, 3887, 4052, 4107, 4108, 4160, 4217, 4218, 4273, 4326, 4327, 4328, 4329, 4380, 4436, 4437, 4438, 4489, 4493, 4545, 4546, 4547, 4548, 4549, 4601, 4657, 4658, 4713, 4714, 4766, 4767, 4768, 4769, 4822, 4879]

private theorem coeff_domain {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    (coeff E i : Int) ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
  have hb := coeff_le h i
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private theorem lowCarry_domain {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    (lowCarry E i : Int) ∈ [0, 1] := by
  have hb := lowCarry_le h i
  simp only [List.mem_cons, List.not_mem_nil]
  omega

private theorem highCarry_domain {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    (highCarry E i : Int) ∈ [0, 1] := by
  have hb := highCarry_le h i
  simp only [List.mem_cons, List.not_mem_nil]
  omega

theorem full_coefficient_domains (Q : Nat → List Nat)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ j ∈ fullCoefficientIDs, valuation Q j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
  intro j hj
  simp only [fullCoefficientIDs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coeff_domain (hE 21 (by decide)) 16
  · exact coeff_domain (hE 21 (by decide)) 17
  · exact coeff_domain (hE 21 (by decide)) 18
  · exact coeff_domain (hE 22 (by decide)) 17
  · exact coeff_domain (hE 22 (by decide)) 18
  · exact coeff_domain (hE 25 (by decide)) 17
  · exact coeff_domain (hE 25 (by decide)) 18
  · exact coeff_domain (hE 26 (by decide)) 17
  · exact coeff_domain (hE 26 (by decide)) 18
  · exact coeff_domain (hE 27 (by decide)) 17
  · exact coeff_domain (hE 27 (by decide)) 18
  · exact coeff_domain (hE 27 (by decide)) 19
  · exact coeff_domain (hE 28 (by decide)) 16
  · exact coeff_domain (hE 28 (by decide)) 17
  · exact coeff_domain (hE 28 (by decide)) 18
  · exact coeff_domain (hE 29 (by decide)) 17
  · exact coeff_domain (hE 29 (by decide)) 18
  · exact coeff_domain (hE 29 (by decide)) 19
  · exact coeff_domain (hE 30 (by decide)) 17
  · exact coeff_domain (hE 30 (by decide)) 18
  · exact coeff_domain (hE 30 (by decide)) 19
  · exact coeff_domain (hE 31 (by decide)) 18
  · exact coeff_domain (hE 31 (by decide)) 19

theorem carry_domains (Q : Nat → List Nat)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ j ∈ carryIDs, valuation Q j ∈ [0, 1] := by
  intro j hj
  simp only [carryIDs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowCarry_domain (hE 20 (by decide)) 19
  · exact highCarry_domain (hE 20 (by decide)) 18
  · exact highCarry_domain (hE 20 (by decide)) 19
  · exact lowCarry_domain (hE 21 (by decide)) 16
  · exact highCarry_domain (hE 21 (by decide)) 17
  · exact highCarry_domain (hE 21 (by decide)) 18
  · exact highCarry_domain (hE 22 (by decide)) 19
  · exact lowCarry_domain (hE 24 (by decide)) 20
  · exact highCarry_domain (hE 24 (by decide)) 19
  · exact highCarry_domain (hE 24 (by decide)) 20
  · exact lowCarry_domain (hE 25 (by decide)) 17
  · exact highCarry_domain (hE 25 (by decide)) 18
  · exact highCarry_domain (hE 25 (by decide)) 19
  · exact lowCarry_domain (hE 26 (by decide)) 20
  · exact highCarry_domain (hE 26 (by decide)) 17
  · exact highCarry_domain (hE 26 (by decide)) 18
  · exact highCarry_domain (hE 26 (by decide)) 19
  · exact highCarry_domain (hE 26 (by decide)) 20
  · exact lowCarry_domain (hE 27 (by decide)) 17
  · exact highCarry_domain (hE 27 (by decide)) 17
  · exact highCarry_domain (hE 27 (by decide)) 18
  · exact highCarry_domain (hE 27 (by decide)) 19
  · exact lowCarry_domain (hE 28 (by decide)) 16
  · exact lowCarry_domain (hE 28 (by decide)) 20
  · exact highCarry_domain (hE 28 (by decide)) 16
  · exact highCarry_domain (hE 28 (by decide)) 17
  · exact highCarry_domain (hE 28 (by decide)) 18
  · exact highCarry_domain (hE 28 (by decide)) 19
  · exact highCarry_domain (hE 28 (by decide)) 20
  · exact lowCarry_domain (hE 29 (by decide)) 18
  · exact highCarry_domain (hE 29 (by decide)) 18
  · exact highCarry_domain (hE 29 (by decide)) 19
  · exact lowCarry_domain (hE 30 (by decide)) 20
  · exact lowCarry_domain (hE 30 (by decide)) 21
  · exact highCarry_domain (hE 30 (by decide)) 17
  · exact highCarry_domain (hE 30 (by decide)) 18
  · exact highCarry_domain (hE 30 (by decide)) 19
  · exact highCarry_domain (hE 30 (by decide)) 20
  · exact lowCarry_domain (hE 31 (by decide)) 19
  · exact highCarry_domain (hE 31 (by decide)) 20

end N76PhysicalBridge
