import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
The retained ninth alternative has a complete five-row physical control
and a canonical six-number realization. Every displayed number is
divisible by11 and not divisible by3. No actual196 membership, F8
condition, or minimum-gap suffix geometry is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def residualSeedDigits : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 7
  | 3 => 0
  | 4 => 9
  | 5 => 2
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 1
  | 11 => 5
  | _ => 0

def residualR : Nat → Nat
  | 0 => 6
  | 1 => 1
  | 2 => 16
  | 3 => 9
  | 4 => 18
  | 5 => 11
  | 6 => 11
  | 7 => 18
  | 8 => 9
  | 9 => 16
  | 10 => 1
  | 11 => 6
  | _ => 0

def residualH : Nat → Nat
  | 0 => 12
  | 1 => 3
  | 2 => 13
  | 3 => 0
  | 4 => 18
  | 5 => 4
  | 6 => 4
  | 7 => 18
  | 8 => 0
  | 9 => 13
  | 10 => 3
  | 11 => 12
  | _ => 0

def residualQ : Nat → Nat
  | 0 => 3
  | 1 => 6
  | 2 => 7
  | 3 => 4
  | 4 => 9
  | 5 => 13
  | 6 => 8
  | 7 => 13
  | 8 => 9
  | 9 => 4
  | 10 => 7
  | 11 => 6
  | 12 => 3
  | _ => 0

def residualA : Nat → Nat
  | 0 => 6
  | 1 => 12
  | 2 => 14
  | 3 => 9
  | 4 => 9
  | 5 => 6
  | 6 => 18
  | 7 => 6
  | 8 => 9
  | 9 => 9
  | 10 => 14
  | 11 => 12
  | 12 => 6
  | _ => 0

def residualB : Nat → Nat
  | 0 => 13
  | 1 => 5
  | 2 => 9
  | 3 => 9
  | 4 => 9
  | 5 => 14
  | 6 => 16
  | 7 => 14
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 5
  | 12 => 13
  | _ => 0

private theorem checked_finite (M : Nat) (P : Nat → Prop) [DecidablePred P]
    (h : (List.range M).all (fun i => decide (P i)) = true) :
    ∀ i, i < M → P i := by
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (List.mem_range.mpr hi))

private theorem admissible_checked
    (M : Nat) (s : Nat → Nat) (hM : 0 < M) (h0 : 0 < s 0)
    (hc : (List.range M).all (fun i => decide
      (s i ≤ 18 ∧ s i = s (M-1-i) ∧ (i = M-1-i → s i % 2 = 0))) = true) :
    Admissible M s := by
  have hall := checked_finite M
    (fun i => s i ≤ 18 ∧ s i = s (M-1-i) ∧ (i = M-1-i → s i % 2 = 0)) hc
  refine ⟨hM, h0, ?_, ?_, ?_⟩
  · intro i hi
    exact (hall i hi).1
  · intro i hi
    exact (hall i hi).2.1
  · intro i hi he
    exact (hall i hi).2.2 he

/-- Four full physical joins realize the surviving a3=9/q3=4 branch.
The explicit seed has five exact numeric reverse-add successors. -/
theorem physical_surviving_nine_div11_control :
    Admissible 12 residualR ∧
    Admissible 12 residualH ∧
    Admissible 13 residualQ ∧
    Admissible 13 residualA ∧
    Admissible 13 residualB ∧
    carry residualR 12 = 0 ∧
    carry residualH 12 = 1 ∧
    carry residualQ 13 = 0 ∧
    carry residualA 13 = 0 ∧
    nextWidth residualR 12 = 12 ∧
    nextWidth residualH 12 = 13 ∧
    nextWidth residualQ 13 = 13 ∧
    nextWidth residualA 13 = 13 ∧
    (∀ i, i < 12 → nextColumns residualR 12 i = residualH i) ∧
    (∀ i, i < 13 → nextColumns residualH 12 i = residualQ i) ∧
    (∀ i, i < 13 → nextColumns residualQ 13 i = residualA i) ∧
    (∀ i, i < 13 → nextColumns residualA 13 i = residualB i) ∧
    residualA 0 = 6 ∧
    residualA 1 = 12 ∧
    residualA 2 = 14 ∧
    residualA 3 = 9 ∧
    residualQ 0 = 3 ∧
    residualQ 1 = 6 ∧
    residualQ 2 = 7 ∧
    residualQ 3 = 4 ∧
    nextColumns residualA 13 0 = 13 ∧
    nextColumns residualA 13 1 = 5 ∧
    nextColumns residualA 13 2 = 9 ∧
    nextColumns residualA 13 3 = 9 ∧
    carry residualA 4 = 1 ∧
    carry residualA 9 = 0 ∧
    carry residualQ 4 = 0 ∧
    carry residualQ 9 = 1 ∧
    residualH 0 = 12 ∧
    value residualR 12 = 627092290616 ∧
    value residualH 12 = 1243184581342 ∧
    value residualQ 13 = 3675039394763 ∧
    value residualA 13 = 7349978700526 ∧
    value residualB 13 = 13600057499963 ∧
    value residualR 12 % 11 = 0 ∧
    value residualH 12 % 11 = 0 ∧
    value residualQ 13 % 11 = 0 ∧
    value residualA 13 % 11 = 0 ∧
    value residualB 13 % 11 = 0 ∧
    value residualR 12 % 3 = 2 ∧
    value residualH 12 % 3 = 1 ∧
    value residualQ 13 % 3 = 2 ∧
    value residualA 13 % 3 = 1 ∧
    value residualB 13 % 3 = 2 ∧
    Canonical 519999290701 residualSeedDigits 12 ∧
    (∀ i, i < 12 → columnSum residualSeedDigits 12 i = residualR i) ∧
    Lychrel196.step 519999290701 = 627092290616 ∧
    Lychrel196.step 627092290616 = 1243184581342 ∧
    Lychrel196.step 1243184581342 = 3675039394763 ∧
    Lychrel196.step 3675039394763 = 7349978700526 ∧
    Lychrel196.step 7349978700526 = 13600057499963 ∧
    519999290701 % 11 = 0 ∧
    519999290701 % 3 = 1 := by
  have hseed : Canonical 519999290701 residualSeedDigits 12 := by
    refine ⟨by decide, ?_, by decide, by decide⟩
    exact checked_finite 12 (fun i => residualSeedDigits i ≤ 9) (by decide)
  exact ⟨admissible_checked 12 residualR (by decide) (by decide) (by decide),
    admissible_checked 12 residualH (by decide) (by decide) (by decide),
    admissible_checked 13 residualQ (by decide) (by decide) (by decide),
    admissible_checked 13 residualA (by decide) (by decide) (by decide),
    admissible_checked 13 residualB (by decide) (by decide) (by decide),
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    checked_finite 12 (fun i => nextColumns residualR 12 i = residualH i) (by decide),
    checked_finite 13 (fun i => nextColumns residualH 12 i = residualQ i) (by decide),
    checked_finite 13 (fun i => nextColumns residualQ 13 i = residualA i) (by decide),
    checked_finite 13 (fun i => nextColumns residualA 13 i = residualB i) (by decide),
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    hseed,
    checked_finite 12 (fun i => columnSum residualSeedDigits 12 i = residualR i) (by decide),
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide⟩

#print axioms physical_surviving_nine_div11_control

end P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl
