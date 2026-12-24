import P196.K1WindowRetention.Scans
import P196.K1MaskNormalization.PairSum

/-!
SOURCE-ONLY DRAFT. Complete natural-mask transcription of one original
Search::feasible update. Researcher 75 owns the imported sparse pairSum proof.
The two unconditional boundary insertions are preserved. Their retention
requires the SAME concrete continuation to agree with the prescribed lattice;
no inclusion statement for arbitrary future trajectories is asserted.
-/
namespace P196.K1WindowRetention
open P196.K1MaskNormalization
set_option autoImplicit false
set_option Elab.async false

def halfLength (n : Nat) : Nat := (n + 1) / 2
def halfShift (n g : Nat) : Nat := halfLength (n + g) - halfLength n
def isOdd (n : Nat) : Bool := decide (n % 2 = 1)

theorem halfShift_zero (n : Nat) : halfShift n 0 = 0 := by
  simp [halfShift]

theorem halfShift_le_one {n g : Nat} (hg : g ≤ 1) : halfShift n g ≤ 1 := by
  simp only [halfShift, halfLength]
  omega

theorem halfShift_odd_growth {n : Nat} (hn : n % 2 = 1) :
    halfShift n 1 = 0 := by
  simp only [halfShift, halfLength]
  omega

theorem halfShift_even_growth {n : Nat} (hn : n % 2 = 0) :
    halfShift n 1 = 1 := by
  simp only [halfShift, halfLength]
  omega

/-- Both selections preserve the exact g == 0 / g == 1 source indices. -/
def leftSource (K n g : Nat) (U D : Row) (j : Nat) : Nat :=
  let i := j + halfShift n g
  if g = 0 then U i else if i < K then U i else D (K - 1)

def rightSource (K n g : Nat) (U D : Row) (j : Nat) : Nat :=
  let i := j + halfShift n g
  if g = 0 then
    if isOdd n = true ∧ i = K - 1 then U i else D i
  else D (i - 1)

theorem selected_sources_retain {K n g j : Nat} {UM DM U D : Row}
    (hK : 0 < K) (hg : g ≤ 1) (hj2 : 2 ≤ j) (hjK : j < K)
    (hU : Represents K UM U) (hD : Represents K DM D) :
    Has (leftSource K n g UM DM j) (leftSource K n g U D j) ∧
    Has (rightSource K n g UM DM j) (rightSource K n g U D j) := by
  by_cases hg0 : g = 0
  · subst g
    simp only [leftSource, rightSource, halfShift_zero, Nat.add_zero, if_pos rfl]
    constructor
    · exact hU j hjK
    · by_cases hc : isOdd n = true ∧ j = K - 1
      · simp only [if_pos hc]
        exact hU j hjK
      · simp only [if_neg hc]
        exact hD j hjK
  · have hs := halfShift_le_one (n := n) hg
    have hi : j + halfShift n g ≤ K := by omega
    have hiz : 0 < j + halfShift n g := by omega
    simp only [leftSource, rightSource, if_neg hg0]
    constructor
    · by_cases hiK : j + halfShift n g < K
      · simp only [if_pos hiK]
        exact hU _ hiK
      · simp only [if_neg hiK]
        exact hD _ (by omega)
    · exact hD _ (by omega)

structure Frame where
  base : Nat
  width : Nat
  length : Nat
  growth : Nat
  incoming : Nat
  required : Row

/-- width is K = w + 10, hence the original frozen prefix is exactly ten cells. -/
structure FrameLegal (F : Frame) : Prop where
  baseLower : 2 ≤ F.base
  baseUpper : F.base ≤ 32
  widthLower : 11 ≤ F.width
  widthUpper : F.width < 128
  growthBit : F.growth ≤ 1
  incomingBit : F.incoming ≤ 1
  requiredBound : ∀ j, j < 10 → F.required j ≤ 2 * F.base - 2

def maskUp (F : Frame) (S : Row) : Row :=
  upMaskDigit F.base S (singleton F.incoming)

def maskDown (F : Frame) (S : Row) : Row :=
  downMaskDigit F.base F.width (isOdd F.length) S (singleton F.incoming)

def scalarUp (F : Frame) (X : Row) : Row := upDigit F.base X F.incoming
def scalarDown (F : Frame) (X : Row) : Row :=
  downDigit F.base F.width (isOdd F.length) X F.incoming

def possible (F : Frame) (S : Row) (j : Nat) : Nat :=
  PairSum.pairSum
    (leftSource F.width F.length F.growth (maskUp F S) (maskDown F S) j)
    (rightSource F.width F.length F.growth (maskUp F S) (maskDown F S) j)

def nextValue (F : Frame) (X : Row) (j : Nat) : Nat :=
  leftSource F.width F.length F.growth (scalarUp F X) (scalarDown F X) j +
  rightSource F.width F.length F.growth (scalarUp F X) (scalarDown F X) j

/-- Exact scalar trajectory contract. It contains the numerical transition,
the original bounded coefficients, the frozen lattice equations, and both
centre parities. It does NOT assume mask inclusion or acceptance. -/
structure ConcreteStep (F : Frame) (X Y : Row) : Prop where
  sourceBound : LegalRow F.base F.width X
  sourceEven : isOdd F.length = true → X (F.width - 1) % 2 = 0
  transition : ∀ j, 2 ≤ j → j < F.width → Y j = nextValue F X j
  frozen : ∀ j, j < 10 → Y j = F.required j
  targetBound : LegalRow F.base F.width Y
  targetEven : isOdd (F.length + F.growth) = true → Y (F.width - 1) % 2 = 0

theorem possible_retains {F : Frame} {S X : Row} {j : Nat}
    (hF : FrameLegal F) (hX : LegalRow F.base F.width X)
    (hS : Represents F.width S X) (hj2 : 2 ≤ j) (hjK : j < F.width) :
    Has (possible F S j) (nextValue F X j) := by
  have hU : Represents F.width (maskUp F S) (scalarUp F X) := by
    intro i hi
    exact upDigit_retains hF.baseLower hX hS hF.incomingBit
      (singleton_has F.incoming) hi
  have hD : Represents F.width (maskDown F S) (scalarDown F X) := by
    intro i hi
    exact downDigit_retains hF.baseLower hX hS hF.incomingBit
      (singleton_has F.incoming) hi
  have hp := selected_sources_retain (n := F.length) (by have := hF.widthLower; omega)
    hF.growthBit hj2 hjK hU hD
  exact PairSum.pairSum_sound hp.1 hp.2

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allBelow k p && p k

theorem allBelow_true {k : Nat} {p : Nat → Bool}
    (hp : ∀ i, i < k → p i = true) : allBelow k p = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprev : allBelow k p = true := ih (fun i hi => hp i (by omega))
      simp only [allBelow, hprev, hp k (by omega), Bool.true_and]

def latticePass (F : Frame) (S : Row) : Bool :=
  allBelow F.width fun j =>
    if 2 ≤ j ∧ j < 10 then
      decide (possible F S j &&& singleton (F.required j) ≠ 0)
    else true

/-- The first two rows are inserted without testing reachability, exactly as
in the original. The remaining frozen rows replace their possible masks only
after latticePass establishes a nonempty intersection. -/
def rawNextMask (F : Frame) (S : Row) (j : Nat) : Nat :=
  if j < 2 then singleton (F.required j)
  else if j < 10 then singleton (F.required j)
  else possible F S j

def nextMask (F : Frame) (S : Row) (j : Nat) : Nat :=
  if isOdd (F.length + F.growth) = true ∧ j = F.width - 1 then
    rawNextMask F S j &&& evenMask F.base
  else rawNextMask F S j

def oneStep (F : Frame) (S : Row) : Option Row :=
  if latticePass F S = true then
    if isOdd (F.length + F.growth) = true ∧ nextMask F S (F.width - 1) = 0 then
      none
    else some (nextMask F S)
  else none

theorem latticePass_of_concrete {F : Frame} {S X Y : Row}
    (hF : FrameLegal F) (hXY : ConcreteStep F X Y)
    (hS : Represents F.width S X) : latticePass F S = true := by
  apply allBelow_true
  intro j hj
  by_cases hguard : 2 ≤ j ∧ j < 10
  · have hposs := possible_retains hF hXY.sourceBound hS hguard.1 hj
    have hy := hXY.transition j hguard.1 hj
    have hreq := hXY.frozen j hguard.2
    have hbit : Has (possible F S j) (F.required j) := by
      rw [← hreq, hy]
      exact hposs
    have hnon := nonzero_of_has (has_and hbit (singleton_has (F.required j)))
    simpa only [if_pos hguard, decide_eq_true_eq] using hnon
  · simp only [if_neg hguard]

theorem rawNextMask_retains {F : Frame} {S X Y : Row}
    (hF : FrameLegal F) (hXY : ConcreteStep F X Y)
    (hS : Represents F.width S X) : Represents F.width (rawNextMask F S) Y := by
  intro j hj
  by_cases htwo : j < 2
  · rw [rawNextMask, if_pos htwo, hXY.frozen j (by omega)]
    exact singleton_has _
  · by_cases hten : j < 10
    · rw [rawNextMask, if_neg htwo, if_pos hten, hXY.frozen j hten]
      exact singleton_has _
    · rw [rawNextMask, if_neg htwo, if_neg hten,
        hXY.transition j (by omega) hj]
      exact possible_retains hF hXY.sourceBound hS (by omega) hj

theorem nextMask_retains {F : Frame} {S X Y : Row}
    (hF : FrameLegal F) (hXY : ConcreteStep F X Y)
    (hS : Represents F.width S X) : Represents F.width (nextMask F S) Y := by
  intro j hj
  have hraw := rawNextMask_retains hF hXY hS j hj
  by_cases hc : isOdd (F.length + F.growth) = true ∧ j = F.width - 1
  · rw [nextMask, if_pos hc]
    apply has_and hraw
    apply evenMask_retains hF.baseLower (hXY.targetBound j hj)
    rw [hc.2]
    exact hXY.targetEven hc.1
  · simpa only [nextMask, if_neg hc] using hraw

/-- Complete one-step retention, including both actual rejection sites. -/
theorem oneStep_retains {F : Frame} {S X Y : Row}
    (hF : FrameLegal F) (hXY : ConcreteStep F X Y)
    (hS : Represents F.width S X) :
    oneStep F S = some (nextMask F S) ∧
      Represents F.width (nextMask F S) Y := by
  have hpass := latticePass_of_concrete hF hXY hS
  have hrep := nextMask_retains hF hXY hS
  have hlast : F.width - 1 < F.width := by have := hF.widthLower; omega
  have hnon := nonzero_of_has (hrep (F.width - 1) hlast)
  constructor
  · simp only [oneStep, hpass, if_pos rfl, hnon, and_false, if_false]
    rfl
  · exact hrep

#print axioms selected_sources_retain
#print axioms possible_retains
#print axioms latticePass_of_concrete
#print axioms nextMask_retains
#print axioms oneStep_retains
end P196.K1WindowRetention
