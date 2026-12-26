import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

Two specified finite calculations, with no candidate search. The first
is a genuine positive-numeric four-step control for paired10/4/18/9.
It has seed residues4 modulo11 and0 modulo3, so it is not an actual196
modular control. The second is exactly the requested addition7*10^6:
its residues become0 modulo11 and1 modulo3, but the final fourth paired
coefficient is8. It is retained as a rejected104189 candidate.

Every finite equality uses ordinary kernel evaluation through decide.
Canonical admissibility and decimal widths reuse public Foundation APIs.
No native evaluation, accepted proof replay or actual196 occurrence is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def controlValue : Nat → Nat
  | 0 => 1000900995549
  | 1 => 10456891085550
  | 2 => 16014910950951
  | 3 => 31920812892012
  | 4 => 52950634694925
  | _ => 0

def controlWidth (r : Nat) : Nat := if r = 0 then 13 else 14

def controlDigits (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 9, 4, 5, 5, 9, 9, 0, 0, 9, 0, 0, 0, 1 ]
    | 1 => [ 0, 5, 5, 5, 8, 0, 1, 9, 8, 6, 5, 4, 0, 1 ]
    | 2 => [ 1, 5, 9, 0, 5, 9, 0, 1, 9, 4, 1, 0, 6, 1 ]
    | 3 => [ 2, 1, 0, 2, 9, 8, 2, 1, 8, 0, 2, 9, 1, 3 ]
    | 4 => [ 5, 2, 9, 4, 9, 6, 4, 3, 6, 0, 5, 9, 2, 5 ]
    | _ => []
  ds.getD i 0

def controlCoefficients (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 10, 4, 5, 5, 18, 9, 0, 9, 18, 5, 5, 4, 10 ]
    | 1 => [ 1, 5, 9, 10, 14, 8, 10, 10, 8, 14, 10, 9, 5, 1 ]
    | 2 => [ 2, 11, 9, 1, 9, 18, 1, 1, 18, 9, 1, 9, 11, 2 ]
    | 3 => [ 5, 2, 9, 4, 9, 16, 3, 3, 16, 9, 4, 9, 2, 5 ]
    | 4 => [ 10, 4, 18, 9, 9, 12, 7, 7, 12, 9, 9, 18, 4, 10 ]
    | _ => []
  ds.getD i 0

def controlRow (r : Nat) : Nat → Nat :=
  columnSum (controlDigits r) (controlWidth r)

def controlClock (r : Nat) : Nat := if r = 0 then 1 else 0

def changedValue : Nat → Nat
  | 0 => 1000907995549
  | 1 => 10456905085550
  | 2 => 16014956050951
  | 3 => 31920021992012
  | 4 => 52949933994925
  | _ => 0

def changedDigits (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 9, 4, 5, 5, 9, 9, 7, 0, 9, 0, 0, 0, 1 ]
    | 1 => [ 0, 5, 5, 5, 8, 0, 5, 0, 9, 6, 5, 4, 0, 1 ]
    | 2 => [ 1, 5, 9, 0, 5, 0, 6, 5, 9, 4, 1, 0, 6, 1 ]
    | 3 => [ 2, 1, 0, 2, 9, 9, 1, 2, 0, 0, 2, 9, 1, 3 ]
    | 4 => [ 5, 2, 9, 4, 9, 9, 3, 3, 9, 9, 4, 9, 2, 5 ]
    | _ => []
  ds.getD i 0

def changedCoefficients (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 10, 4, 5, 5, 18, 9, 14, 9, 18, 5, 5, 4, 10 ]
    | 1 => [ 1, 5, 9, 10, 14, 9, 5, 5, 9, 14, 10, 9, 5, 1 ]
    | 2 => [ 2, 11, 9, 1, 9, 9, 11, 11, 9, 9, 1, 9, 11, 2 ]
    | 3 => [ 5, 2, 9, 4, 9, 9, 3, 3, 9, 9, 4, 9, 2, 5 ]
    | 4 => [ 10, 4, 18, 8, 18, 18, 6, 6, 18, 18, 8, 18, 4, 10 ]
    | _ => []
  ds.getD i 0

def changedRow (r : Nat) : Nat → Nat :=
  columnSum (changedDigits r) (controlWidth r)

private theorem canonical_of_finite
    (n L : Nat) (digits : Nat → Nat)
    (hL : 0 < L) (hDigits : ∀ i : Fin L, digits i.val ≤ 9)
    (hLead : 0 < digits (L-1)) (hValue : value digits L = n) :
    Canonical n digits L := by
  refine ⟨hL, ?_, hLead, hValue⟩
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem control_canonical (r : Fin 5) :
    Canonical (controlValue r.val) (controlDigits r.val) (controlWidth r.val) := by
  have hWidth : ∀ t : Fin 5, 0 < controlWidth t.val := by decide
  have hDigits : ∀ t : Fin 5, ∀ i : Fin (controlWidth t.val),
      controlDigits t.val i.val ≤ 9 := by decide
  have hLead : ∀ t : Fin 5,
      0 < controlDigits t.val (controlWidth t.val - 1) := by decide
  have hValue : ∀ t : Fin 5,
      value (controlDigits t.val) (controlWidth t.val) = controlValue t.val := by decide
  exact canonical_of_finite (controlValue r.val) (controlWidth r.val)
    (controlDigits r.val) (hWidth r) (hDigits r) (hLead r) (hValue r)

private theorem changed_canonical (r : Fin 5) :
    Canonical (changedValue r.val) (changedDigits r.val) (controlWidth r.val) := by
  have hWidth : ∀ t : Fin 5, 0 < controlWidth t.val := by decide
  have hDigits : ∀ t : Fin 5, ∀ i : Fin (controlWidth t.val),
      changedDigits t.val i.val ≤ 9 := by decide
  have hLead : ∀ t : Fin 5,
      0 < changedDigits t.val (controlWidth t.val - 1) := by decide
  have hValue : ∀ t : Fin 5,
      value (changedDigits t.val) (controlWidth t.val) = changedValue t.val := by decide
  exact canonical_of_finite (changedValue r.val) (controlWidth r.val)
    (changedDigits r.val) (hWidth r) (hDigits r) (hLead r) (hValue r)

private theorem control_full_join :
    ∀ r : Fin 4, ∀ i, i < controlWidth (r.val+1) →
      nextColumns (controlRow r.val) (controlWidth r.val) i =
        controlRow (r.val+1) i := by
  have hFinite : ∀ r : Fin 4, ∀ i : Fin (controlWidth (r.val+1)),
      nextColumns (controlRow r.val) (controlWidth r.val) i.val =
        controlRow (r.val+1) i.val := by decide
  intro r i hi
  exact hFinite r ⟨i, hi⟩

private theorem changed_full_join :
    ∀ r : Fin 4, ∀ i, i < controlWidth (r.val+1) →
      nextColumns (changedRow r.val) (controlWidth r.val) i =
        changedRow (r.val+1) i := by
  have hFinite : ∀ r : Fin 4, ∀ i : Fin (controlWidth (r.val+1)),
      nextColumns (changedRow r.val) (controlWidth r.val) i.val =
        changedRow (r.val+1) i.val := by decide
  intro r i hi
  exact hFinite r ⟨i, hi⟩

theorem fixed_four_step_ten_four_eighteen_nine_control :
    controlValue 0 = 1000900995549 ∧
    controlValue 1 = 10456891085550 ∧
    controlValue 2 = 16014910950951 ∧
    controlValue 3 = 31920812892012 ∧
    controlValue 4 = 52950634694925 ∧
    (∀ r : Fin 5, Canonical (controlValue r.val) (controlDigits r.val) (controlWidth r.val)) ∧
    (∀ r : Fin 5, Admissible (controlWidth r.val) (controlRow r.val)) ∧
    (∀ r : Fin 5, DecimalQuantitativeMass.decimalLength (controlValue r.val) = controlWidth r.val) ∧
    (∀ r : Fin 5, orbit 1000900995549 r.val = controlValue r.val) ∧
    (∀ r : Fin 4, step (controlValue r.val) = controlValue (r.val+1)) ∧
    (∀ r : Fin 5, ∀ i : Fin (controlWidth r.val), controlRow r.val i.val = controlCoefficients r.val i.val) ∧
    (∀ r : Fin 4, nextWidth (controlRow r.val) (controlWidth r.val) = controlWidth (r.val+1)) ∧
    (∀ r : Fin 4, ∀ i, i < controlWidth (r.val+1) →
      nextColumns (controlRow r.val) (controlWidth r.val) i = controlRow (r.val+1) i) ∧
    (∀ r : Fin 4, carry (controlRow r.val) (controlWidth r.val) = controlClock r.val) ∧
    controlWidth 0 = 13 ∧
    (∀ r : Fin 4, controlWidth (r.val+1) = 14) ∧
    controlRow 4 0 = 10 ∧
    controlRow 4 1 = 4 ∧
    controlRow 4 2 = 18 ∧
    controlRow 4 3 = 9 ∧
    controlRow 3 4 = 9 ∧
    controlRow 2 4 = 9 ∧
    controlRow 1 4 = 14 ∧
    carry (controlRow 3) 5 = 0 ∧
    carry (controlRow 2) 5 = 0 ∧
    carry (controlRow 1) 5 = 1 ∧
    carry (controlRow 3) (controlWidth 3-5) = 1 ∧
    carry (controlRow 2) (controlWidth 2-5) = 1 ∧
    carry (controlRow 1) (controlWidth 1-5) = 0 ∧
    controlRow 0 4 = 18 ∧
    controlRow 0 5 = 9 ∧
    controlRow 1 5 = 8 ∧
    controlRow 2 5 = 18 ∧
    controlRow 3 5 = 16 ∧
    carry (controlRow 0) 6 = 1 ∧
    carry (controlRow 0) (controlWidth 0-5) = 0 ∧
    carry (controlRow 0) (controlWidth 0-6) = 0 ∧
    carry (controlRow 1) 6 = 0 ∧
    carry (controlRow 2) 6 = 1 ∧
    carry (controlRow 3) 6 = 1 ∧
    carry (controlRow 1) (controlWidth 1-6) = 1 ∧
    carry (controlRow 2) (controlWidth 2-6) = 0 ∧
    carry (controlRow 3) (controlWidth 3-6) = 0 ∧
    1000900995549 % 11 = 4 ∧
    1000900995549 % 3 = 0 := by
  exact ⟨by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by exact control_canonical,
    by
      intro r
      exact NormalizationBridge.canonical_admissible (controlValue r.val)
        (controlDigits r.val) (controlWidth r.val) (control_canonical r),
    by
      intro r
      exact DecimalQuantitativeMass.decimalLength_of_canonical (controlValue r.val)
        (controlDigits r.val) (controlWidth r.val) (control_canonical r),
    by decide,
    by decide,
    by decide,
    by decide,
    by exact control_full_join,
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
    by decide⟩

theorem specified_central_digit_change_misses_ten_four_eighteen_nine :
    changedValue 0 = 1000907995549 ∧
    changedValue 1 = 10456905085550 ∧
    changedValue 2 = 16014956050951 ∧
    changedValue 3 = 31920021992012 ∧
    changedValue 4 = 52949933994925 ∧
    (∀ r : Fin 5, Canonical (changedValue r.val) (changedDigits r.val) (controlWidth r.val)) ∧
    (∀ r : Fin 5, Admissible (controlWidth r.val) (changedRow r.val)) ∧
    (∀ r : Fin 5, DecimalQuantitativeMass.decimalLength (changedValue r.val) = controlWidth r.val) ∧
    (∀ r : Fin 5, orbit 1000907995549 r.val = changedValue r.val) ∧
    (∀ r : Fin 4, step (changedValue r.val) = changedValue (r.val+1)) ∧
    (∀ r : Fin 5, ∀ i : Fin (controlWidth r.val), changedRow r.val i.val = changedCoefficients r.val i.val) ∧
    (∀ r : Fin 4, nextWidth (changedRow r.val) (controlWidth r.val) = controlWidth (r.val+1)) ∧
    (∀ r : Fin 4, ∀ i, i < controlWidth (r.val+1) →
      nextColumns (changedRow r.val) (controlWidth r.val) i = changedRow (r.val+1) i) ∧
    (∀ r : Fin 4, carry (changedRow r.val) (controlWidth r.val) = controlClock r.val) ∧
    controlWidth 0 = 13 ∧
    (∀ r : Fin 4, controlWidth (r.val+1) = 14) ∧
    1000907995549 = 1000900995549 + 7 * 10^6 ∧
    1000907995549 % 11 = 0 ∧
    1000907995549 % 3 = 1 ∧
    changedRow 4 0 = 10 ∧
    changedRow 4 1 = 4 ∧
    changedRow 4 2 = 18 ∧
    changedRow 4 3 = 8 ∧
    changedRow 4 3 ≠ 9 ∧
    carry (changedRow 3) (controlWidth 3-4) = 0 := by
  exact ⟨by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by exact changed_canonical,
    by
      intro r
      exact NormalizationBridge.canonical_admissible (changedValue r.val)
        (changedDigits r.val) (controlWidth r.val) (changed_canonical r),
    by
      intro r
      exact DecimalQuantitativeMass.decimalLength_of_canonical (changedValue r.val)
        (changedDigits r.val) (controlWidth r.val) (changed_canonical r),
    by decide,
    by decide,
    by decide,
    by decide,
    by exact changed_full_join,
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
    by decide⟩

#print axioms fixed_four_step_ten_four_eighteen_nine_control
#print axioms specified_central_digit_change_misses_ten_four_eighteen_nine

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFiniteControls
