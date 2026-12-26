import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

One specified positive numerical four-step control with paired target10/4/18/9.
Every retained row is divisible by11, nonzero modulo3, and congruent modulo99
to orbit196 at the corresponding fixed index4 through8. This disproves only
the proposed exclusion of this return pattern by those residue tests alone.
It does not place the seed on the actual196 orbit or resolve P196.

The seed is constructed by inserting a three-digit central block007 between
the already specified six-digit ends100090 and995549. No candidate census is
performed. Ordinary decide checks the fixed finite arithmetic in the kernel;
canonical admissibility and widths use existing public Foundation theorems.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineResidueControl

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def residueValue : Nat → Nat
  | 0 => 100090007995549
  | 1 => 1045689708085550
  | 2 => 1601497787950951
  | 3 => 3192095665892012
  | 4 => 5295081331794925
  | _ => 0

def residueWidth (r : Nat) : Nat := if r = 0 then 15 else 16

def residueDigits (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 9, 4, 5, 5, 9, 9, 7, 0, 0, 0, 9, 0, 0, 0, 1 ]
    | 1 => [ 0, 5, 5, 5, 8, 0, 8, 0, 7, 9, 8, 6, 5, 4, 0, 1 ]
    | 2 => [ 1, 5, 9, 0, 5, 9, 7, 8, 7, 7, 9, 4, 1, 0, 6, 1 ]
    | 3 => [ 2, 1, 0, 2, 9, 8, 5, 6, 6, 5, 9, 0, 2, 9, 1, 3 ]
    | 4 => [ 5, 2, 9, 4, 9, 7, 1, 3, 3, 1, 8, 0, 5, 9, 2, 5 ]
    | _ => []
  ds.getD i 0

def residueCoefficients (r i : Nat) : Nat :=
  let ds : List Nat :=
    match r with
    | 0 => [ 10, 4, 5, 5, 18, 9, 7, 0, 7, 9, 18, 5, 5, 4, 10 ]
    | 1 => [ 1, 5, 9, 10, 14, 8, 17, 7, 7, 17, 8, 14, 10, 9, 5, 1 ]
    | 2 => [ 2, 11, 9, 1, 9, 18, 14, 15, 15, 14, 18, 9, 1, 9, 11, 2 ]
    | 3 => [ 5, 2, 9, 4, 9, 17, 10, 12, 12, 10, 17, 9, 4, 9, 2, 5 ]
    | 4 => [ 10, 4, 18, 9, 9, 15, 2, 6, 6, 2, 15, 9, 9, 18, 4, 10 ]
    | _ => []
  ds.getD i 0

def residueRow (r : Nat) : Nat → Nat :=
  columnSum (residueDigits r) (residueWidth r)

def residueClock (r : Nat) : Nat := if r = 0 then 1 else 0

private theorem canonical_of_finite
    (n L : Nat) (digits : Nat → Nat)
    (hL : 0 < L) (hDigits : ∀ i : Fin L, digits i.val ≤ 9)
    (hLead : 0 < digits (L-1)) (hValue : value digits L = n) :
    Canonical n digits L := by
  refine ⟨hL, ?_, hLead, hValue⟩
  intro i hi
  exact hDigits ⟨i, hi⟩

private theorem residue_canonical (r : Fin 5) :
    Canonical (residueValue r.val) (residueDigits r.val) (residueWidth r.val) := by
  have hWidth : ∀ t : Fin 5, 0 < residueWidth t.val := by decide
  have hDigits : ∀ t : Fin 5, ∀ i : Fin (residueWidth t.val),
      residueDigits t.val i.val ≤ 9 := by decide
  have hLead : ∀ t : Fin 5,
      0 < residueDigits t.val (residueWidth t.val - 1) := by decide
  have hValue : ∀ t : Fin 5,
      value (residueDigits t.val) (residueWidth t.val) = residueValue t.val := by decide
  exact canonical_of_finite (residueValue r.val) (residueWidth r.val)
    (residueDigits r.val) (hWidth r) (hDigits r) (hLead r) (hValue r)

private theorem residue_full_join :
    ∀ r : Fin 4, ∀ i, i < residueWidth (r.val+1) →
      nextColumns (residueRow r.val) (residueWidth r.val) i =
        residueRow (r.val+1) i := by
  have hFinite : ∀ r : Fin 4, ∀ i : Fin (residueWidth (r.val+1)),
      nextColumns (residueRow r.val) (residueWidth r.val) i.val =
        residueRow (r.val+1) i.val := by decide
  intro r i hi
  exact hFinite r ⟨i, hi⟩

theorem residue_compatible_four_step_ten_four_eighteen_nine_control :
    residueValue 0 = 100090007995549 ∧
    residueValue 1 = 1045689708085550 ∧
    residueValue 2 = 1601497787950951 ∧
    residueValue 3 = 3192095665892012 ∧
    residueValue 4 = 5295081331794925 ∧
    (∀ r : Fin 5, Canonical (residueValue r.val) (residueDigits r.val) (residueWidth r.val)) ∧
    (∀ r : Fin 5, Admissible (residueWidth r.val) (residueRow r.val)) ∧
    (∀ r : Fin 5, DecimalQuantitativeMass.decimalLength (residueValue r.val) = residueWidth r.val) ∧
    (∀ r : Fin 5, orbit 100090007995549 r.val = residueValue r.val) ∧
    (∀ r : Fin 4, step (residueValue r.val) = residueValue (r.val+1)) ∧
    (∀ r : Fin 5, ∀ i : Fin (residueWidth r.val), residueRow r.val i.val = residueCoefficients r.val i.val) ∧
    (∀ r : Fin 4, nextWidth (residueRow r.val) (residueWidth r.val) = residueWidth (r.val+1)) ∧
    (∀ r : Fin 4, ∀ i, i < residueWidth (r.val+1) →
      nextColumns (residueRow r.val) (residueWidth r.val) i = residueRow (r.val+1) i) ∧
    (∀ r : Fin 4, carry (residueRow r.val) (residueWidth r.val) = residueClock r.val) ∧
    residueWidth 0 = 15 ∧
    (∀ r : Fin 4, residueWidth (r.val+1) = 16) ∧
    residueRow 4 0 = 10 ∧
    residueRow 4 1 = 4 ∧
    residueRow 4 2 = 18 ∧
    residueRow 4 3 = 9 ∧
    residueValue 0 % 99 = 22 ∧
    (∀ r : Fin 5, residueValue r.val % 99 = orbit 196 (r.val+4) % 99) ∧
    (∀ r : Fin 5, residueValue r.val % 11 = 0) ∧
    (∀ r : Fin 5, residueValue r.val % 3 ≠ 0) ∧
    residueRow 0 4 = 18 ∧
    residueRow 0 5 = 9 ∧
    residueRow 1 5 = 8 ∧
    residueRow 2 5 = 18 ∧
    residueRow 3 5 = 17 ∧
    carry (residueRow 0) (residueWidth 0-6) = 0 ∧
    carry (residueRow 1) (residueWidth 1-6) = 1 ∧
    carry (residueRow 2) (residueWidth 2-6) = 1 ∧
    carry (residueRow 3) (residueWidth 3-6) = 1 := by
  exact ⟨by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by exact residue_canonical,
    by
      intro r
      exact NormalizationBridge.canonical_admissible (residueValue r.val)
        (residueDigits r.val) (residueWidth r.val) (residue_canonical r),
    by
      intro r
      exact DecimalQuantitativeMass.decimalLength_of_canonical (residueValue r.val)
        (residueDigits r.val) (residueWidth r.val) (residue_canonical r),
    by decide,
    by decide,
    by decide,
    by decide,
    by exact residue_full_join,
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

#print axioms residue_compatible_four_step_ten_four_eighteen_nine_control

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineResidueControl
