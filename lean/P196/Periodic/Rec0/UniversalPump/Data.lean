import P196.Boundaries.Seam76.AssemblyMod11.Data
import P196.Bands.Lattice.Digits

/-! The previously published rec0 phase data and exact finite carry identities.
No returned centre is assumed or supplied by these identities. -/
namespace P8UniversalPump
open Agent120.Neutral LatticeBand

def cap (t : Fin 8) : List Nat := N76AssemblyMod11.rootHeads.getD t.val []
def tile (t : Fin 8) : List Nat := N76AssemblyMod11.outerBands.getD t.val []
def nextPhase (t : Fin 8) : Fin 8 := ⟨(t.val + 1) % 8, Nat.mod_lt _ (by decide)⟩

def lowCarry (t : Fin 8) : Nat := (norm 10 (cap t) 0).2
def highCarry (t : Fin 8) : Nat := (norm 10 (tile t).reverse 0).2
def lowCap (t : Fin 8) : List Nat := (norm 10 (cap t) 0).1
def lowTile (t : Fin 8) : List Nat := (norm 10 (tile t) (lowCarry t)).1
def highTile (t : Fin 8) : List Nat := (norm 10 (tile t).reverse (highCarry t)).1
def highCap (t : Fin 8) : List Nat := (norm 10 (cap t).reverse (highCarry t)).1
def overflow (t : Fin 8) : Nat := (norm 10 (cap t).reverse (highCarry t)).2
def overflowDigits (t : Fin 8) : List Nat := if overflow t = 0 then [] else [1]

-- On overflow the high cap has one extra digit. Move its first digit into
-- the centre and rotate the adjacent repeated high digit block accordingly.
def marker (t : Fin 8) : List Nat :=
  if overflow t = 0 then [] else [(highCap t).headD 0]
def alignedHighCap (t : Fin 8) : List Nat :=
  if overflow t = 0 then highCap t else (highCap t).tail ++ [1]
def alignedHighTile (t : Fin 8) : List Nat :=
  if overflow t = 0 then highTile t else (highTile t).tail ++ [(highCap t).headD 0]

theorem finite_phase_identities (t : Fin 8) :
    lowCarry t ≤ 1 ∧ highCarry t ≤ 1 ∧ overflow t ≤ 1 ∧
    (norm 10 (tile t) (lowCarry t)).2 = lowCarry t ∧
    (norm 10 (tile t).reverse 0).2 = highCarry t ∧
    (norm 10 (tile t).reverse 1).2 = highCarry t ∧
    (norm 10 (tile t).reverse (highCarry t)).2 = highCarry t ∧
    (overflow t = 0 → (highCap t).getLast? ≠ some 0) ∧
    highCap t ++ overflowDigits t = marker t ++ alignedHighCap t ∧
    highTile t ++ marker t = marker t ++ alignedHighTile t ∧
    (lowCap t).length = (alignedHighCap t).length ∧
    (lowTile t).length = (alignedHighTile t).length ∧
    List.zipWith (· + ·) (lowCap t) (alignedHighCap t).reverse = cap (nextPhase t) ∧
    List.zipWith (· + ·) (lowTile t) (alignedHighTile t).reverse = tile (nextPhase t) := by
  have h : ∀ t : Fin 8,
    lowCarry t ≤ 1 ∧ highCarry t ≤ 1 ∧ overflow t ≤ 1 ∧
    (norm 10 (tile t) (lowCarry t)).2 = lowCarry t ∧
    (norm 10 (tile t).reverse 0).2 = highCarry t ∧
    (norm 10 (tile t).reverse 1).2 = highCarry t ∧
    (norm 10 (tile t).reverse (highCarry t)).2 = highCarry t ∧
    (overflow t = 0 → (highCap t).getLast? ≠ some 0) ∧
    highCap t ++ overflowDigits t = marker t ++ alignedHighCap t ∧
    highTile t ++ marker t = marker t ++ alignedHighTile t ∧
    (lowCap t).length = (alignedHighCap t).length ∧
    (lowTile t).length = (alignedHighTile t).length ∧
    List.zipWith (· + ·) (lowCap t) (alignedHighCap t).reverse = cap (nextPhase t) ∧
    List.zipWith (· + ·) (lowTile t) (alignedHighTile t).reverse = tile (nextPhase t) := by
      decide +kernel
  exact h t

theorem phase_bounds (t : Fin 8) :
    (cap t).length = 39 ∧ (tile t).length = 20 ∧
    (cap t).all (fun v => decide (v ≤ 18)) = true ∧
    (tile t).all (fun v => decide (v ≤ 18)) = true ∧
    (cap t).any (fun v => decide (v % 2 = 1)) = true := by
  have h : ∀ t : Fin 8,
    (cap t).length = 39 ∧ (tile t).length = 20 ∧
    (cap t).all (fun v => decide (v ≤ 18)) = true ∧
    (tile t).all (fun v => decide (v ≤ 18)) = true ∧
    (cap t).any (fun v => decide (v % 2 = 1)) = true := by decide +kernel
  exact h t

theorem cap_bounded (t : Fin 8) : ∀ v ∈ cap t, v ≤ 18 := by
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp (phase_bounds t).2.2.1 v hv)

theorem tile_bounded (t : Fin 8) : ∀ v ∈ tile t, v ≤ 18 := by
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp (phase_bounds t).2.2.2.1 v hv)

theorem cap_has_odd (t : Fin 8) : ∃ v ∈ cap t, v % 2 = 1 := by
  obtain ⟨v, hv, hp⟩ := List.any_eq_true.mp (phase_bounds t).2.2.2.2
  exact ⟨v, hv, of_decide_eq_true hp⟩

theorem marker_bounded (t : Fin 8) : ∀ v ∈ marker t, v < 10 := by
  have h : ∀ t : Fin 8, (marker t).all (fun v => decide (v < 10)) = true := by
    decide +kernel
  intro v hv
  exact of_decide_eq_true (List.all_eq_true.mp (h t) v hv)

theorem cap_value_positive (t : Fin 8) : 0 < val 10 (cap t) := by
  have h : ∀ t : Fin 8, 0 < val 10 (cap t) := by decide +kernel
  exact h t

end P8UniversalPump
