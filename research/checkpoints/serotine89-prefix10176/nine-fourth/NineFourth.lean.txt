import P196.Prefix10171.Branch1279.PhysicalTransport

/-!
SOURCE_ONLY_UNCOMPILED. No endpoint in this file is accepted yet.

The same physical nongrowth chain C -> D -> E, with prefixes
C=(3,10,16,...), D=(7,1,14,...), and E(2)=9, forces C(3)>=14.
Every high carry is the actual carry of its displayed row at its physical
width. Only W>=4 is required; reflected ends may overlap.

This is the narrow fourth-column obstruction requested for the 10176
research direction. It does not classify inverse histories or assert a
general exclusion of the 10176 branch.
-/

namespace P196.Prefix10176.NineFourth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The two actual same-width nongrowth edges force C's fourth coefficient
to be at least fourteen. Initial admissibility belongs to C; D inherits it
from the actual C-to-D edge. No independent inverse or carry witness is used. -/
theorem physical_fourth_ge_fourteen
    (C D E : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hE2 : E 2 = 9) : 14 ≤ C 3 := by
  rcases hCp with ⟨hC0, hC1, hC2⟩
  rcases hDp with ⟨hD0, hD1, hD2⟩
  have haD := physical_step_admissible C D W W haC hCD
  have hlC2 : carry C 2 = 1 := by simp [carry, hC0, hC1]
  have hlC3 : carry C 3 = 1 := by simp [carry, hC0, hC1, hC2]
  have hlD2 : carry D 2 = 0 := by simp [carry, hD0, hD1]
  have hi3 : W - 1 - 2 = W - 3 := by omega
  have hi4 : W - 1 - 3 = W - 4 := by omega
  have hCback3 : carry C (W - 3) = 1 := by
    have hb := carry_bounded C W haC.2.2.1 (W - 3) (by omega)
    have he := physical_nongrowth C D W W 2 hCD haC hzC (by omega)
    rw [hi3, hD2, hC2, hlC2] at he
    omega
  have hDback3 : carry D (W - 3) = 1 := by
    have hb := carry_bounded D W haD.2.2.1 (W - 3) (by omega)
    have he := physical_nongrowth D E W W 2 hDE haD hzD (by omega)
    rw [hi3, hE2, hD2, hlD2] at he
    omega
  have hCback4_le := carry_bounded C W haC.2.2.1 (W - 4) (by omega)
  have hDback4_le := carry_bounded D W haD.2.2.1 (W - 4) (by omega)
  have hC3_le : C 3 ≤ 18 := haC.2.2.1 3 (by omega)
  have hCtransition := (local_facts C W 3 haC (by omega)).high_eq
  rw [hi4, hCback3] at hCtransition
  have hDtransition := (local_facts D W 3 haD (by omega)).high_eq
  rw [hi4, hDback3] at hDtransition
  have hem := physical_fourth_nongrowth C D W W hCD haC hzC (by omega)
  rw [hlC3] at hem
  omega

/-- The same obstruction on exactly two updates of one iterPairs input.
The second terminal carry is stated at its original stored physical
width; both same-width identities are derived from the actual zero carries. -/
theorem iterPairs_fourth_ge_fourteen
    (q : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W q)
    (hzC : carry q W = 0)
    (hzD : carry (iterPairs q W 1).2 (iterPairs q W 1).1 = 0)
    (hCp : q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 16)
    (hDp : (iterPairs q W 1).2 0 = 7 ∧ (iterPairs q W 1).2 1 = 1 ∧
      (iterPairs q W 1).2 2 = 14)
    (hE2 : (iterPairs q W 2).2 2 = 9) : 14 ≤ q 3 := by
  have hwidth1 : (iterPairs q W 1).1 = W := by
    change nextWidth q W = W
    simp [nextWidth, hzC]
  have hwidth2 : (iterPairs q W 2).1 = W := by
    change nextWidth (iterPairs q W 1).2 (iterPairs q W 1).1 = W
    have h : nextWidth (iterPairs q W 1).2 (iterPairs q W 1).1 =
        (iterPairs q W 1).1 := by
      simp [nextWidth, hzD]
    exact h.trans hwidth1
  have hCDraw : PhysicalStep q (iterPairs q W 1).2 W
      (iterPairs q W 1).1 := ⟨rfl, fun _ _ => rfl⟩
  have hDEraw : PhysicalStep (iterPairs q W 1).2 (iterPairs q W 2).2
      (iterPairs q W 1).1 (iterPairs q W 2).1 := ⟨rfl, fun _ _ => rfl⟩
  have hCD : PhysicalStep q (iterPairs q W 1).2 W W := by
    simpa only [hwidth1] using hCDraw
  have hDE : PhysicalStep (iterPairs q W 1).2 (iterPairs q W 2).2 W W := by
    simpa only [hwidth1, hwidth2] using hDEraw
  have hzD' : carry (iterPairs q W 1).2 W = 0 := by
    simpa only [hwidth1] using hzD
  exact physical_fourth_ge_fourteen q (iterPairs q W 1).2 (iterPairs q W 2).2 W
    hW haC hCD hDE hzC hzD' hCp hDp hE2

/-- Three full canonical representations on consecutive times of the
original ordinary orbit supply the two physical edges. No alternate
numeric step or independently selected predecessor is introduced. -/
theorem canonical_orbit_fourth_ge_fourteen
    (n t W : Nat) (dC dD dE : Nat → Nat)
    (hW : 4 ≤ W)
    (hC : Canonical (orbit n t) dC W)
    (hD : Canonical (orbit n (t + 1)) dD W)
    (hE : Canonical (orbit n (t + 2)) dE W)
    (hzC : carry (columnSum dC W) W = 0)
    (hzD : carry (columnSum dD W) W = 0)
    (hCp : columnSum dC W 0 = 3 ∧ columnSum dC W 1 = 10 ∧
      columnSum dC W 2 = 16)
    (hDp : columnSum dD W 0 = 7 ∧ columnSum dD W 1 = 1 ∧
      columnSum dD W 2 = 14)
    (hE2 : columnSum dE W 2 = 9) : 14 ≤ columnSum dC W 3 := by
  have haC := NormalizationBridge.canonical_admissible (orbit n t) dC W hC
  have hCD := physical_step_of_orbit n t dC dD W W hC hD
  have hDE := physical_step_of_orbit n (t + 1) dD dE W W hD hE
  exact physical_fourth_ge_fourteen (columnSum dC W) (columnSum dD W)
    (columnSum dE W) W hW haC hCD hDE hzC hzD hCp hDp hE2

#print axioms physical_fourth_ge_fourteen
#print axioms iterPairs_fourth_ge_fourteen
#print axioms canonical_orbit_fourth_ge_fourteen

end P196.Prefix10176.NineFourth
