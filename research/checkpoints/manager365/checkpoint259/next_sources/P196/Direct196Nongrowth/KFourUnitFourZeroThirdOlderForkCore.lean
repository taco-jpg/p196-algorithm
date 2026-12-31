import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

/-!
The next genuine predecessor of the outer3, second0-or2 row.
All carries are physical carry/backCarry values. The older image bound
is reused literally to exclude the nongrowing1/11 alternative.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

set_option autoImplicit false
set_option Elab.async false

/-- One genuine predecessor retains three correlated possibilities.
The image1/11 possibility is retained here because no older edge is
assumed by this first theorem. -/
theorem outer_three_zero_two_predecessor_ports
    (R T : Nat → Nat) (D M : Nat)
    (hR : Admissible D R)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hM3 : 3 ≤ M) (h0 : T 0 = 3)
    (h1 : T 1 = 0 ∨ T 1 = 2) :
    (carry R D = 0 ∧ D = M ∧ R 0 = 1 ∧
      carry R 1 = 0 ∧ backCarry R D 1 = 1 ∧
      carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧
      ((T 1 = 0 ∧ R 1 = 10) ∨ (T 1 = 2 ∧ R 1 = 11))) ∨
    (carry R D = 1 ∧ D + 1 = M ∧ R 0 = 12 ∧ R 1 = 9 ∧
      carry R 1 = 1 ∧ carry R 2 = 1 ∧
      backCarry R D 1 = 0 ∧ backCarry R D 2 = 0 ∧ T 1 = 2) := by
  have cb := carry_bounded R D hR.2.2.1
  have modeBound : carry R D ≤ 1 := cb D (by omega)
  have modes : carry R D = 0 ∨ carry R D = 1 := by omega
  have c0 : carry R 0 = 0 := rfl
  have c1eq : carry R 1 = (R 0 + carry R 0) / 10 := rfl
  have b1b : backCarry R D 1 ≤ 1 := cb (D - 1) (by omega)
  have b0eq : backCarry R D 0 =
      (R 0 + backCarry R D 1) / 10 := by
    have h := (folded_carry_transition R D 0 hR.1 hR.2.2.2.1).2
    simpa only [backCarry, Nat.sub_zero] using h
  rcases modes with hNG | hGrow
  · have hMD : M = D := by
      simpa only [nextWidth, hNG, if_true] using hM.symm
    have hD2 : 2 ≤ D := by omega
    have c1b : carry R 1 ≤ 1 := cb 1 (by omega)
    have c2b : carry R 2 ≤ 1 := cb 2 (by omega)
    have b2b : backCarry R D 2 ≤ 1 := cb (D - 2) (by omega)
    have b0 : backCarry R D 0 = 0 := by
      exact hNG
    have e0 := next_column_no_overflow R D 0 hR.1 hR.2.2.2.1 hNG
    rw [hRT 0 (by omega)] at e0
    change T 0 + 10 * (carry R 1 + backCarry R D 0) =
      2 * R 0 + carry R 0 + backCarry R D 1 at e0
    have r0 : R 0 = 1 := by omega
    have c1 : carry R 1 = 0 := by omega
    have b1 : backCarry R D 1 = 1 := by omega
    have c2eq : carry R 2 = (R 1 + carry R 1) / 10 := rfl
    have ix : D - 1 - 1 = D - 2 := by omega
    have b1eq : backCarry R D 1 =
        (R 1 + backCarry R D 2) / 10 := by
      have h := (folded_carry_transition R D 1 (by omega) hR.2.2.2.1).2
      simpa only [backCarry, ix] using h
    have e1 := next_column_no_overflow R D 1 (by omega) hR.2.2.2.1 hNG
    rw [hRT 1 (by omega)] at e1
    have balance : T 1 + 10 * (carry R 2 + backCarry R D 1) =
        2 * R 1 + carry R 1 + backCarry R D 2 := by
      simpa only [backCarry, ix] using e1
    rcases h1 with hZero | hTwo
    · have r1 : R 1 = 10 := by omega
      have c2 : carry R 2 = 1 := by omega
      have b2 : backCarry R D 2 = 0 := by omega
      exact Or.inl ⟨hNG, hMD.symm, r0, c1, b1, c2, b2,
        Or.inl ⟨hZero, r1⟩⟩
    · have r1 : R 1 = 11 := by omega
      have c2 : carry R 2 = 1 := by omega
      have b2 : backCarry R D 2 = 0 := by omega
      exact Or.inl ⟨hNG, hMD.symm, r0, c1, b1, c2, b2,
        Or.inr ⟨hTwo, r1⟩⟩
  · have hMD : M = D + 1 := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hM.symm
    have hD2 : 2 ≤ D := by omega
    have c1b : carry R 1 ≤ 1 := cb 1 (by omega)
    have c2b : carry R 2 ≤ 1 := cb 2 (by omega)
    have b2b : backCarry R D 2 ≤ 1 := cb (D - 2) (by omega)
    have b0 : backCarry R D 0 = 1 := by
      exact hGrow
    have e0 := next_column_overflow_outer R D hR.1 hGrow
    rw [hRT 0 (by omega)] at e0
    have r0 : R 0 = 12 := by omega
    have c1 : carry R 1 = 1 := by omega
    have c2eq : carry R 2 = (R 1 + carry R 1) / 10 := rfl
    have ix2 : D - 1 - 1 = D - 2 := by omega
    have b1eq : backCarry R D 1 =
        (R 1 + backCarry R D 2) / 10 := by
      have h := (folded_carry_transition R D 1 (by omega) hR.2.2.2.1).2
      simpa only [backCarry, ix2] using h
    have e1 := next_column_overflow_interior R D 1 (by decide)
      (by omega) hR.2.2.2.1 hGrow
    rw [hRT 1 (by omega)] at e1
    have ix0 : D - 1 + 1 = D := by omega
    have balance : T 1 + 10 * (carry R 2 + backCarry R D 0) =
        R 1 + R 0 + carry R 1 + backCarry R D 1 := by
      simpa only [backCarry, Nat.reduceSub, Nat.sub_zero, ix0] using e1
    rcases h1 with hZero | hTwo
    · omega
    · have r1 : R 1 = 9 := by omega
      have c2 : carry R 2 = 1 := by omega
      have b1 : backCarry R D 1 = 0 := by omega
      have b2 : backCarry R D 2 = 0 := by omega
      exact Or.inr ⟨hGrow, hMD.symm, r0, r1, c1, c2, b1, b2, hTwo⟩

/-- The preceding genuine image removes exactly the1/11 case by the
existing outer-one image bound. Both remaining modes are retained. -/
theorem two_step_outer_three_zero_two_fork
    (X R T : Nat → Nat) (L D M : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hM3 : 3 ≤ M) (h0 : T 0 = 3)
    (h1 : T 1 = 0 ∨ T 1 = 2) :
    (carry R D = 0 ∧ D = M ∧ R 0 = 1 ∧ R 1 = 10 ∧
      carry R 1 = 0 ∧ backCarry R D 1 = 1 ∧
      carry R 2 = 1 ∧ backCarry R D 2 = 0 ∧ T 1 = 0) ∨
    (carry R D = 1 ∧ D + 1 = M ∧ R 0 = 12 ∧ R 1 = 9 ∧
      carry R 1 = 1 ∧ carry R 2 = 1 ∧
      backCarry R D 1 = 0 ∧ backCarry R D 2 = 0 ∧ T 1 = 2) := by
  have computed := NormalizationBridge.admissible_next X L hX
  rw [hD] at computed
  have hR : Admissible D R :=
    NormalizationBridge.admissible_congr D (nextColumns X L) R computed hXR
  have ports := outer_three_zero_two_predecessor_ports
    R T D M hR hM hRT hM3 h0 h1
  rcases ports with hNG | hGrow
  · rcases hNG with ⟨hng, hDM, r0, c1, b1, c2, b2, second⟩
    have out0 : nextColumns X L 0 = 1 :=
      (hXR 0 (by omega)).trans r0
    have bound := image_outer_one_second_le_ten X L hX out0
    have out1 := hXR 1 (by omega)
    rcases second with hTen | hEleven
    · exact Or.inl ⟨hng, hDM, r0, hTen.2, c1, b1, c2, b2, hTen.1⟩
    · have r1 : R 1 = 11 := hEleven.2
      omega
  · exact Or.inr hGrow

#print axioms outer_three_zero_two_predecessor_ports
#print axioms two_step_outer_three_zero_two_fork

end Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
