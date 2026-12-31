import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore
import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-!
The true Q/Z/Y columns 7–8 reject the retained E18 subcase Z7 = 9.
The complete physical row contracts are retained. The Actual attachment
derives every numerical premise on the supplied witnesses.
SOURCE_ONLY_UNCOMPILED: no native result is claimed.
-/
namespace Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hng : carry q L = 0)
    (hm : ∀ n, n < L → nextColumns q L n = r n) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hng
  rw [hm i hi] at h
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ n, n < L + 1 → nextColumns q L n = r n)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  rw [hm i (by omega)] at h
  have idx : L - (i - 1) = L - i + 1 := by omega
  simpa only [backCarry, idx] using h

private theorem q_nine_forces_next_lower
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hR : FourStepRows P Q Z Y A K) (hK : 28 ≤ K)
    (hModes :
      (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0 ∧
        backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1))
    (hQ6 : Q 6 = 0 ∨ Q 6 = 9) (hZ6 : Z 6 = 9) (hZ7 : Z 7 = 9) :
    8 ≤ Z 8 := by
  have qBack6Bound : backCarry Q K 6 ≤ 1 := by
    exact carry_bounded Q K hR.w_admissible.2.2.1 (K - 6) (by omega)
  have qBack7Bound : backCarry Q K 7 ≤ 1 := by
    exact carry_bounded Q K hR.w_admissible.2.2.1 (K - 7) (by omega)
  have qBack8Bound : backCarry Q K 8 ≤ 1 := by
    exact carry_bounded Q K hR.w_admissible.2.2.1 (K - 8) (by omega)
  have qLow7Bound := carry_bounded Q K hR.w_admissible.2.2.1 7 (by omega)
  have qLow8Bound := carry_bounded Q K hR.w_admissible.2.2.1 8 (by omega)
  have qLow9Bound := carry_bounded Q K hR.w_admissible.2.2.1 9 (by omega)
  have qSevenBound := hR.w_admissible.2.2.1 7 (by omega)
  have qz6 := growing Q Z K 6 hR.w_admissible hR.w_growth
    hR.wz_columns (by omega) (by omega)
  change Z 6 + 10 * (carry Q 7 + backCarry Q K 5) =
    Q 6 + Q 5 + carry Q 6 + backCarry Q K 6 at qz6
  have qSixPorts :
      (Q 6 = 0 ∧ carry Q 7 = 0 ∧ backCarry Q K 6 = 0) ∨
      (Q 6 = 9 ∧ carry Q 7 = 1 ∧ backCarry Q K 6 = 1) := by
    rcases hModes with ⟨qFive, qLow6, qBack5, qBack6⟩ |
      ⟨qFive, qLow6, qBack5⟩
    · have qZero : Q 6 = 0 := by
        rcases hQ6 with hZero | hNine <;> omega
      exact Or.inl ⟨qZero, by omega, qBack6⟩
    · rcases hQ6 with hZero | hNine
      · exact Or.inl ⟨hZero, by omega, by omega⟩
      · exact Or.inr ⟨hNine, by omega, by omega⟩
  have qz7 := growing Q Z K 7 hR.w_admissible hR.w_growth
    hR.wz_columns (by omega) (by omega)
  change Z 7 + 10 * (carry Q 8 + backCarry Q K 6) =
    Q 7 + Q 6 + carry Q 7 + backCarry Q K 7 at qz7
  have qSevenBalance : 9 + 10 * carry Q 8 = Q 7 + backCarry Q K 7 := by
    rcases qSixPorts with ⟨qSix, qLow7, qBack6⟩ |
      ⟨qSix, qLow7, qBack6⟩ <;> omega
  have qBack7 := backward Q K 7 hR.w_admissible (by omega)
  change backCarry Q K 7 = (Q 7 + backCarry Q K 8) / 10 at qBack7
  have qSevenPorts :
      (Q 7 = 9 ∧ carry Q 8 = 0 ∧ backCarry Q K 7 = 0 ∧
        backCarry Q K 8 = 0) ∨
      (Q 7 = 18 ∧ carry Q 8 = 1 ∧ backCarry Q K 7 = 1) := by
    rcases (show carry Q 8 = 0 ∨ carry Q 8 = 1 by omega) with hZero | hOne
    · exact Or.inl ⟨by omega, hZero, by omega, by omega⟩
    · exact Or.inr ⟨by omega, hOne, by omega⟩
  have qBack8 := backward Q K 8 hR.w_admissible (by omega)
  change backCarry Q K 8 = (Q 8 + backCarry Q K 9) / 10 at qBack8
  have qLow9 : carry Q 9 = (Q 8 + carry Q 8) / 10 := rfl
  have qz8 := growing Q Z K 8 hR.w_admissible hR.w_growth
    hR.wz_columns (by omega) (by omega)
  change Z 8 + 10 * (carry Q 9 + backCarry Q K 7) =
    Q 8 + Q 7 + carry Q 8 + backCarry Q K 8 at qz8
  rcases qSevenPorts with ⟨qNine, lowZero, backZero, nextBackZero⟩ |
    ⟨qEighteen, lowOne, backOne⟩
  · have qEightUpper : Q 8 ≤ 9 := by omega
    have lowNineZero : carry Q 9 = 0 := by omega
    omega
  · rcases (show carry Q 9 = 0 ∨ carry Q 9 = 1 by omega) with hZero | hOne
    · omega
    · have qEightLower : 9 ≤ Q 8 := by omega
      omega

private theorem z_nine_forces_two_eighteens
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hR : FourStepRows P Q Z Y A K) (hK : 28 ≤ K)
    (hZ5 : Z 5 = 10) (hZ6 : Z 6 = 9)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 9)
    (hZB7 : backCarry Z (K + 1) 7 = 0)
    (hYB7 : backCarry Y (K + 1) 7 = 0)
    (hZ7 : Z 7 = 9) (hZ8 : 8 ≤ Z 8) :
    A 7 = 18 ∧ A 8 = 18 := by
  have zLow5Bound := carry_bounded Z (K + 1) hR.z_admissible.2.2.1 5 (by omega)
  have zLow6 : carry Z 6 = 1 := by
    change (Z 5 + carry Z 5) / 10 = 1
    rw [hZ5]
    omega
  have zLow7 : carry Z 7 = 1 := by
    change (Z 6 + carry Z 6) / 10 = 1
    rw [hZ6, zLow6]
  have zLow8 : carry Z 8 = 1 := by
    change (Z 7 + carry Z 7) / 10 = 1
    rw [hZ7, zLow7]
  have yLow5Bound := carry_bounded Y (K + 1) hR.y_admissible.2.2.1 5 (by omega)
  have yLow6 : carry Y 6 = 0 := by
    change (Y 5 + carry Y 5) / 10 = 0
    rw [hY5]
    omega
  have yLow7 : carry Y 7 = 0 := by
    change (Y 6 + carry Y 6) / 10 = 0
    rw [hY6, yLow6]
  have zBack8Bound : backCarry Z (K + 1) 8 ≤ 1 := by
    exact carry_bounded Z (K + 1) hR.z_admissible.2.2.1 (K + 1 - 8) (by omega)
  have zBack7Eq := backward Z (K + 1) 7 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 7 =
    (Z 7 + backCarry Z (K + 1) 8) / 10 at zBack7Eq
  have zBack8 : backCarry Z (K + 1) 8 = 0 := by omega
  have zy7 := nongrowing Z Y (K + 1) 7 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 7 + 10 * (carry Z 8 + backCarry Z (K + 1) 7) =
    2 * Z 7 + carry Z 7 + backCarry Z (K + 1) 8 at zy7
  have yNine : Y 7 = 9 := by omega
  have yLow8 : carry Y 8 = 0 := by
    change (Y 7 + carry Y 7) / 10 = 0
    rw [yNine, yLow7]
  have yBack8Bound : backCarry Y (K + 1) 8 ≤ 1 := by
    exact carry_bounded Y (K + 1) hR.y_admissible.2.2.1 (K + 1 - 8) (by omega)
  have yBack7Eq := backward Y (K + 1) 7 hR.y_admissible (by omega)
  change backCarry Y (K + 1) 7 =
    (Y 7 + backCarry Y (K + 1) 8) / 10 at yBack7Eq
  have yBack8 : backCarry Y (K + 1) 8 = 0 := by omega
  have ya7 := nongrowing Y A (K + 1) 7 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 7 + 10 * (carry Y 8 + backCarry Y (K + 1) 7) =
    2 * Y 7 + carry Y 7 + backCarry Y (K + 1) 8 at ya7
  have aSeven : A 7 = 18 := by omega
  have zBack9Bound : backCarry Z (K + 1) 9 ≤ 1 := by
    exact carry_bounded Z (K + 1) hR.z_admissible.2.2.1 (K + 1 - 9) (by omega)
  have zBack8Eq := backward Z (K + 1) 8 hR.z_admissible (by omega)
  change backCarry Z (K + 1) 8 =
    (Z 8 + backCarry Z (K + 1) 9) / 10 at zBack8Eq
  have zEightUpper : Z 8 ≤ 9 := by omega
  have yBack8Eq := backward Y (K + 1) 8 hR.y_admissible (by omega)
  change backCarry Y (K + 1) 8 =
    (Y 8 + backCarry Y (K + 1) 9) / 10 at yBack8Eq
  have yEightUpper : Y 8 ≤ 9 := by omega
  have zLow9Eq : carry Z 9 = (Z 8 + carry Z 8) / 10 := rfl
  have zy8 := nongrowing Z Y (K + 1) 8 hR.z_admissible
    hR.z_nongrowth hR.zy_columns (by omega)
  change Y 8 + 10 * (carry Z 9 + backCarry Z (K + 1) 8) =
    2 * Z 8 + carry Z 8 + backCarry Z (K + 1) 9 at zy8
  have zEightNine : Z 8 = 9 := by
    by_cases hNine : Z 8 = 9
    · exact hNine
    · have zEight : Z 8 = 8 := by omega
      have zLow9Zero : carry Z 9 = 0 := by omega
      omega
  have zLow9 : carry Z 9 = 1 := by omega
  have zBack9 : backCarry Z (K + 1) 9 = 0 := by omega
  have yEightNine : Y 8 = 9 := by omega
  have yBack9Bound : backCarry Y (K + 1) 9 ≤ 1 := by
    exact carry_bounded Y (K + 1) hR.y_admissible.2.2.1 (K + 1 - 9) (by omega)
  have yBack9 : backCarry Y (K + 1) 9 = 0 := by omega
  have yLow9 : carry Y 9 = 0 := by
    change (Y 8 + carry Y 8) / 10 = 0
    rw [yEightNine, yLow8]
  have ya8 := nongrowing Y A (K + 1) 8 hR.y_admissible
    hR.y_nongrowth hR.ya_columns (by omega)
  change A 8 + 10 * (carry Y 9 + backCarry Y (K + 1) 8) =
    2 * Y 8 + carry Y 8 + backCarry Y (K + 1) 9 at ya8
  exact ⟨aSeven, by omega⟩

private theorem eighteen_ports
    (q : Nat → Nat) (L i : Nat) (hQ : Admissible L q)
    (hi : i < L) (hValue : q i = 18) :
    carry q (i + 1) = 1 ∧ backCarry q L i = 1 := by
  have lowBound := carry_bounded q L hQ.2.2.1 i (by omega)
  have backBound : backCarry q L (i + 1) ≤ 1 := by
    exact carry_bounded q L hQ.2.2.1 (L - (i + 1)) (by omega)
  have lowEq : carry q (i + 1) = (q i + carry q i) / 10 := rfl
  have backEq := backward q L i hQ hi
  exact ⟨by omega, by omega⟩

private theorem three_eighteens_force_g_eighteen
    (A B G E : Nat → Nat) (K U : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 28 ≤ K)
    (hA6 : A 6 = 18) (hA7 : A 7 = 18) (hA8 : A 8 = 18)
    (hB6 : B 6 = 10) :
    G 7 = 18 := by
  have width := hC.width
  have hA := hC.incoming_admissible
  have hB := hC.outgoing.source_admissible
  have hAB : ∀ n, n < (K + 1) + 1 → nextColumns A (K + 1) n = B n := by
    intro n hn
    exact hC.incoming_columns n (by omega)
  have a6 := eighteen_ports A (K + 1) 6 hA (by omega) hA6
  have a7 := eighteen_ports A (K + 1) 7 hA (by omega) hA7
  have a8 := eighteen_ports A (K + 1) 8 hA (by omega) hA8
  change carry A 7 = 1 ∧ backCarry A (K + 1) 6 = 1 at a6
  change carry A 8 = 1 ∧ backCarry A (K + 1) 7 = 1 at a7
  change carry A 9 = 1 ∧ backCarry A (K + 1) 8 = 1 at a8
  have ab7 := growing A B (K + 1) 7 hA hC.incoming_growing
    hAB (by omega) (by omega)
  change B 7 + 10 * (carry A 8 + backCarry A (K + 1) 6) =
    A 7 + A 6 + carry A 7 + backCarry A (K + 1) 7 at ab7
  have ab8 := growing A B (K + 1) 8 hA hC.incoming_growing
    hAB (by omega) (by omega)
  change B 8 + 10 * (carry A 9 + backCarry A (K + 1) 7) =
    A 8 + A 7 + carry A 8 + backCarry A (K + 1) 8 at ab8
  have bSeven : B 7 = 18 := by omega
  have bEight : B 8 = 18 := by omega
  have bLow6Bound := carry_bounded B U hB.2.2.1 6 (by omega)
  have bLow7 : carry B 7 = 1 := by
    change (B 6 + carry B 6) / 10 = 1
    rw [hB6]
    omega
  have b7 := eighteen_ports B U 7 hB (by omega) bSeven
  have b8 := eighteen_ports B U 8 hB (by omega) bEight
  change carry B 8 = 1 ∧ backCarry B U 7 = 1 at b7
  change carry B 9 = 1 ∧ backCarry B U 8 = 1 at b8
  have bg7 := nongrowing B G U 7 hB hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  change G 7 + 10 * (carry B 8 + backCarry B U 7) =
    2 * B 7 + carry B 7 + backCarry B U 8 at bg7
  omega

theorem lower_eighteen_z_seven_nine_impossible
    (P Q Z Y A B G E : Nat → Nat) (K U : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E (K + 1) U) (hK : 28 ≤ K)
    (hModes :
      (Q 5 = 9 ∧ carry Q 6 = 0 ∧ backCarry Q K 5 = 0 ∧
        backCarry Q K 6 = 0) ∨
      (Q 5 = 18 ∧ carry Q 6 = 1 ∧ backCarry Q K 5 = 1))
    (hQ6 : Q 6 = 0 ∨ Q 6 = 9)
    (hZ5 : Z 5 = 10) (hZ6 : Z 6 = 9)
    (hY5 : Y 5 = 0) (hY6 : Y 6 = 9)
    (hZB7 : backCarry Z (K + 1) 7 = 0)
    (hYB7 : backCarry Y (K + 1) 7 = 0)
    (hA6 : A 6 = 18) (hB6 : B 6 = 10)
    (hG7 : G 7 ≤ 17) (hZ7 : Z 7 = 9) :
    False := by
  have zNext := q_nine_forces_next_lower P Q Z Y A K hR hK
    hModes hQ6 hZ6 hZ7
  obtain ⟨aSeven, aEight⟩ := z_nine_forces_two_eighteens
    P Q Z Y A K hR hK hZ5 hZ6 hY5 hY6 hZB7 hYB7 hZ7 zNext
  have gSeven := three_eighteens_force_g_eighteen
    A B G E K U hC hK hA6 aSeven aEight hB6
  omega

#print axioms lower_eighteen_z_seven_nine_impossible

end Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore
