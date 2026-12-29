import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore

/-!
Verification extraction of the two new SAME-ancestor contradictions.
Both public theorem types and proof bodies are literal copies from the
additive ZeroThirdFinalLow successor; only visibility and namespace change.
No original29 or original196 existence/closure claim is made here.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFourteenAncestorCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

private theorem entry_backward (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, ix] using h

private theorem entry_ng_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0)
    (hMap : ∀ k, k < L → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi hq.2.2.2.1 hNG
  have ix : L - (i + 1) = L - 1 - i := by omega
  simpa only [hMap i hi, backCarry, ix] using h

private theorem entry_growing_balance (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hG : carry q L = 1)
    (hMap : ∀ k, k < L + 1 → nextColumns q L k = r k) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hG
  have ix : L - (i - 1) = L - i + 1 := by omega
  simpa only [hMap i (by omega), backCarry, ix] using h

private theorem boundary_small_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : q i ≤ 8) :
    carry q (i + 1) = 0 ∧ backCarry q L i = 0 := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

private theorem boundary_large_ports (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hq : 10 ≤ q i) :
    carry q (i + 1) = 1 ∧ backCarry q L i = 1 := by
  have hu := ha.2.2.1 i hi
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hb := backCarry_bounded q L (i + 1) ha.2.2.1
  have hf : carry q (i + 1) = (q i + carry q i) / 10 := by rfl
  have hr := entry_backward q L i ha hi
  exact ⟨by omega, by omega⟩

private theorem retained_q_four_nine_ten_eleven_bound
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 7 < K) (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (hZ6 : Z 6 = 10 ∨ Z 6 = 11) :
    Z 7 ≤ 13 := by
  have hShift4 : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with hOne | hTen
    · have hp := boundary_small_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz5 := entry_growing_balance Q Z K 5 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz5
  have qB5bound := backCarry_bounded Q K 5 hQ.2.2.1
  have qL5bound := carry_bounded Q K hQ.2.2.1 5 (by omega)
  have qL6eq : carry Q 6 = (Q 5 + carry Q 5) / 10 := by rfl
  have hQ5 : Q 5 = 8 ∨ Q 5 = 17 := by
    by_cases hs : Q 5 ≤ 8
    · have hp := boundary_small_ports Q K 5 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      exact Or.inl (by omega)
    · by_cases hn : Q 5 = 9
      · omega
      · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        exact Or.inr (by omega)
  have hShift5 : Q 5 + carry Q 6 = 8 + 10 * backCarry Q K 5 := by
    rcases hQ5 with hEight | hSeventeen
    · have hp := boundary_small_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz6 := entry_growing_balance Q Z K 6 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz6
  have qB6bound := backCarry_bounded Q K 6 hQ.2.2.1
  have qL6bound := carry_bounded Q K hQ.2.2.1 6 (by omega)
  have qL7eq : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have hShift6 : Q 6 + carry Q 7 ≤ 3 + 10 * backCarry Q K 6 := by
    by_cases hs : Q 6 ≤ 8
    · have hp := boundary_small_ports Q K 6 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      omega
    · by_cases hn : Q 6 = 9
      · omega
      · have hp := boundary_large_ports Q K 6 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
  have wz7 := entry_growing_balance Q Z K 7 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz7
  have qB7bound := backCarry_bounded Q K 7 hQ.2.2.1
  have hQ7bound := hQ.2.2.1 7 hRoom
  by_cases hs : Q 7 ≤ 8
  · have hp := boundary_small_ports Q K 7 hQ hRoom hs
    have hl := hp.1
    have hb := hp.2
    omega
  · by_cases hn : Q 7 = 9
    · omega
    · have hp := boundary_large_ports Q K 7 hQ hRoom (by omega)
      have hl := hp.1
      have hb := hp.2
      omega

private theorem retained_q_four_nine_twelve_lower
    (Q Z : Nat → Nat) (K : Nat)
    (hQ : Admissible K Q) (hGrow : carry Q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns Q K i = Z i)
    (hRoom : 7 < K) (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (hZ6 : Z 6 = 12) :
    3 ≤ Z 7 := by
  have hShift4 : Q 4 + carry Q 5 = 1 + 10 * backCarry Q K 4 := by
    rcases hQ4 with hOne | hTen
    · have hp := boundary_small_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 4 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz5 := entry_growing_balance Q Z K 5 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz5
  have qB5bound := backCarry_bounded Q K 5 hQ.2.2.1
  have qL5bound := carry_bounded Q K hQ.2.2.1 5 (by omega)
  have qL6eq : carry Q 6 = (Q 5 + carry Q 5) / 10 := by rfl
  have hQ5 : Q 5 = 8 ∨ Q 5 = 17 := by
    by_cases hs : Q 5 ≤ 8
    · have hp := boundary_small_ports Q K 5 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      exact Or.inl (by omega)
    · by_cases hn : Q 5 = 9
      · omega
      · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        exact Or.inr (by omega)
  have hShift5 : Q 5 + carry Q 6 = 8 + 10 * backCarry Q K 5 := by
    rcases hQ5 with hEight | hSeventeen
    · have hp := boundary_small_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
    · have hp := boundary_large_ports Q K 5 hQ (by omega) (by omega)
      have hl := hp.1
      have hb := hp.2
      omega
  have wz6 := entry_growing_balance Q Z K 6 hQ
    (by decide) (by omega) hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz6
  have qB6bound := backCarry_bounded Q K 6 hQ.2.2.1
  have qL6bound := carry_bounded Q K hQ.2.2.1 6 (by omega)
  have qL7eq : carry Q 7 = (Q 6 + carry Q 6) / 10 := by rfl
  have hShift6 : Q 6 + carry Q 7 = 4 + 10 * backCarry Q K 6 := by
    by_cases hs : Q 6 ≤ 8
    · have hp := boundary_small_ports Q K 6 hQ (by omega) hs
      have hl := hp.1
      have hb := hp.2
      omega
    · by_cases hn : Q 6 = 9
      · omega
      · have hp := boundary_large_ports Q K 6 hQ (by omega) (by omega)
        have hl := hp.1
        have hb := hp.2
        omega
  have wz7 := entry_growing_balance Q Z K 7 hQ
    (by decide) hRoom hGrow hMap
  simp only [Nat.reduceSub, Nat.reduceAdd] at wz7
  have qL8bound := carry_bounded Q K hQ.2.2.1 8 (by omega)
  by_cases hs : Q 7 ≤ 8
  · have hp := boundary_small_ports Q K 7 hQ hRoom hs
    have hl := hp.1
    have hb := hp.2
    omega
  · by_cases hn : Q 7 = 9
    · omega
    · have hp := boundary_large_ports Q K 7 hQ hRoom (by omega)
      have hl := hp.1
      have hb := hp.2
      omega

theorem fourteen_four_eight_ancestor_impossible
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 4 ∨ A 6 = 8) : False := by
  have yback6 := entry_backward Y (K + 1) 6 hRows.y_admissible (by omega)
  simp only [Nat.reduceAdd] at yback6
  have yB7bound := backCarry_bounded Y (K + 1) 7 hRows.y_admissible.2.2.1
  have hY6small : Y 6 ≤ 9 := by omega
  have yL7eq : carry Y 7 = (Y 6 + carry Y 6) / 10 := by rfl
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have hY6eight : Y 6 ≤ 8 := by
    by_cases hn : Y 6 ≤ 8
    · exact hn
    have hnine : Y 6 = 9 := by omega
    have yl : carry Y 7 = 1 := by omega
    have yb : backCarry Y (K + 1) 7 = 0 := by omega
    omega
  have yL7 : carry Y 7 = 0 := by omega
  have yB7 : backCarry Y (K + 1) 7 = 1 := by omega
  have hY6 : Y 6 = 1 ∨ Y 6 = 3 := by omega
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  simp only [Nat.reduceAdd] at zback6
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6large : 10 ≤ Z 6 := by
    by_cases hn : 10 ≤ Z 6
    · exact hn
    have hnine : Z 6 = 9 := by omega
    have zl : carry Z 7 = 0 := by omega
    have zb : backCarry Z (K + 1) 7 = 1 := by omega
    omega
  have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
    (by omega) hZ6large
  have zL7 : carry Z 7 = 1 := zp6.1
  have zB7 : backCarry Z (K + 1) 7 = 1 := by omega
  have hZ6 : Z 6 = 10 ∨ Z 6 = 11 := by omega
  have hZ7upper := retained_q_four_nine_ten_eleven_bound Q Z K
    hRows.w_admissible hRows.w_growth hRows.wz_columns
    (by omega) hQ4 hZ5 hZ6
  have zback7 := entry_backward Z (K + 1) 7 hRows.z_admissible (by omega)
  simp only [Nat.reduceAdd] at zback7
  have zB8bound := backCarry_bounded Z (K + 1) 8 hRows.z_admissible.2.2.1
  have hZ7lower : 9 ≤ Z 7 := by omega
  have zL8 : carry Z 8 = 1 := by
    have he : carry Z 8 = (Z 7 + carry Z 7) / 10 := by rfl
    omega
  have yback7 := entry_backward Y (K + 1) 7 hRows.y_admissible (by omega)
  simp only [Nat.reduceAdd] at yback7
  have yB8bound := backCarry_bounded Y (K + 1) 8 hRows.y_admissible.2.2.1
  have hY7lower : 9 ≤ Y 7 := by omega
  have zy7 := entry_ng_balance Z Y (K + 1) 7 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy7
  omega

theorem fourteen_y_four_ancestor_impossible
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hRoom : 7 < K)
    (hQ4 : Q 4 = 1 ∨ Q 4 = 10)
    (hZ5 : Z 5 = 9) (zL6 : carry Z 6 = 0)
    (zB6 : backCarry Z (K + 1) 6 = 1)
    (yL6 : carry Y 6 = 1) (yB6 : backCarry Y (K + 1) 6 = 0)
    (hA6 : A 6 = 9) (aB6 : backCarry A (K + 1) 6 = 0)
    (hY6 : Y 6 = 4) : False := by
  have zback6 := entry_backward Z (K + 1) 6 hRows.z_admissible (by omega)
  simp only [Nat.reduceAdd] at zback6
  have zB7bound := backCarry_bounded Z (K + 1) 7 hRows.z_admissible.2.2.1
  have hZ6lower : 9 ≤ Z 6 := by omega
  have zL7eq : carry Z 7 = (Z 6 + carry Z 6) / 10 := by rfl
  have zy6 := entry_ng_balance Z Y (K + 1) 6 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy6
  have hZ6large : 10 ≤ Z 6 := by
    by_cases hn : 10 ≤ Z 6
    · exact hn
    have hnine : Z 6 = 9 := by omega
    have zl : carry Z 7 = 0 := by omega
    have zb : backCarry Z (K + 1) 7 = 1 := by omega
    omega
  have zp6 := boundary_large_ports Z (K + 1) 6 hRows.z_admissible
    (by omega) hZ6large
  have zL7 : carry Z 7 = 1 := zp6.1
  have hZ6 : Z 6 = 12 := by omega
  have zB7 : backCarry Z (K + 1) 7 = 0 := by omega
  have hZ7lower := retained_q_four_nine_twelve_lower Q Z K
    hRows.w_admissible hRows.w_growth hRows.wz_columns hRoom hQ4 hZ5 hZ6
  have zback7 := entry_backward Z (K + 1) 7 hRows.z_admissible (by omega)
  simp only [Nat.reduceAdd] at zback7
  have zB8bound := backCarry_bounded Z (K + 1) 8 hRows.z_admissible.2.2.1
  have hZ7upper : Z 7 ≤ 9 := by omega
  have zy7 := entry_ng_balance Z Y (K + 1) 7 hRows.z_admissible
    (by omega) hRows.z_nongrowth hRows.zy_columns
  simp only [Nat.reduceAdd] at zy7
  have hY7lower : 7 ≤ Y 7 := by
    by_cases hs : Z 7 ≤ 8
    · have hp := boundary_small_ports Z (K + 1) 7 hRows.z_admissible
        (by omega) hs
      have hl := hp.1
      omega
    · have hNine : Z 7 = 9 := by omega
      have he : carry Z 8 = (Z 7 + carry Z 7) / 10 := by rfl
      have hl : carry Z 8 = 1 := by omega
      have hb : backCarry Z (K + 1) 8 = 0 := by omega
      omega
  have yp6 := boundary_small_ports Y (K + 1) 6 hRows.y_admissible
    (by omega) (by omega)
  have yL7 : carry Y 7 = 0 := yp6.1
  have ya6 := entry_ng_balance Y A (K + 1) 6 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya6
  have yB7 : backCarry Y (K + 1) 7 = 0 := by omega
  have yback7 := entry_backward Y (K + 1) 7 hRows.y_admissible (by omega)
  simp only [Nat.reduceAdd] at yback7
  have yB8bound := backCarry_bounded Y (K + 1) 8 hRows.y_admissible.2.2.1
  have hY7upper : Y 7 ≤ 9 := by omega
  have yL8 : carry Y 8 = 0 := by
    have he : carry Y 8 = (Y 7 + carry Y 7) / 10 := by rfl
    omega
  have ya7 := entry_ng_balance Y A (K + 1) 7 hRows.y_admissible
    (by omega) hRows.y_nongrowth hRows.ya_columns
  simp only [Nat.reduceAdd] at ya7
  have hA7lower : 14 ≤ A 7 := by omega
  have aback6 := entry_backward A (K + 1) 6 hRows.a_admissible (by omega)
  simp only [Nat.reduceAdd] at aback6
  have aB7bound := backCarry_bounded A (K + 1) 7 hRows.a_admissible.2.2.1
  have aB7 : backCarry A (K + 1) 7 = 0 := by omega
  have aback7 := entry_backward A (K + 1) 7 hRows.a_admissible (by omega)
  simp only [Nat.reduceAdd] at aback7
  have aB8bound := backCarry_bounded A (K + 1) 8 hRows.a_admissible.2.2.1
  omega

#print axioms fourteen_four_eight_ancestor_impossible
#print axioms fourteen_y_four_ancestor_impossible

end Direct196Nongrowth.KFourUnitFourFourteenAncestorCore
