import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore

/-!
Uniform nongrowing-source restrictions below the SAME first high of P.
Every carry belongs to the actual source row. The exceptional mixed
cross-port cells are exactly S=P=9; both orientations remain.
SOURCE_ONLY_UNCOMPILED. No order or global realizability claim.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

def LowImagePorts (S P : Nat → Nat) (K i : Nat) : Prop :=
  carry S i ≤ 1 ∧ carry S (i + 1) ≤ 1 ∧
    backCarry S K i ≤ 1 ∧ backCarry S K (i + 1) ≤ 1 ∧
    ((S i ≤ 4 ∧ carry S (i + 1) = 0 ∧ backCarry S K i = 0 ∧
        P i = 2 * S i + carry S i + backCarry S K (i + 1)) ∨
      (S i = 9 ∧
        ((carry S i = 0 ∧ backCarry S K (i + 1) = 1 ∧
            carry S (i + 1) = 0 ∧ backCarry S K i = 1 ∧ P i = 9) ∨
          (carry S i = 1 ∧ backCarry S K (i + 1) = 0 ∧
            carry S (i + 1) = 1 ∧ backCarry S K i = 0 ∧ P i = 9) ∨
          (carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
            carry S (i + 1) = 1 ∧ backCarry S K i = 1 ∧ P i = 0))) ∨
      (10 ≤ S i ∧ S i ≤ 14 ∧ carry S (i + 1) = 1 ∧
        backCarry S K i = 1 ∧
        P i + 20 = 2 * S i + carry S i + backCarry S K (i + 1)))

/-- Exact alternatives for one actual nongrowing source column whose
paired output is at most nine. No independent carry bits are supplied. -/
theorem nongrowing_low_image_ports
    (S P : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hng : carry S K = 0)
    (hi : i < K) (hmap : nextColumns S K i = P i) (hSmall : P i ≤ 9) :
    LowImagePorts S P K i := by
  have cb := carry_bounded S K hS.2.2.1
  have hL := cb i (by omega)
  have hN := cb (i + 1) (by omega)
  have hB : backCarry S K i ≤ 1 := cb (K - i) (by omega)
  have hI : backCarry S K (i + 1) ≤ 1 := cb (K - (i + 1)) (by omega)
  have el := column_equation S i
  have ol := output_bounded S i
  have eh := column_equation S (K - 1 - i)
  have oh := output_bounded S (K - 1 - i)
  have hs := hS.2.2.2.1 i hi
  have outer : K - 1 - i + 1 = K - i := by omega
  have inner : K - 1 - i = K - (i + 1) := by omega
  rw [outer, ← hs] at eh
  rw [inner] at eh oh
  have hLo : 10 * carry S (i + 1) ≤ S i + carry S i ∧
      S i + carry S i ≤ 9 + 10 * carry S (i + 1) := by
    constructor <;> omega
  have hBack : 10 * backCarry S K i ≤ S i + backCarry S K (i + 1) ∧
      S i + backCarry S K (i + 1) ≤ 9 + 10 * backCarry S K i := by
    change (10 * carry S (K - i) ≤ S i + carry S (K - (i + 1))) ∧
      (S i + carry S (K - (i + 1)) ≤ 9 + 10 * carry S (K - i))
    constructor <;> omega
  have eq0 := next_column_no_overflow S K i hi hS.2.2.2.1 hng
  rw [hmap] at eq0
  have eq :
      P i + 10 * (carry S (i + 1) + backCarry S K i) =
        2 * S i + carry S i + backCarry S K (i + 1) := by
    simpa only [backCarry, inner] using eq0
  have h14 : S i ≤ 14 := by omega
  refine ⟨hL, hN, hB, hI, ?_⟩
  by_cases hLow : S i ≤ 4
  · have hn0 : carry S (i + 1) = 0 := by omega
    have hb0 : backCarry S K i = 0 := by omega
    exact Or.inl ⟨hLow, hn0, hb0, by omega⟩
  · apply Or.inr
    by_cases hNine : S i = 9
    · apply Or.inl
      refine ⟨hNine, ?_⟩
      have hLCases : carry S i = 0 ∨ carry S i = 1 := by omega
      rcases hLCases with hl0 | hl1
      · exact Or.inl ⟨hl0, by omega, by omega, by omega, by omega⟩
      · apply Or.inr
        have hICases : backCarry S K (i + 1) = 0 ∨
            backCarry S K (i + 1) = 1 := by omega
        rcases hICases with hi0 | hi1
        · exact Or.inl ⟨hl1, hi0, by omega, by omega, by omega⟩
        · exact Or.inr ⟨hl1, hi1, by omega, by omega, by omega⟩
    · apply Or.inr
      have h10 : 10 ≤ S i := by
        by_cases h8 : S i ≤ 8
        · have hn0 : carry S (i + 1) = 0 := by omega
          have hb0 : backCarry S K i = 0 := by omega
          omega
        · omega
      exact ⟨h10, h14, by omega, by omega, by omega⟩

/-- A mixed cross-port is possible exactly in the two nine-pause
orientations. The zero-emitting source-nine cell has matched ports. -/
theorem low_image_mixed_iff
    (S P : Nat → Nat) (K i : Nat) (h : LowImagePorts S P K i) :
    (carry S (i + 1) ≠ backCarry S K i ↔ S i = 9 ∧ P i = 9) := by
  rcases h with ⟨_hL, _hN, _hB, _hI, hCases⟩
  constructor
  · intro hNe
    rcases hCases with hLow | hNine | hHigh
    · rcases hLow with ⟨_hs, hn, hb, _he⟩
      exact False.elim (hNe (by omega))
    · rcases hNine with ⟨hs, h01 | h10 | h11⟩
      · exact ⟨hs, h01.2.2.2.2⟩
      · exact ⟨hs, h10.2.2.2.2⟩
      · rcases h11 with ⟨_hl, _hi, hn, hb, _hp⟩
        exact False.elim (hNe (by omega))
    · rcases hHigh with ⟨_h10, _h14, hn, hb, _he⟩
      exact False.elim (hNe (by omega))
  · rintro ⟨hs, hp⟩
    rcases hCases with hLow | hNine | hHigh
    · have h4 := hLow.1
      omega
    · rcases hNine with ⟨_hs, h01 | h10 | h11⟩
      · rcases h01 with ⟨_hl, _hi, hn, hb, _hp⟩
        intro hEq
        omega
      · rcases h10 with ⟨_hl, _hi, hn, hb, _hp⟩
        intro hEq
        omega
      · have h0 := h11.2.2.2.2
        omega
    · have h10 := hHigh.1
      omega

/-- Uniform pre-minimum restriction on the SAME S/P/Q chain. The
exceptional source-nine image has exactly the correlated Q18/Q9 ports. -/
theorem pre_minimum_source_image
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hi : i < m) :
    LowImagePorts S P K i ∧
      (carry S (i + 1) ≠ backCarry S K i →
        S i = 9 ∧ P i = 9 ∧
          ((backCarry P K i = 0 ∧ backCarry P K (i + 1) = 0 ∧ Q i = 18) ∨
            (backCarry P K i = 1 ∧ backCarry P K (i + 1) = 1 ∧ Q i = 9))) := by
  have hiK : i < K := Nat.lt_trans hi hFirst.valid
  have hPorts := nongrowing_low_image_ports S P K i hS hSng hiK
    (hSP i hiK) (hFirst.before i hi)
  refine ⟨hPorts, ?_⟩
  intro hMixed
  obtain ⟨hSi, hPi⟩ := (low_image_mixed_iff S P K i hPorts).1 hMixed
  have cb := carry_bounded P K hRows.p_admissible.2.2.1
  have hB : backCarry P K i ≤ 1 := cb (K - i) (by omega)
  have hI : backCarry P K (i + 1) ≤ 1 := cb (K - (i + 1)) (by omega)
  have eh := column_equation P (K - 1 - i)
  have oh := output_bounded P (K - 1 - i)
  have hs := hRows.p_admissible.2.2.2.1 i hiK
  have outer : K - 1 - i + 1 = K - i := by omega
  have inner : K - 1 - i = K - (i + 1) := by omega
  rw [outer, ← hs] at eh
  rw [inner] at eh oh
  have hBack : 10 * backCarry P K i ≤ P i + backCarry P K (i + 1) ∧
      P i + backCarry P K (i + 1) ≤ 9 + 10 * backCarry P K i := by
    change (10 * carry P (K - i) ≤ P i + carry P (K - (i + 1))) ∧
      (P i + carry P (K - (i + 1)) ≤ 9 + 10 * carry P (K - i))
    constructor <;> omega
  have ep := next_column_no_overflow P K i hiK
    hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
  rw [hRows.pw_columns i hiK,
    hFirst.low_carries i (by omega),
    hFirst.low_carries (i + 1) (by omega)] at ep
  have eq : Q i + 10 * backCarry P K i =
      2 * P i + backCarry P K (i + 1) := by
    simpa only [backCarry, inner, Nat.zero_add, Nat.add_zero] using ep
  refine ⟨hSi, hPi, ?_⟩
  have hCases : backCarry P K i = 0 ∨ backCarry P K i = 1 := by omega
  rcases hCases with hb0 | hb1
  · exact Or.inl ⟨hb0, by omega, by omega⟩
  · exact Or.inr ⟨hb1, by omega, by omega⟩

#print axioms LowImagePorts
#print axioms nongrowing_low_image_ports
#print axioms low_image_mixed_iff
#print axioms pre_minimum_source_image

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
