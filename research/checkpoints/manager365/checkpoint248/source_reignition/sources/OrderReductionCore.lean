import P196.Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

/-!
SAME zero-third ordering reduction.
The existing prefix certificate is reused through its public step theorem.
No certificate table is regenerated. The actual m <= j claim is not asserted.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

set_option autoImplicit false
set_option Elab.async false

/-- Exact carry formulation of the missing order, with the derived minimum
retained. This does not assert that the required carry occurs by j. -/
theorem first_high_order_iff_prefix_overflow
    (P : Nat → Nat) (K a m j : Nat)
    (hFirst : FirstHighCut P K a m) :
    (m ≤ j ↔ ∃ i, i ≤ j ∧ carry P (i + 1) = 1) := by
  constructor
  · intro hmj
    exact ⟨m, hmj, hFirst.next_low⟩
  · rintro ⟨i, hij, hOne⟩
    by_cases hmj : m ≤ j
    · exact hmj
    · have hZero := hFirst.low_carries (i + 1) (by omega)
      omega

/-- The two initial entries of the already supplied public invariant.
Only the public definition is unfolded; no closure proof or table is copied. -/
private theorem retained_initial_invariant
    (P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hInitial : PrefixInitial P Q Z Y K 3) :
    PrefixInvariant (samePrefixCut P Q Z Y K 3) := by
  have hBit := carry_bounded Q K hRows.w_admissible.2.2.1
    (K - 3) (Nat.sub_le K 3)
  have hCut :
      samePrefixCut P Q Z Y K 3 =
        (⟨0, 0, 0, carry Q (K - 3), 1, 0, 0, 1⟩ : PrefixCut) := by
    simp only [samePrefixCut, hInitial.previousQ, hInitial.p_back,
      hInitial.q_low, hInitial.z_low, hInitial.z_back,
      hInitial.y_low, hInitial.y_back]
  have hCases : carry Q (K - 3) = 0 ∨ carry Q (K - 3) = 1 := by omega
  rcases hCases with hZero | hOne
  · refine ⟨⟨0, by decide⟩, ?_⟩
    change samePrefixCut P Q Z Y K 3 =
      (⟨0, 0, 0, 0, 1, 0, 0, 1⟩ : PrefixCut)
    simpa only [hZero] using hCut
  · refine ⟨⟨1, by decide⟩, ?_⟩
    change samePrefixCut P Q Z Y K 3 =
      (⟨0, 0, 0, 1, 1, 0, 0, 1⟩ : PrefixCut)
    simpa only [hOne] using hCut

/-- Propagation stops at the earlier of the derived minimum and the old
A departure. The missing order is never used to extend the A-nine band. -/
private theorem prefix_until_departure
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9) :
    ∀ i, 3 ≤ i → i ≤ m → i ≤ j →
      PrefixInvariant (samePrefixCut P Q Z Y K i) := by
  have hBase := retained_initial_invariant P Q Z Y A K hRows hInitial
  have hWalk : ∀ n, 3 + n ≤ m → 3 + n ≤ j →
      PrefixInvariant (samePrefixCut P Q Z Y K (3 + n)) := by
    intro n
    induction n with
    | zero =>
        intro _hm _hj
        simpa only [Nat.add_zero] using hBase
    | succ n ih =>
        intro hm hj
        have hPrev := ih (by omega) (by omega)
        have hEdge := same_prefix_edge P Q Z Y A K (3 + n) hRows
          (by omega) (by have hK := hFirst.valid; omega)
          (hFirst.low_carries (3 + n) (by omega))
          (hFirst.low_carries (3 + n + 1) (by omega))
          (hFirst.before (3 + n) (by omega))
          (hBand (3 + n) (by omega) (by omega))
        have hNext := prefix_invariant_step
          (samePrefixCut P Q Z Y K (3 + n))
          (samePrefixCut P Q Z Y K (3 + n + 1))
          (P (3 + n)) (Q (3 + n)) (Z (3 + n)) (Y (3 + n))
          hPrev hEdge
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hNext
  intro i hi him hij
  have hIndex : 3 + (i - 3) = i := by omega
  have h := hWalk (i - 3) (by omega) (by omega)
  simpa only [hIndex] using h

/-- Necessary SAME-row state if the old departure precedes the minimum.
The last two pre-departure Q cells are deliberately not declared even. -/
structure BadOrderGenuineCut
    (P Q Z Y : Nat → Nat) (K j : Nat) : Prop where
  source_zero : ∀ r, r ≤ j + 1 → carry P r = 0
  source_small : P j ≤ 9
  prefix_certificate : PrefixInvariant (samePrefixCut P Q Z Y K j)
  reflected_outer : carry P (K - j) = Q (j - 1) % 2
  reflected_inner : carry P (K - 1 - j) = Q j % 2
  source_balance :
    Q j + 10 * (Q (j - 1) % 2) = 2 * P j + Q j % 2
  no_double_before :
    ∀ i, 3 ≤ i → i < j → ¬ (Q (i - 1) = 9 ∧ Q i = 9)
  earlier_even :
    ∀ i, 3 ≤ i → i + 2 < j → Q i % 2 = 0

/-- The entire strict bad-order branch is reduced to true reflected
ports and the accepted prefix invariant at the SAME old departure.
No final-low contradiction or original-orbit counterexample is claimed. -/
theorem bad_order_genuine_cut
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hj : 3 ≤ j) (hBad : j < m) :
    BadOrderGenuineCut P Q Z Y K j := by
  have hjK : j < K := Nat.lt_trans hBad hFirst.valid
  have hZero : ∀ r, r ≤ j + 1 → carry P r = 0 := by
    intro r hr
    exact hFirst.low_carries r (by omega)
  have hI := prefix_until_departure P Q Z Y A K m j
    hRows hFirst hInitial hBand j hj (by omega) (by omega)
  have hNoDouble :
      ∀ i, 3 ≤ i → i < j → ¬ (Q (i - 1) = 9 ∧ Q i = 9) := by
    intro i hi hij
    have hiK : i < K := by omega
    have hAt := prefix_until_departure P Q Z Y A K m j
      hRows hFirst hInitial hBand i hi (by omega) (by omega)
    have hEdge := same_prefix_edge P Q Z Y A K i hRows
      (by omega) hiK
      (hFirst.low_carries i (by omega))
      (hFirst.low_carries (i + 1) (by omega))
      (hFirst.before i (by omega)) (hBand i hi hij)
    have hNo := prefix_invariant_no_double_nine
      (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1))
      (P i) (Q i) (Z i) (Y i) hAt hEdge
    simpa only [samePrefixCut] using hNo
  have hEven : ∀ i, 3 ≤ i → i + 2 < j → Q i % 2 = 0 := by
    intro i hi hij
    by_cases hz : Q i % 2 = 0
    · exact hz
    · have hMod : Q i % 2 < 2 := Nat.mod_lt _ (by decide)
      have hOdd : Q i % 2 = 1 := by omega
      have hNine1 := first_high_odd_locks_suffix P Q Z Y A K 3 m i (i + 1)
        hRows hFirst (by omega) hOdd (by omega) (by omega)
      have hNine2 := first_high_odd_locks_suffix P Q Z Y A K 3 m i (i + 2)
        hRows hFirst (by omega) hOdd (by omega) (by omega)
      have hNo := hNoDouble (i + 2) (by omega) hij
      have hIndex : i + 2 - 1 = i + 1 := by omega
      exact False.elim (hNo ⟨by simpa only [hIndex] using hNine1, hNine2⟩)
  have hPrevK : j - 1 < K := by omega
  have hPrev := next_column_no_overflow P K (j - 1) hPrevK
    hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
  rw [hRows.pw_columns (j - 1) hPrevK,
    hZero (j - 1) (by omega), hZero (j - 1 + 1) (by omega)] at hPrev
  have hPrevInner : K - 1 - (j - 1) = K - j := by omega
  simp only [hPrevInner, Nat.zero_add, Nat.add_zero] at hPrev
  have hOuterBit := carry_bounded P K hRows.p_admissible.2.2.1
    (K - j) (Nat.sub_le K j)
  have hOuter : carry P (K - j) = Q (j - 1) % 2 := by omega
  have hNow := next_column_no_overflow P K j hjK
    hRows.p_admissible.2.2.2.1 hRows.p_nongrowth
  rw [hRows.pw_columns j hjK, hZero j (by omega),
    hZero (j + 1) (by omega)] at hNow
  simp only [Nat.zero_add, Nat.add_zero] at hNow
  have hInnerBit := carry_bounded P K hRows.p_admissible.2.2.1
    (K - 1 - j) (by omega)
  have hInner : carry P (K - 1 - j) = Q j % 2 := by omega
  refine {
    source_zero := hZero
    source_small := hFirst.before j hBad
    prefix_certificate := hI
    reflected_outer := hOuter
    reflected_inner := hInner
    source_balance := ?_
    no_double_before := hNoDouble
    earlier_even := hEven
  }
  rw [← hOuter, ← hInner]
  exact hNow

#print axioms BadOrderGenuineCut
#print axioms first_high_order_iff_prefix_overflow
#print axioms bad_order_genuine_cut

end Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
