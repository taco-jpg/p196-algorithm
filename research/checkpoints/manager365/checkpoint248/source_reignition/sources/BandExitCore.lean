import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore

/-!
The first Y-high forced by true reflection occurs no later than the SAME
A departure. This locates the exit before the P-first-high when j<m.
The pre-departure Y=14 alternative remains explicit. The fixed local exit
below is not a symmetric word or an actual196 counterexample.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandCentreCore

set_option autoImplicit false
set_option Elab.async false

structure FirstYHighAfter (Y : Nat → Nat) (L a r : Nat) : Prop where
  start : a ≤ r
  valid : r < L
  half : 2 * r < L
  large : 10 ≤ Y r
  before : ∀ i, a ≤ i → i < r → Y i = 9
  cuts : ∀ i, a ≤ i → i ≤ r →
    carry Y i = 0 ∧ backCarry Y L i = 1
  next_low : carry Y (r + 1) = 1
  inner_back : backCarry Y L (r + 1) ≤ 1

/-- Every balance keeps its actual width and physical carry indices. -/
def PreHighColumn (P Q Z Y A : Nat → Nat) (K r : Nat) : Prop :=
  P r ≤ 9 ∧ carry P r = 0 ∧ carry P (r + 1) = 0 ∧
  Q r + 10 * backCarry P K r =
    2 * P r + backCarry P K (r + 1) ∧
  Z r + 10 * (carry Q (r + 1) + backCarry Q K (r - 1)) =
    Q r + Q (r - 1) + carry Q r + backCarry Q K r ∧
  Y r + 10 * (carry Z (r + 1) + backCarry Z (K + 1) r) =
    2 * Z r + carry Z r + backCarry Z (K + 1) (r + 1) ∧
  A r + 10 * (carry Y (r + 1) + backCarry Y (K + 1) r) =
    2 * Y r + carry Y r + backCarry Y (K + 1) (r + 1)

private theorem bounded_first_high_from (Y : Nat → Nat) (a : Nat) :
    ∀ n : Nat,
      (∀ i, a ≤ i → i ≤ a + n → Y i ≤ 9) ∨
      (∃ r, a ≤ r ∧ r ≤ a + n ∧ 10 ≤ Y r ∧
        ∀ i, a ≤ i → i < r → Y i ≤ 9) := by
  intro n
  induction n with
  | zero =>
      by_cases h : Y a ≤ 9
      · apply Or.inl
        intro i hai hia
        have hi : i = a := by omega
        rw [hi]
        exact h
      · apply Or.inr
        refine ⟨a, by omega, by omega, by omega, ?_⟩
        intro i hai hia
        omega
  | succ n ih =>
      rcases ih with hAll | hFirst
      · by_cases h : Y (a + n + 1) ≤ 9
        · apply Or.inl
          intro i hai hi
          by_cases hin : i ≤ a + n
          · exact hAll i hai hin
          · have heq : i = a + n + 1 := by omega
            rw [heq]
            exact h
        · apply Or.inr
          refine ⟨a + n + 1, by omega, by omega, by omega, ?_⟩
          intro i hai hi
          exact hAll i hai (by omega)
      · rcases hFirst with ⟨r, har, hrn, hLarge, hBefore⟩
        exact Or.inr ⟨r, har, by omega, hLarge, hBefore⟩

private theorem ng_balance (Y A : Nat → Nat) (L i : Nat)
    (hY : Admissible L Y) (hNG : carry Y L = 0)
    (hMap : ∀ s, s < L → nextColumns Y L s = A s) (hi : i < L) :
    A i + 10 * (carry Y (i + 1) + backCarry Y L i) =
      2 * Y i + carry Y i + backCarry Y L (i + 1) := by
  have h := next_column_no_overflow Y L i hi hY.2.2.2.1 hNG
  rw [hMap i hi] at h
  have ix : L - 1 - i = L - (i + 1) := by omega
  simpa only [backCarry, ix] using h

theorem first_y_high_exists (Y : Nat → Nat) (L a : Nat)
    (hY : Admissible L Y) (hRoom : 2 * a ≤ L)
    (hLow : carry Y a = 0) (hBack : backCarry Y L a = 1) :
    ∃ r, FirstYHighAfter Y L a r := by
  obtain ⟨s, has, hshalf, hsLarge⟩ :=
    reverse_zero_one_forces_high Y L a hY hRoom hLow hBack
  have ix : a + (s - a) = s := by omega
  have hSearch := bounded_first_high_from Y a (s - a)
  rw [ix] at hSearch
  rcases hSearch with hAll | hFound
  · have hs := hAll s has (by omega)
    omega
  · obtain ⟨r, har, hrs, hrLarge, hBefore⟩ := hFound
    have hrL : r < L := by omega
    have hCuts : ∀ i, a ≤ i → i ≤ r →
        carry Y i = 0 ∧ backCarry Y L i = 1 := by
      intro i hai hir
      have ii : a + (i - a) = i := by omega
      have h := reverse_low_strip Y L a (i - a) hY ⟨hLow, hBack⟩
        (by omega) (by
          intro u hau hui
          apply hBefore u hau
          omega)
      rw [ii] at h
      exact h
    have hNine : ∀ i, a ≤ i → i < r → Y i = 9 := by
      intro i hai hir
      have hc := hCuts i hai (by omega)
      exact (reverse_low_step Y L i hY (by omega) hc.1 hc.2
        (hBefore i hai hir)).1
    have hAt := hCuts r har (by omega)
    have hBound := hY.2.2.1 r hrL
    have ht := (folded_carry_transition Y L r hrL hY.2.2.2.1).1
    have hNext : carry Y (r + 1) = 1 := by omega
    have hInner : backCarry Y L (r + 1) ≤ 1 :=
      carry_bounded Y L hY.2.2.1 (L - (r + 1)) (by omega)
    exact ⟨r, ⟨har, hrL, by omega, hrLarge, hNine, hCuts, hNext, hInner⟩⟩

/-- A later first Y-high would force the actual departure coefficient to9. -/
theorem first_y_exit_le_departure
    (P Q Z Y A : Nat → Nat) (K j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hj : 3 ≤ j) (hjK : j < K + 1)
    (hExit : FirstYHighAfter Y (K + 1) 3 r) (hAj : A j ≤ 8) :
    r ≤ j := by
  by_cases hle : r ≤ j
  · exact hle
  · have hjr : j < r := by omega
    have hn := hExit.before j hj hjr
    have hc := hExit.cuts j hj (by omega)
    have hs := reverse_low_step Y (K + 1) j hRows.y_admissible hjK
      hc.1 hc.2 (by omega)
    have hEq := ng_balance Y A (K + 1) j hRows.y_admissible
      hRows.y_nongrowth hRows.ya_columns hjK
    rw [hn, hc.1, hc.2, hs.2.1, hs.2.2] at hEq
    omega

theorem pre_high_column
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m) :
    PreHighColumn P Q Z Y A K r := by
  have hrK : r < K := Nat.lt_trans hrm hFirst.valid
  have hp0 := hFirst.low_carries r (by omega)
  have hp1 := hFirst.low_carries (r + 1) (by omega)
  have hp := ng_balance P Q K r hRows.p_admissible
    hRows.p_nongrowth hRows.pw_columns hrK
  rw [hp0, hp1] at hp
  have hPQ : Q r + 10 * backCarry P K r =
      2 * P r + backCarry P K (r + 1) := by omega
  have hQZ := next_column_overflow_interior Q K r (by omega) hrK
    hRows.w_admissible.2.2.2.1 hRows.w_growth
  rw [hRows.wz_columns r (by omega)] at hQZ
  have ix : K - (r - 1) = K - r + 1 := by omega
  have hQZ' : Z r + 10 * (carry Q (r + 1) + backCarry Q K (r - 1)) =
      Q r + Q (r - 1) + carry Q r + backCarry Q K r := by
    simpa only [backCarry, ix] using hQZ
  exact ⟨hFirst.before r hrm, hp0, hp1, hPQ, hQZ',
    ng_balance Z Y (K + 1) r hRows.z_admissible hRows.z_nongrowth
      hRows.zy_columns (by omega),
    ng_balance Y A (K + 1) r hRows.y_admissible hRows.y_nongrowth
      hRows.ya_columns (by omega)⟩

theorem first_exit_YA_balance
    (P Q Z Y A : Nat → Nat) (K a r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hExit : FirstYHighAfter Y (K + 1) a r) :
    A r + 20 = 2 * Y r + backCarry Y (K + 1) (r + 1) := by
  have hc := hExit.cuts r hExit.start (by omega)
  have he := ng_balance Y A (K + 1) r hRows.y_admissible
    hRows.y_nongrowth hRows.ya_columns hExit.valid
  rw [hc.1, hc.2, hExit.next_low] at he
  omega

/-- The actual A departure forces the earliest Y-high before m.
The two exact r<j and r=j alternatives are retained without an order claim. -/
theorem earliest_y_exit_before_departure
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAj : A j ≤ 8) (hjm : j < m) :
    ∃ r, r ≤ j ∧ r < m ∧ FirstYHighAfter Y (K + 1) 3 r ∧
      PreHighColumn P Q Z Y A K r ∧
      (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
      (r = j → Y j ≤ 14 ∧
        A j + 20 = 2 * Y j + backCarry Y (K + 1) (j + 1) ∧
        (Y j = 14 → A j = 8 ∧ backCarry Y (K + 1) (j + 1) = 0)) := by
  have hm3 := hFirst.start
  have hmhalf := hFirst.half
  obtain ⟨r, hExit⟩ := first_y_high_exists Y (K + 1) 3 hRows.y_admissible
    (by omega) hInitial.y_low hInitial.y_back
  have hrj := first_y_exit_le_departure P Q Z Y A K j r hRows
    hj (by have hmK := hFirst.valid; omega) hExit hAj
  have hrm : r < m := by omega
  have hCol := pre_high_column P Q Z Y A K m r hRows hFirst hExit.start hrm
  have hEq := first_exit_YA_balance P Q Z Y A K 3 r hRows hExit
  have hInner := hExit.inner_back
  refine ⟨r, hrj, hrm, hExit, hCol, ?_, ?_⟩
  · intro hr
    have hNine := hBand r hExit.start hr
    omega
  · intro heq
    rw [heq] at hEq hInner
    refine ⟨by omega, hEq, ?_⟩
    intro hY14
    omega

def localExitCut : EarlierCut :=
  ⟨1, 0, ⟨8, 0, 0, 0, 1, 0, 1, 1⟩⟩

/-- One exact local exit from the frozen cycle respects the pre-j A=9
equation with P4,Q8,Z17,Y14,S12. It supplies no global reflected word. -/
theorem local_predeparture_exit :
    EarlierEdge (witnessCut 1) localExitCut 12 4 8 17 14 ∧
    PrefixInvariant localExitCut.prefix ∧
    localExitCut.prefix.yLow = 1 ∧ localExitCut.prefix.yBack = 1 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold EarlierEdge PrefixEdge PrefixBounded PrefixSafe witnessCut localExitCut
    decide +kernel
  · exact ⟨⟨30, by decide⟩, rfl⟩

#print axioms FirstYHighAfter
#print axioms FirstYHighAfter.mk
#print axioms PreHighColumn
#print axioms first_y_high_exists
#print axioms first_y_exit_le_departure
#print axioms pre_high_column
#print axioms first_exit_YA_balance
#print axioms earliest_y_exit_before_departure
#print axioms localExitCut
#print axioms local_predeparture_exit

end Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
