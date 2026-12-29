import P196.Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore
import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
import P196.Direct196Nongrowth.KFourGrowingNineHighObstruction

/-!
Q01 transport from the SAME last pre-departure cell. The public mixed
nine step and the retained terminal result are reused. The conclusion
is m<=j+2, not the unresolved m<=j claim. Adjacent minima remain explicit.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourGrowingNineHighObstruction
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore

set_option autoImplicit false
set_option Elab.async false

/-- All ports are the actual carries of the SAME rows. -/
structure Q01DepartureCut (Q Z Y : Nat → Nat) (K i : Nat) : Prop where
  previous : Q (i - 1) = 1
  q_low : carry Q i = 0
  q_back : backCarry Q K i = 1
  z_low : carry Z i = 0
  z_back : backCarry Z (K + 1) i = 1
  y_low : carry Y i = 0
  y_back : backCarry Y (K + 1) i = 0

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hIndex : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hIndex] using h

private theorem nongrowing (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hng
  have hIndex : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hIndex] using h

private theorem growing (q z : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ r, r < L + 1 → nextColumns q L r = z r)
    (hi0 : 0 < i) (hi : i < L) :
    z i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  rw [hm i (by omega)] at h
  have hIndex : L - (i - 1) = L - i + 1 := by omega
  simpa only [backCarry, hIndex] using h

private structure EntryData
    (Q Z Y A : Nat → Nat) (K i : Nat) : Prop where
  q_next_low : carry Q (i + 1) = 0
  q_next_back : backCarry Q K (i + 1) = 1
  z_current : Z i = 11
  z_next_low : carry Z (i + 1) = 1
  z_next_back : backCarry Z (K + 1) (i + 1) = 0
  y_current : Y i = 2
  y_next_low : carry Y (i + 1) = 0
  incoming : A i = 4 + backCarry Y (K + 1) (i + 1)

private theorem q01_entry
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hCut : Q01DepartureCut Q Z Y K i) (hNine : Q i = 9) :
    EntryData Q Z Y A K i := by
  have hQLow : carry Q (i + 1) = 0 := by
    change (Q i + carry Q i) / 10 = 0
    simp only [hNine, hCut.q_low, Nat.reduceAdd, Nat.reduceDiv]
  have hQBack := backward Q K i hRows.w_admissible hi
  rw [hNine, hCut.q_back] at hQBack
  have hQBit := backCarry_bounded Q K (i + 1) hRows.w_admissible.2.2.1
  have hQNextBack : backCarry Q K (i + 1) = 1 := by omega
  have hPrevious := backward Q K (i - 1) hRows.w_admissible (by omega)
  have hPreviousIndex : i - 1 + 1 = i := by omega
  rw [hPreviousIndex, hCut.previous, hCut.q_back] at hPrevious
  have hPreviousBack : backCarry Q K (i - 1) = 0 := by
    simpa only [Nat.reduceAdd, Nat.reduceDiv] using hPrevious
  have hQZ := growing Q Z K i hRows.w_admissible hRows.w_growth
    hRows.wz_columns hi0 hi
  rw [hQLow, hPreviousBack, hNine, hCut.previous, hCut.q_low, hCut.q_back] at hQZ
  have hZEleven : Z i = 11 := by omega
  have hZLow : carry Z (i + 1) = 1 := by
    change (Z i + carry Z i) / 10 = 1
    simp only [hZEleven, hCut.z_low, Nat.reduceAdd, Nat.reduceDiv]
  have hZBit := backCarry_bounded Z (K + 1) (i + 1) hRows.z_admissible.2.2.1
  have hZBack : backCarry Z (K + 1) (i + 1) = 0 := by
    by_cases hZero : backCarry Z (K + 1) (i + 1) = 0
    · exact hZero
    · have hOne : backCarry Z (K + 1) (i + 1) = 1 := by omega
      have hForbidden : GrowingNineHighCut Q Z K (i + 1) := by
        refine ⟨?_, hQLow, ?_, hZLow, ?_⟩
        · simpa only [Nat.add_sub_cancel] using hNine
        · simpa only [backCarry] using hQNextBack
        · simpa only [backCarry] using hOne
      exact False.elim (growing_nine_high_cut_impossible Q Z K (i + 1)
        hRows.w_admissible hRows.z_admissible hRows.w_growth hRows.wz_columns
        (by omega) (by omega) hForbidden)
  have hZY := nongrowing Z (K + 1) i hRows.z_admissible (by omega)
    hRows.z_nongrowth
  rw [hRows.zy_columns i (by omega), hZLow, hCut.z_back,
    hZEleven, hCut.z_low, hZBack] at hZY
  have hYTwo : Y i = 2 := by omega
  have hYLow : carry Y (i + 1) = 0 := by
    change (Y i + carry Y i) / 10 = 0
    simp only [hYTwo, hCut.y_low, Nat.reduceAdd, Nat.reduceDiv]
  have hYA := nongrowing Y (K + 1) i hRows.y_admissible (by omega)
    hRows.y_nongrowth
  rw [hRows.ya_columns i (by omega), hYLow, hCut.y_back,
    hYTwo, hCut.y_low] at hYA
  have hIncoming : A i = 4 + backCarry Y (K + 1) (i + 1) := by omega
  exact ⟨hQLow, hQNextBack, hZEleven, hZLow, hZBack, hYTwo, hYLow, hIncoming⟩

/-- The exact survivor after two Q-nine cells. The old terminal record
is retained, together with the actual mixed cut at the next column. -/
structure Q01SurvivingCut
    (Q Z Y A B G E : Nat → Nat) (K V U i : Nat) : Prop where
  incoming_current : A i = 5
  emitted_current : E i = 2
  incoming_next : A (i + 1) = 9
  source_next : B (i + 1) = 15
  after_cut : MixedNineCut Q Z Y K (i + 1 + 1)
  terminal : FollowingFifteenTerminal A B G E V U i

/-- The A4 alternative contradicts the retained zero successor. The A5
alternative selects the already retained TwoFollowing B15 branch.
No minimum order is an input to this same-row transport theorem. -/
theorem q01_after_two_nines
    (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hRoom : i + 1 + 1 < V)
    (hD : RetainedDeparture A B G E V U i)
    (hZero : E i = 0 → ZeroNext A B G E V U i)
    (hTwo : E i = 2 → TwoFollowing A B G E V U i)
    (hi0 : 0 < i) (hQRoom : i + 1 < K)
    (hCut : Q01DepartureCut Q Z Y K i)
    (hCurrent : Q i = 9) (hNext : Q (i + 1) = 9) :
    Q01SurvivingCut Q Z Y A B G E K V U i := by
  have hWidth := hC.width
  have hEntry := q01_entry P Q Z Y A K i hRows hi0 (by omega) hCut hCurrent
  have hQAfterLow : carry Q (i + 1 + 1) = 0 := by
    change (Q (i + 1) + carry Q (i + 1)) / 10 = 0
    simp only [hNext, hEntry.q_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hQNextBack := backward Q K (i + 1) hRows.w_admissible hQRoom
  rw [hNext, hEntry.q_next_back] at hQNextBack
  have hQAfterBit := backCarry_bounded Q K (i + 1 + 1) hRows.w_admissible.2.2.1
  have hQAfterBack : backCarry Q K (i + 1 + 1) = 1 := by omega
  have hQZ := growing Q Z K (i + 1) hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by omega) hQRoom
  simp only [Nat.add_sub_cancel] at hQZ
  rw [hQAfterLow, hCut.q_back, hNext, hCurrent,
    hEntry.q_next_low, hEntry.q_next_back] at hQZ
  have hZNine : Z (i + 1) = 9 := by omega
  have hZAfterLow : carry Z (i + 1 + 1) = 1 := by
    change (Z (i + 1) + carry Z (i + 1)) / 10 = 1
    simp only [hZNine, hEntry.z_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hZNextBack := backward Z (K + 1) (i + 1) hRows.z_admissible (by omega)
  rw [hZNine, hEntry.z_next_back] at hZNextBack
  have hZAfterBit := backCarry_bounded Z (K + 1) (i + 1 + 1) hRows.z_admissible.2.2.1
  have hZAfterBack : backCarry Z (K + 1) (i + 1 + 1) = 0 := by omega
  have hZY := nongrowing Z (K + 1) (i + 1) hRows.z_admissible
    (by omega) hRows.z_nongrowth
  rw [hRows.zy_columns (i + 1) (by omega), hZAfterLow, hEntry.z_next_back,
    hZNine, hEntry.z_next_low, hZAfterBack] at hZY
  have hYNine : Y (i + 1) = 9 := by omega
  have hYAfterLow : carry Y (i + 1 + 1) = 0 := by
    change (Y (i + 1) + carry Y (i + 1)) / 10 = 0
    simp only [hYNine, hEntry.y_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hYNextBack := backward Y (K + 1) (i + 1) hRows.y_admissible (by omega)
  rw [hYNine] at hYNextBack
  have hYBit := backCarry_bounded Y (K + 1) (i + 1) hRows.y_admissible.2.2.1
  have hYAfterBit := backCarry_bounded Y (K + 1) (i + 1 + 1) hRows.y_admissible.2.2.1
  have hYBackEqual :
      backCarry Y (K + 1) (i + 1 + 1) =
        backCarry Y (K + 1) (i + 1) := by omega
  have hYA := nongrowing Y (K + 1) (i + 1) hRows.y_admissible
    (by omega) hRows.y_nongrowth
  rw [hRows.ya_columns (i + 1) (by omega), hYAfterLow,
    hYNine, hEntry.y_next_low, hYBackEqual] at hYA
  have hNextBalance :
      A (i + 1) + 9 * backCarry Y (K + 1) (i + 1) = 18 := by omega
  have hIncoming := hEntry.incoming
  have hCases : A i = 4 ∨ A i = 5 := by omega
  have hAFive : A i = 5 := by
    rcases hCases with hFour | hFive
    · have hYBackZero : backCarry Y (K + 1) (i + 1) = 0 := by omega
      have hAEighteen : A (i + 1) = 18 := by omega
      have hEmit := hD.emitted_balance
      have hBit := hD.exit.source_next_back_bound
      rw [hFour] at hEmit
      have hEZero : E i = 0 := by omega
      have hANine := (hZero hEZero).incoming_next
      omega
    · exact hFive
  have hYBackOne : backCarry Y (K + 1) (i + 1) = 1 := by omega
  have hANine : A (i + 1) = 9 := by omega
  have hALow : carry A (i + 1 + 1) = 0 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = 0
    simp only [hANine, hD.incoming_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hAMap : ∀ r, r < V + 1 → nextColumns A V r = B r := by
    intro r hr
    exact hC.incoming_columns r (by omega)
  have hAB := growing A B V (i + 1) hC.incoming_admissible hC.incoming_growing
    hAMap (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hAB
  rw [hALow, hD.incoming_cut.back, hANine, hAFive, hD.incoming_next_low] at hAB
  have hABit := backCarry_bounded A V (i + 1) hC.incoming_admissible.2.2.1
  have hBLower : 14 ≤ B (i + 1) := by omega
  have hBUpper : B (i + 1) ≤ 15 := by omega
  have hBBackward := backward B U (i + 1) hC.outgoing.source_admissible (by omega)
  have hBBit := backCarry_bounded B U (i + 1 + 1) hC.outgoing.source_admissible.2.2.1
  have hBBackOne : backCarry B U (i + 1) = 1 := by omega
  have hEmit := hD.emitted_balance
  rw [hAFive, hBBackOne] at hEmit
  have hETwo : E i = 2 := by omega
  have hFollowing := hTwo hETwo
  have hBValues := hFollowing.source_cases
  have hBFifteen : B (i + 1) = 15 := by omega
  have hTerminal := two_following_fifteen_terminal A B G E V U i
    hC hRoom hD.low_cut hETwo hFollowing hBFifteen
  have hAfterCut : MixedNineCut Q Z Y K (i + 1 + 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using hNext
    · change carry Q (i + 1 + 1) + backCarry Q K (i + 1 + 1) = 1
      rw [hQAfterLow, hQAfterBack]
    · change carry Z (i + 1 + 1) + backCarry Z (K + 1) (i + 1 + 1) = 1
      rw [hZAfterLow, hZAfterBack]
    · change carry Y (i + 1 + 1) + backCarry Y (K + 1) (i + 1 + 1) = 1
      rw [hYAfterLow, hYBackEqual, hYBackOne]
  exact ⟨hAFive, hETwo, hANine, hBFifteen, hAfterCut, hTerminal⟩

/-- In the exact Q01 profile, a minimum later than i+2 would force a
third Q-nine cell. The existing mixed-nine step would then give A=9,
contradicting the SAME terminal alternatives A=13 or17. -/
theorem q01_minimum_at_most_two_after
    (P Q Z Y A B G E : Nat → Nat) (K V U m i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hRoom : i + 1 + 1 < V)
    (hD : RetainedDeparture A B G E V U i)
    (hZero : E i = 0 → ZeroNext A B G E V U i)
    (hTwo : E i = 2 → TwoFollowing A B G E V U i)
    (hi0 : 0 < i) (hCut : Q01DepartureCut Q Z Y K i) :
    m ≤ i + 2 := by
  by_cases hOrder : m ≤ i + 2
  · exact hOrder
  · have hLong : i + 2 < m := by omega
    have hOdd : Q (i - 1) % 2 = 1 := by rw [hCut.previous]
    have hCurrent := first_high_odd_locks_suffix P Q Z Y A K 3 m (i - 1) i
      hRows hFirst (by omega) hOdd (by omega) (by omega)
    have hNext := first_high_odd_locks_suffix P Q Z Y A K 3 m (i - 1) (i + 1)
      hRows hFirst (by omega) hOdd (by omega) (by omega)
    have hAfter := first_high_odd_locks_suffix P Q Z Y A K 3 m (i - 1) (i + 1 + 1)
      hRows hFirst (by omega) hOdd (by omega) (by omega)
    have hSurvivor := q01_after_two_nines P Q Z Y A B G E K V U i
      hRows hC hRoom hD hZero hTwo hi0 (by have hK := hFirst.valid; omega)
      hCut hCurrent hNext
    have hStep := mixed_nine_step P Q Z Y A K (i + 1 + 1) hRows
      (by omega) (by have hK := hFirst.valid; omega) hSurvivor.after_cut hAfter
    have hANine := hStep.2.2.1
    rcases hSurvivor.terminal.cases with h | h
    · have hA := h.1; omega
    · have hA := h.1; omega


/-- These two low carries were calculated in the preceding transport.
This additive projection keeps the sealed transport theorem unchanged. -/
private theorem q01_two_nine_low_ports
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i + 1 < K)
    (hCut : Q01DepartureCut Q Z Y K i)
    (hCurrent : Q i = 9) (hNext : Q (i + 1) = 9) :
    carry Q (i + 1 + 1) = 0 ∧ carry Y (i + 1 + 1) = 0 := by
  have hEntry := q01_entry P Q Z Y A K i hRows hi0 (by omega) hCut hCurrent
  have hQAfterLow : carry Q (i + 1 + 1) = 0 := by
    change (Q (i + 1) + carry Q (i + 1)) / 10 = 0
    simp only [hNext, hEntry.q_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hQZ := growing Q Z K (i + 1) hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by omega) hi
  simp only [Nat.add_sub_cancel] at hQZ
  rw [hQAfterLow, hCut.q_back, hNext, hCurrent,
    hEntry.q_next_low, hEntry.q_next_back] at hQZ
  have hZNine : Z (i + 1) = 9 := by omega
  have hZAfterLow : carry Z (i + 1 + 1) = 1 := by
    change (Z (i + 1) + carry Z (i + 1)) / 10 = 1
    simp only [hZNine, hEntry.z_next_low, Nat.reduceAdd, Nat.reduceDiv]
  have hZNextBack := backward Z (K + 1) (i + 1) hRows.z_admissible (by omega)
  rw [hZNine, hEntry.z_next_back] at hZNextBack
  have hZAfterBit := backCarry_bounded Z (K + 1) (i + 1 + 1) hRows.z_admissible.2.2.1
  have hZAfterBack : backCarry Z (K + 1) (i + 1 + 1) = 0 := by omega
  have hZY := nongrowing Z (K + 1) (i + 1) hRows.z_admissible
    (by omega) hRows.z_nongrowth
  rw [hRows.zy_columns (i + 1) (by omega), hZAfterLow, hEntry.z_next_back,
    hZNine, hEntry.z_next_low, hZAfterBack] at hZY
  have hYNine : Y (i + 1) = 9 := by omega
  have hYAfterLow : carry Y (i + 1 + 1) = 0 := by
    change (Y (i + 1) + carry Y (i + 1)) / 10 = 0
    simp only [hYNine, hEntry.y_next_low, Nat.reduceAdd, Nat.reduceDiv]
  exact ⟨hQAfterLow, hYAfterLow⟩

/-- The exact first-high cell in the m=i+2 Q01 boundary. The complete
old survivor remains, and unselected reflected bits stay bounded bits. -/
structure Q01AdjacentTwoCell
    (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat) : Prop where
  survivor : Q01SurvivingCut Q Z Y A B G E K V U i
  coefficients :
    P (i + 1 + 1) = 18 ∧ Q (i + 1 + 1) = 17 ∧
    Z (i + 1 + 1) = 7 ∧ Y (i + 1 + 1) = 16 ∧
    A (i + 1 + 1) = 13 ∧ B (i + 1 + 1) = 3 ∧
    G (i + 1 + 1) = 7 ∧ E (i + 1 + 1) = 9
  reflected_source_inner : carry P (K - 1 - (i + 1 + 1)) = 1
  strict_half : 2 * (i + 1 + 1) + 1 < K
  current_ports :
    carry Q (i + 1 + 1) = 0 ∧ backCarry Q K (i + 1 + 1) = 1 ∧
    carry Z (i + 1 + 1) = 1 ∧ backCarry Z (K + 1) (i + 1 + 1) = 0 ∧
    carry Y (i + 1 + 1) = 0 ∧ backCarry Y (K + 1) (i + 1 + 1) = 1
  next_ports :
    carry Q (i + 1 + 1 + 1) = 1 ∧ backCarry Q K (i + 1 + 1 + 1) ≤ 1 ∧
    carry Z (i + 1 + 1 + 1) = 0 ∧ backCarry Z (K + 1) (i + 1 + 1 + 1) = 1 ∧
    carry Y (i + 1 + 1 + 1) = 1 ∧ backCarry Y (K + 1) (i + 1 + 1 + 1) = 1
  terminal_selected :
    A (i + 1 + 1) = 13 ∧ B (i + 1 + 1) = 3 ∧
    G (i + 1 + 1) = 7 ∧ carry G (i + 1 + 1 + 1) = 0 ∧
    backCarry G U (i + 1 + 1) = 0 ∧ backCarry B U (i + 1 + 1 + 1) = 0

/-- The SAME first-high cell removes the A17 terminal alternative and
the odd-centre placement. The remaining cell is necessary, not a
complete-word or original196 occurrence witness. -/
theorem q01_adjacent_two_cell
    (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 (i + 1 + 1))
    (hi0 : 0 < i) (hCut : Q01DepartureCut Q Z Y K i)
    (hSurvivor : Q01SurvivingCut Q Z Y A B G E K V U i) :
    Q01AdjacentTwoCell P Q Z Y A B G E K V U i := by
  have hValid := hFirst.valid
  have hOdd : Q (i - 1) % 2 = 1 := by rw [hCut.previous]
  have hCurrent := first_high_odd_locks_suffix P Q Z Y A K 3 (i + 1 + 1) (i - 1) i
    hRows hFirst (by omega) hOdd (by omega) (by omega)
  have hNext := first_high_odd_locks_suffix P Q Z Y A K 3 (i + 1 + 1) (i - 1) (i + 1)
    hRows hFirst (by omega) hOdd (by omega) (by omega)
  have hLowPorts := q01_two_nine_low_ports P Q Z Y A K i hRows hi0
    (by omega) hCut hCurrent hNext
  have hMixedQ := hSurvivor.after_cut.q_ports
  have hMixedZ := hSurvivor.after_cut.z_ports
  have hMixedY := hSurvivor.after_cut.y_ports
  change carry Q (i + 1 + 1) + backCarry Q K (i + 1 + 1) = 1 at hMixedQ
  change carry Z (i + 1 + 1) + backCarry Z (K + 1) (i + 1 + 1) = 1 at hMixedZ
  change carry Y (i + 1 + 1) + backCarry Y (K + 1) (i + 1 + 1) = 1 at hMixedY
  have hQBack : backCarry Q K (i + 1 + 1) = 1 := by
    have hLow := hLowPorts.1
    omega
  have hYBack : backCarry Y (K + 1) (i + 1 + 1) = 1 := by
    have hLow := hLowPorts.2
    omega
  have hQUpper := hFirst.pair_bound
  rw [hRows.pw_columns (i + 1 + 1) hValid] at hQUpper
  have hQBackward := backward Q K (i + 1 + 1) hRows.w_admissible hValid
  rw [hQBack] at hQBackward
  have hQBit := backCarry_bounded Q K (i + 1 + 1 + 1) hRows.w_admissible.2.2.1
  have hQLower : 9 ≤ Q (i + 1 + 1) := by omega
  have hANecessary : 13 ≤ A (i + 1 + 1) := by
    rcases hSurvivor.terminal.cases with h | h
    · have hA := h.1
      omega
    · have hA := h.1
      omega
  have hQNotNine : Q (i + 1 + 1) ≠ 9 := by
    intro hNine
    have hStep := mixed_nine_step P Q Z Y A K (i + 1 + 1) hRows
      (by omega) hValid hSurvivor.after_cut hNine
    have hA := hStep.2.2.1
    omega
  have hQTen : 10 ≤ Q (i + 1 + 1) := by omega
  have hQNextLow : carry Q (i + 1 + 1 + 1) = 1 := by
    change (Q (i + 1 + 1) + carry Q (i + 1 + 1)) / 10 = 1
    rw [hLowPorts.1]
    omega
  have hPrevious := backward Q K (i + 1 + 1 - 1) hRows.w_admissible (by omega)
  have hPreviousIndex : i + 1 + 1 - 1 + 1 = i + 1 + 1 := by omega
  rw [hPreviousIndex, hSurvivor.after_cut.previous, hQBack] at hPrevious
  have hPreviousBack : backCarry Q K (i + 1 + 1 - 1) = 1 := by
    simpa only [Nat.reduceAdd, Nat.reduceDiv] using hPrevious
  have hQZ := growing Q Z K (i + 1 + 1) hRows.w_admissible hRows.w_growth
    hRows.wz_columns (by omega) hValid
  rw [hQNextLow, hPreviousBack, hSurvivor.after_cut.previous, hLowPorts.1, hQBack] at hQZ
  have hZUpper : Z (i + 1 + 1) ≤ 7 := by omega
  have hZBackward := backward Z (K + 1) (i + 1 + 1) hRows.z_admissible (by omega)
  have hZBit := backCarry_bounded Z (K + 1) (i + 1 + 1 + 1) hRows.z_admissible.2.2.1
  have hZBack : backCarry Z (K + 1) (i + 1 + 1) = 0 := by omega
  have hZLow : carry Z (i + 1 + 1) = 1 := by omega
  have hZNextLow : carry Z (i + 1 + 1 + 1) = 0 := by
    change (Z (i + 1 + 1) + carry Z (i + 1 + 1)) / 10 = 0
    rw [hZLow]
    omega
  have hZY := nongrowing Z (K + 1) (i + 1 + 1) hRows.z_admissible
    (by omega) hRows.z_nongrowth
  rw [hRows.zy_columns (i + 1 + 1) (by omega), hZNextLow, hZBack, hZLow] at hZY
  have hYUpper : Y (i + 1 + 1) ≤ 16 := by omega
  have hYBit := backCarry_bounded Y (K + 1) (i + 1 + 1 + 1) hRows.y_admissible.2.2.1
  have hYA := nongrowing Y (K + 1) (i + 1 + 1) hRows.y_admissible
    (by omega) hRows.y_nongrowth
  rw [hRows.ya_columns (i + 1 + 1) (by omega), hYBack, hLowPorts.2] at hYA
  have hYTen : 10 ≤ Y (i + 1 + 1) := by
    by_cases hTen : 10 ≤ Y (i + 1 + 1)
    · exact hTen
    · have hYNextZero : carry Y (i + 1 + 1 + 1) = 0 := by
        change (Y (i + 1 + 1) + carry Y (i + 1 + 1)) / 10 = 0
        rw [hLowPorts.2]
        omega
      rw [hYNextZero] at hYA
      omega
  have hYNextLow : carry Y (i + 1 + 1 + 1) = 1 := by
    change (Y (i + 1 + 1) + carry Y (i + 1 + 1)) / 10 = 1
    rw [hLowPorts.2]
    omega
  rw [hYNextLow] at hYA
  have hAUpper : A (i + 1 + 1) ≤ 13 := by omega
  have hSelected :
      A (i + 1 + 1) = 13 ∧ B (i + 1 + 1) = 3 ∧
      G (i + 1 + 1) = 7 ∧ carry G (i + 1 + 1 + 1) = 0 ∧
      backCarry G U (i + 1 + 1) = 0 ∧ backCarry B U (i + 1 + 1 + 1) = 0 := by
    rcases hSurvivor.terminal.cases with h | h
    · exact h
    · have hA := h.1
      omega
  have hAThirteen := hSelected.1
  have hYExact : Y (i + 1 + 1) = 16 ∧
      backCarry Y (K + 1) (i + 1 + 1 + 1) = 1 := by omega
  have hZExact : Z (i + 1 + 1) = 7 ∧
      backCarry Z (K + 1) (i + 1 + 1 + 1) = 1 := by
    have hY := hYExact.1
    omega
  have hQSeventeen : Q (i + 1 + 1) = 17 := by
    have hZ := hZExact.1
    omega
  have hPBound := hRows.p_admissible.2.2.1 (i + 1 + 1) hValid
  have hPLarge := hFirst.large
  have hPBit := hFirst.reflected_bit
  have hPPair := hFirst.pair
  rw [hRows.pw_columns (i + 1 + 1) hValid, hQSeventeen] at hPPair
  have hPExact : P (i + 1 + 1) = 18 ∧
      carry P (K - 1 - (i + 1 + 1)) = 1 := by omega
  have hStrict : 2 * (i + 1 + 1) + 1 < K := by
    have hHalf := hFirst.half
    have hInner := hPExact.2
    by_cases hCentre : i + 1 + 1 = K - 1 - (i + 1 + 1)
    · have hZero := (hFirst.centre hCentre).2.1
      omega
    · omega
  refine ⟨hSurvivor, ?_, hPExact.2, hStrict, ?_, ?_, hSelected⟩
  · exact ⟨hPExact.1, hQSeventeen, hZExact.1, hYExact.1,
      hSelected.1, hSelected.2.1, hSelected.2.2.1, hSurvivor.terminal.after_emitted⟩
  · exact ⟨hLowPorts.1, hQBack, hZLow, hZBack, hLowPorts.2, hYBack⟩
  · exact ⟨hQNextLow, hQBit, hZNextLow, hZExact.2, hYNextLow, hYExact.2⟩


#print axioms Q01DepartureCut
#print axioms Q01SurvivingCut
#print axioms q01_after_two_nines
#print axioms q01_minimum_at_most_two_after

#print axioms Q01AdjacentTwoCell
#print axioms q01_adjacent_two_cell

end Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

