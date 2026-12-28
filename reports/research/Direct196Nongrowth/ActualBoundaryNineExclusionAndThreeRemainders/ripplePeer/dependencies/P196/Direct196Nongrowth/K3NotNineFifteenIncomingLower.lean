import P196.Direct196Nongrowth.UniformEvenResidualOutput
import P196.Direct196Nongrowth.TenSmallReturnClockSafe
import P196.Direct196Nongrowth.UniformEvenResidual
import P196.Direct196Nongrowth.EvenExitIncomingSmallReturn
import P196.Direct196Nongrowth.TenNinePairInterruption
import P196.Direct196Nongrowth.TwoNongrowingHighExitBound
import P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar
import P196.Direct196Nongrowth.GrowingMatchedOneEleven
import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet
import P196.Direct196Nongrowth.K3NotNineFifteenFourthProfiles
import P196.Direct196Nongrowth.GrowingMatchedOffset
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Direct196Nongrowth.OlderHighAdjacentBounds

/-! SOURCE_ONLY_UNCOMPILED.
New incoming-prefix composition for the U2=15,U3=14 branch. The admitted
matched-offset theorem is used only with c=6 and c=5, within its 1..8 domain.
The sole new scalar classification is the offset-nine boundary. Both incoming
wrap phases and the whole earlier global result are retained. Canonical
transport uses existing bounded uniqueness; no infinite-tail equality or
selected-seed premise is introduced. The old R64 head dependencies retain
their recorded native-timeout qualification; the Drafts import is unbound. -/
/-! Additive incoming restrictions for U3=9/10/11. The shared initial matched
ports and bounded canonical lift are factored once. All old full6/7/8 public
types and the complete old global proof are unchanged. New offset-zero keeps
both phases; the existing full10 upper bound is applied without reproof. -/
namespace Direct196Nongrowth.K3NotNineFifteenIncomingLower

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineFifteenFourthProfiles
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The offset-nine boundary is outside physical_matched_growing_offset's
1..8 domain. Only the exact balance and SAME reflected recurrence are used. -/
private theorem incoming_offset_nine
    (a delta back lowNext : Nat)
    (ha : a ≤ 18) (hDelta : delta ≤ 1)
    (hBack : back = (a + delta) / 10)
    (hBalance : a + back = 9 + 10 * lowNext) :
    a = 9 + 9 * back ∧ lowNext = back := by
  by_cases hSmall : a ≤ 8
  · have hDiv : (a + delta) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hDiv] at hBack
    omega
  · by_cases hNine : a = 9
    · have hBit : back ≤ 1 := by omega
      omega
    · have hDiv : (a + delta) / 10 = 1 := by omega
      rw [hDiv] at hBack
      omega

/-- Shared initial matched ports, extracted from the earlier fourteen proof. -/
private theorem one_seven_fifteen_initial_ports
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 3 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15) :
    p 0 = 10 ∧
    (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
    (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2) :=
by
  have hOuter := next_column_overflow_outer p N hp.1 hGrow
  have hOneBit := carry_bounded p N hp.2.2.1 1 (by omega)
  have hPositive := hp.2.1
  have hOuterOne := hPrefix.1
  have hP0 : p 0 = 10 := by omega
  have hLow1 : carry p 1 = 1 := by omega
  have hFirst :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      p N 1 1 6 1 hp ⟨by decide, by omega⟩ hGrow
      (by change p 0 = 10; exact hP0) hLow1
      (by change carry p N = 1; exact hGrow)
      (by change nextColumns p N 1 = 7; exact hPrefix.2.1)
      (by decide)
  have hGrowth2 := next_column_overflow_interior p N 2
    (by decide) (by omega) hp.2.2.2.1 hGrow
  have hIndex2 : N - 2 + 1 = N - 1 := by omega
  rw [hIndex2] at hGrowth2
  change nextColumns p N 2 + 10 * (carry p 3 + backCarry p N 1) =
    p 2 + p 1 + carry p 2 + backCarry p N 2 at hGrowth2
  rw [hPrefix.2.2, hFirst.1, hFirst.2] at hGrowth2
  have hBalance2 : p 2 + backCarry p N 2 = 9 + 10 * carry p 3 := by omega
  have hBack2 := (folded_carry_transition p N 2 (by omega) hp.2.2.2.1).2
  have hIndexBack2 : N - 1 - 2 = N - 3 := by omega
  rw [hIndexBack2] at hBack2
  change backCarry p N 2 = (p 2 + backCarry p N 3) / 10 at hBack2
  have hSecond := incoming_offset_nine (p 2) (backCarry p N 3)
    (backCarry p N 2) (carry p 3) (hp.2.2.1 2 (by omega))
    (carry_bounded p N hp.2.2.1 (N - 3) (by omega)) hBack2 hBalance2
  exact ⟨hP0, hFirst, hSecond⟩

/-- Existing bounded canonical APIs supply the SAME one-step predecessor.
Only its active output range is identified with the caller's word. -/
private theorem canonical_outer_one_predecessor
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L)
    (hOuter : columnSum d L 0 = 1) :
    ∃ (p : Nat → Nat) (N : Nat),
      Canonical n p N ∧ carry (columnSum p N) N = 1 ∧ N + 1 = L ∧
      ∀ i, i < L → nextColumns (columnSum p N) N i = columnSum d L i := by
  obtain ⟨p, N, hp⟩ := canonical_exists n hn
  let q := columnSum p N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible n p N hp
  obtain ⟨v, hv, hRepresentation⟩ :=
    representation_next n p q N hp (fun _ _ => rfl)
  obtain ⟨hWidth, hAgree⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step n) v d (nextWidth q N) L hv hd
  have hMap : ∀ i, i < L → nextColumns q N i = columnSum d L i := by
    intro i hi
    have hi' : i < nextWidth q N := by omega
    exact (hRepresentation i hi').symm.trans (hAgree i hi')
  have hOne : nextColumns q N 0 = 1 := (hMap 0 hd.1).trans hOuter
  have hBit := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
  have hGrow : carry q N = 1 := by
    by_cases hZero : carry q N = 0
    · have hLower := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
      omega
    · omega
  have hNewWidth : nextWidth q N = N + 1 := by simp only [nextWidth, hGrow, Nat.one_ne_zero, if_false]
  exact ⟨p, N, hp, hGrow, hNewWidth.symm.trans hWidth, hMap⟩

/-- The other edge, offset zero, retains the zero and nine phases. -/
private theorem incoming_offset_zero
    (a delta back lowNext : Nat)
    (ha : a ≤ 18) (hDelta : delta ≤ 1)
    (hBack : back = (a + delta) / 10)
    (hBalance : a + back = 10 * lowNext) :
    a = 9 * back ∧ lowNext = back := by
  by_cases hSmall : a ≤ 8
  · have hDiv : (a + delta) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hDiv] at hBack
    omega
  · by_cases hNine : a = 9
    · have hBit : back ≤ 1 := by omega
      omega
    · have hDiv : (a + delta) / 10 = 1 := by omega
      rw [hDiv] at hBack
      omega

theorem physical_one_seven_fifteen_fourteen_ports
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 5 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 14) :
    p 0 = 10 ∧
    (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
    (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2) ∧
    (p 3 = 5 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
    4 ≤ nextColumns p N 4 := by
  obtain ⟨hP0, hFirst, hSecond⟩ := one_seven_fifteen_initial_ports
    p N hp (by omega) hGrow ⟨hPrefix.1, hPrefix.2.1, hPrefix.2.2.1⟩
  have hThird :=
    P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
      p N 3 9 5 (backCarry p N 2) hp ⟨by decide, by omega⟩ hGrow
      (by change p 2 = 9 + 9 * backCarry p N 2; exact hSecond.1)
      hSecond.2 rfl
      (by change nextColumns p N 3 = 14; exact hPrefix.2.2.2)
      (by decide)
  have hGrowth4 := next_column_overflow_interior p N 4
    (by decide) (by omega) hp.2.2.2.1 hGrow
  have hIndex4 : N - 4 + 1 = N - 3 := by omega
  rw [hIndex4] at hGrowth4
  change nextColumns p N 4 + 10 * (carry p 5 + backCarry p N 3) =
    p 4 + p 3 + carry p 4 + backCarry p N 4 at hGrowth4
  rw [hThird.1, hThird.2] at hGrowth4
  have hColumn4 := column_equation p 4
  rw [hThird.2] at hColumn4
  have hBack3Bit := carry_bounded p N hp.2.2.1 (N - 3) (by omega)
  have hLower : 4 ≤ nextColumns p N 4 := by
    change backCarry p N 3 ≤ 1 at hBack3Bit
    omega
  exact ⟨hP0, hFirst, hSecond, hThird, hLower⟩


theorem canonical_one_seven_fifteen_fourteen_lower
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 6 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 14) :
    4 ≤ columnSum d L 4 := by
  obtain ⟨p, N, hp, hGrow, hWidth, hMap⟩ :=
    canonical_outer_one_predecessor n d L hn hd hPrefix.1
  let q := columnSum p N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible n p N hp
  have hNextPrefix : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 7 ∧
      nextColumns q N 2 = 15 ∧ nextColumns q N 3 = 14 :=
    ⟨(hMap 0 (by omega)).trans hPrefix.1,
     (hMap 1 (by omega)).trans hPrefix.2.1,
     (hMap 2 (by omega)).trans hPrefix.2.2.1,
     (hMap 3 (by omega)).trans hPrefix.2.2.2⟩
  have hPhysical := physical_one_seven_fifteen_fourteen_ports
    q N hq (by omega) hGrow hNextPrefix
  rw [← hMap 4 (by omega)]
  exact hPhysical.2.2.2.2


theorem global_not_nine_fifteen_no_fourteen
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (FifteenContinuation (columnSum p L) L ∧
          (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
        columnSum p L 3 ≠ 14 ∧
        (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_fourth_profiles t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  have hPrefix : ThreeZeroPrefix (columnSum p L) L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hNoFourteen : columnSum p L 3 ≠ 14 := by
    intro hFourteen
    have hTime := hCommon.1
    have hClock : t - 7 + 1 = t - 6 := by omega
    have hStep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
      change orbit 196 (t - 7 + 1) = orbit 196 (t - 6)
      rw [hClock]
    have hCan : Canonical (step (orbit 196 (t - 7))) p L := by
      rw [hStep]
      exact hp
    have hLower := canonical_one_seven_fifteen_fourteen_lower
      (orbit 196 (t - 7)) p L (orbit_positive 196 (by decide) (t - 7))
      hCan (by omega) ⟨hPrefix.1, hPrefix.2.1, hFifteen, hFourteen⟩
    have hUpper := hOld.2 hFourteen
    omega
  refine ⟨hOld, hNoFourteen, ?_⟩
  rcases hOld.1.2.2.1 with hNine | hTen | hElevenCase | hFourteen
  · exact Or.inl hNine.1
  · exact Or.inr (Or.inl hTen.1)
  · exact Or.inr (Or.inr hElevenCase.1)
  · exact False.elim (hNoFourteen hFourteen.1)


theorem physical_one_seven_fifteen_small_fourth_ports
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 5 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15) :
    (p 0 = 10 ∧
      (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
      (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2)) ∧
    (nextColumns p N 3 = 9 →
      (p 3 = 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      (p 3 = 0 ∨ p 3 = 9) ∧
      (p 3 = 9 → p 2 = 18) ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 10) ∧
    (nextColumns p N 3 = 10 →
      (p 3 = 1 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 11) ∧
    (nextColumns p N 3 = 11 →
      (p 3 = 2 + 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
      1 ≤ nextColumns p N 4 ∧
      nextColumns p N 4 + backCarry p N 3 ≤ 12) := by
  have hInitial := one_seven_fifteen_initial_ports p N hp (by omega) hGrow hPrefix
  have hSecond := hInitial.2.2
  refine ⟨hInitial, ?_, ?_, ?_⟩
  · intro hNine
    have hGrowth3 := next_column_overflow_interior p N 3
      (by decide) (by omega) hp.2.2.2.1 hGrow
    have hIndex3 : N - 3 + 1 = N - 2 := by omega
    rw [hIndex3] at hGrowth3
    change nextColumns p N 3 + 10 * (carry p 4 + backCarry p N 2) =
      p 3 + p 2 + carry p 3 + backCarry p N 3 at hGrowth3
    rw [hNine, hSecond.1, hSecond.2] at hGrowth3
    have hBalance : p 3 + backCarry p N 3 = 10 * carry p 4 := by omega
    have hBack := (folded_carry_transition p N 3 (by omega) hp.2.2.2.1).2
    have hIndexBack : N - 1 - 3 = N - 4 := by omega
    rw [hIndexBack] at hBack
    change backCarry p N 3 = (p 3 + backCarry p N 4) / 10 at hBack
    have hZero := incoming_offset_zero (p 3) (backCarry p N 4)
      (backCarry p N 3) (carry p 4) (hp.2.2.1 3 (by omega))
      (carry_bounded p N hp.2.2.1 (N - 4) (by omega)) hBack hBalance
    have hBit := carry_bounded p N hp.2.2.1 (N - 3) (by omega)
    change backCarry p N 3 ≤ 1 at hBit
    have hCases : p 3 = 0 ∨ p 3 = 9 := by
      have he := hZero.1
      omega
    have hPrevious : p 3 = 9 → p 2 = 18 := by
      intro hP3
      have hB2 := carry_bounded p N hp.2.2.1 (N - 2) (by omega)
      change backCarry p N 2 ≤ 1 at hB2
      have hRec : carry p 4 = (p 3 + carry p 3) / 10 := rfl
      rw [hZero.2, hSecond.2, hP3] at hRec
      have he := hZero.1
      have hp2 := hSecond.1
      omega
    have hUpper :=
      P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous
        p (nextColumns p N) N 3 0 hp hGrow rfl (by omega)
        (by have he := hZero.1; omega)
    change nextColumns p N 4 + backCarry p N 3 ≤ 10 at hUpper
    exact ⟨hZero, hCases, hPrevious, hUpper⟩
  · intro hTen
    have hMatched :=
      P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        p N 3 9 1 (backCarry p N 2) hp ⟨by decide, by omega⟩ hGrow
        (by change p 2 = 9 + 9 * backCarry p N 2; exact hSecond.1)
        hSecond.2 rfl
        (by change nextColumns p N 3 = 10; exact hTen) (by decide)
    have hUpper :=
      P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous
        p (nextColumns p N) N 3 1 hp hGrow rfl (by omega)
        (by have he := hMatched.1; omega)
    change nextColumns p N 4 + backCarry p N 3 ≤ 11 at hUpper
    exact ⟨hMatched, hUpper⟩
  · intro hEleven
    have hMatched :=
      P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        p N 3 9 2 (backCarry p N 2) hp ⟨by decide, by omega⟩ hGrow
        (by change p 2 = 9 + 9 * backCarry p N 2; exact hSecond.1)
        hSecond.2 rfl
        (by change nextColumns p N 3 = 11; exact hEleven) (by decide)
    have hUpper :=
      P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous
        p (nextColumns p N) N 3 2 hp hGrow rfl (by omega)
        (by have he := hMatched.1; omega)
    change nextColumns p N 4 + backCarry p N 3 ≤ 12 at hUpper
    have hGrowth4 := next_column_overflow_interior p N 4
      (by decide) (by omega) hp.2.2.2.1 hGrow
    have hIndex4 : N - 4 + 1 = N - 3 := by omega
    rw [hIndex4] at hGrowth4
    change nextColumns p N 4 + 10 * (carry p 5 + backCarry p N 3) =
      p 4 + p 3 + carry p 4 + backCarry p N 4 at hGrowth4
    rw [hMatched.1, hMatched.2] at hGrowth4
    have hColumn := column_equation p 4
    rw [hMatched.2] at hColumn
    have hBit := carry_bounded p N hp.2.2.1 (N - 3) (by omega)
    change backCarry p N 3 ≤ 1 at hBit
    have hLower : 1 ≤ nextColumns p N 4 := by omega
    exact ⟨hMatched, hLower, hUpper⟩


theorem canonical_one_seven_fifteen_small_fourth_bounds
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 6 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15) :
    (columnSum d L 3 = 9 → columnSum d L 4 ≤ 10) ∧
    (columnSum d L 3 = 10 → columnSum d L 4 ≤ 11) ∧
    (columnSum d L 3 = 11 → 1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 12) := by
  obtain ⟨p, N, hp, hGrow, hWidth, hMap⟩ :=
    canonical_outer_one_predecessor n d L hn hd hPrefix.1
  let q := columnSum p N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible n p N hp
  have hNextPrefix : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 7 ∧
      nextColumns q N 2 = 15 :=
    ⟨(hMap 0 (by omega)).trans hPrefix.1,
     (hMap 1 (by omega)).trans hPrefix.2.1,
     (hMap 2 (by omega)).trans hPrefix.2.2⟩
  have hPhysical := physical_one_seven_fifteen_small_fourth_ports
    q N hq (by omega) hGrow hNextPrefix
  have hMap3 := hMap 3 (by omega)
  have hMap4 := hMap 4 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hNine
    have hCase := hPhysical.2.1 (hMap3.trans hNine)
    have hUpper := hCase.2.2.2
    omega
  · intro hTen
    have hCase := hPhysical.2.2.1 (hMap3.trans hTen)
    have hUpper := hCase.2
    omega
  · intro hEleven
    have hCase := hPhysical.2.2.2 (hMap3.trans hEleven)
    have hLower := hCase.2.1
    have hUpper := hCase.2.2
    constructor <;> omega


theorem global_not_nine_fifteen_small_fourth_bounds
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_no_fourteen t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hTime := hCommon.1
  have hClock : t - 7 + 1 = t - 6 := by omega
  have hStep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
    change orbit 196 (t - 7 + 1) = orbit 196 (t - 6)
    rw [hClock]
  have hCan : Canonical (step (orbit 196 (t - 7))) p L := by
    rw [hStep]
    exact hp
  have hBounds := canonical_one_seven_fifteen_small_fourth_bounds
    (orbit 196 (t - 7)) p L (orbit_positive 196 (by decide) (t - 7))
    hCan (by omega) ⟨hPrefix.1, hPrefix.2.1, hFifteen⟩
  refine ⟨hOld, ?_, hBounds.2.1, hBounds.2.2⟩
  intro hNine
  have hBack4 : carry u (L - 4) = 1 := by
    rcases hOld.1.1.2.2.1 with hA | hB | hC | hD
    · exact hA.2.2.1
    · have hx := hB.1
      omega
    · have hx := hC.1
      omega
    · have hx := hD.1
      omega
  have hTransition := (folded_carry_transition u L 4 (by omega) hu.2.2.2.1).2
  have hIndex : L - 1 - 4 = L - 5 := by omega
  rw [hIndex, hBack4] at hTransition
  have hBit := carry_bounded u L hu.2.2.1 (L - 5) (by omega)
  have hLower : 9 ≤ u 4 := by omega
  exact ⟨hLower, hBounds.1 hNine⟩


#print axioms physical_one_seven_fifteen_fourteen_ports
#print axioms canonical_one_seven_fifteen_fourteen_lower
#print axioms global_not_nine_fifteen_no_fourteen
#print axioms physical_one_seven_fifteen_small_fourth_ports
#print axioms canonical_one_seven_fifteen_small_fourth_bounds
#print axioms global_not_nine_fifteen_small_fourth_bounds

/-! Additive U3-ten contraction. Only the current reflected-one arm is excluded. The previous global result, both other U3 values, and all remaining reflected-zero alternatives are retained. Existing one-eleven9 and stronger previous-nine14 supply the incoming contradiction; no old classification or ray proof is repeated. -/

private theorem eleven_two_seven_ten_grows_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hRoom : 4 ≤ L) (hGrow : carry q L = 1)
    (hPrefix : q 0 = 11 ∧ q 1 = 2 ∧ q 2 = 7 ∧ q 3 = 10) :
    nextColumns q L 3 = 8 := by
  have hLow1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hPrefix.1]
    rfl
  have hLow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hPrefix.2.1, hLow1]
    rfl
  have hLow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hPrefix.2.2.1, hLow2]
    rfl
  have hLow4 : carry q 4 = 1 := by
    change (q 3 + carry q 3) / 10 = 1
    rw [hPrefix.2.2.2, hLow3]
    rfl
  have hAfter := carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hT3 := (folded_carry_transition q L 3 (by omega) hq.2.2.2.1).2
  have hI3 : L - 1 - 3 = L - 4 := by omega
  rw [hI3, hPrefix.2.2.2] at hT3
  have hBack3 : carry q (L - 3) = 1 := by omega
  have hT2 := (folded_carry_transition q L 2 (by omega) hq.2.2.2.1).2
  have hI2 : L - 1 - 2 = L - 3 := by omega
  rw [hI2, hPrefix.2.2.1, hBack3] at hT2
  have hBack2 : carry q (L - 2) = 0 := by omega
  have hBalance := next_column_overflow_interior q L 3
    (by decide) (by omega) hq.2.2.2.1 hGrow
  have hIndex : L - 3 + 1 = L - 2 := by omega
  rw [hIndex] at hBalance
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L - 2)) =
    q 3 + q 2 + carry q 3 + carry q (L - 3) at hBalance
  have hThree := hPrefix.2.2.2
  have hTwo := hPrefix.2.2.1
  omega

theorem physical_one_seven_fifteen_ten_eleven_zero_back
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 6 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 10 ∧
      nextColumns p N 4 = 11) :
    backCarry (nextColumns p N) (N + 1) 5 = 0 := by
  have hEarlier := physical_one_seven_fifteen_small_fourth_ports
    p N hp (by omega) hGrow ⟨hPrefix.1, hPrefix.2.1, hPrefix.2.2.1⟩
  have hTen := hEarlier.2.2.1 hPrefix.2.2.2.1
  have hOneEleven :=
    P196.Direct196Nongrowth.GrowingMatchedOneEleven.growing_matched_one_eleven_frame
      p N 4 (backCarry p N 3) hp ⟨by decide, by omega⟩ hGrow
      ⟨hTen.1.1, hTen.1.2, rfl⟩ hPrefix.2.2.2.2
  have hNext : Admissible (N + 1) (nextColumns p N) := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next p N hp
  have hBit := carry_bounded (nextColumns p N) (N + 1)
    hNext.2.2.1 ((N + 1) - 5) (Nat.sub_le _ _)
  change backCarry (nextColumns p N) (N + 1) 5 ≤ 1 at hBit
  by_cases hZero : backCarry (nextColumns p N) (N + 1) 5 = 0
  · exact hZero
  · have hOne : backCarry (nextColumns p N) (N + 1) 5 = 1 := by omega
    exact False.elim
      (P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
        p (nextColumns p N) N 5 hp hNext (by decide) (by omega) hGrow
        (fun _ _ => rfl) hOneEleven.2.1 hOneEleven.2.2.2.2.1
        hOneEleven.2.2.2.1 hOne)


theorem canonical_one_seven_fifteen_ten_eleven_zero_back
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 7 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 10 ∧
      columnSum d L 4 = 11) :
    backCarry (columnSum d L) L 5 = 0 := by
  obtain ⟨p, N, hp, hGrow, hWidth, hMap⟩ :=
    canonical_outer_one_predecessor n d L hn hd hPrefix.1
  let q := columnSum p N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible n p N hp
  have hNextPrefix : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 7 ∧
      nextColumns q N 2 = 15 ∧ nextColumns q N 3 = 10 ∧
      nextColumns q N 4 = 11 :=
    ⟨(hMap 0 (by omega)).trans hPrefix.1,
     (hMap 1 (by omega)).trans hPrefix.2.1,
     (hMap 2 (by omega)).trans hPrefix.2.2.1,
     (hMap 3 (by omega)).trans hPrefix.2.2.2.1,
     (hMap 4 (by omega)).trans hPrefix.2.2.2.2⟩
  have hPhysical := physical_one_seven_fifteen_ten_eleven_zero_back
    q N hq (by omega) hGrow hNextPrefix
  have hCarry := carry_congr_upto (nextColumns q N) (columnSum d L) L
    hMap (L - 5) (Nat.sub_le _ _)
  change carry (nextColumns q N) (N + 1 - 5) = 0 at hPhysical
  rw [hWidth] at hPhysical
  change carry (columnSum d L) (L - 5) = 0
  exact hCarry.symm.trans hPhysical


theorem fifteen_ten_back_one_forces_eleven
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hRoom : 5 ≤ L)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hContinuation : FifteenContinuation u L)
    (hTen : u 3 = 10) (hUpper : u 4 ≤ 11)
    (hBack : carry u (L - 4) = 1) (hNotTen : Q u L 3 ≠ 10) :
    u 4 = 11 ∧ carry u (L - 5) = 1 := by
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hTenRow : carry (T u L) 4 = 0 ∧
      Q u L 3 = 6 + 4 * carry u (L - 4) +
        2 * carry (T u L) (L - 4) + carry (R u L) (L - 4) := by
    rcases hContinuation.2.2.1 with hA | hB | hC | hD
    · have hx := hA.1
      omega
    · exact ⟨hB.2.1, hB.2.2.2.2⟩
    · have hx := hC.1
      omega
    · have hx := hD.1
      omega
  have hi : 4 < L := by omega
  have hIndex : L - 1 - 4 = L - 5 := by omega
  have hUAfter := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hTAfter := carry_bounded (T u L) L hT.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hRAfter := carry_bounded (R u L) L hR.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hRBackBit := carry_bounded (R u L) L hR.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hUt := (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hTt := (folded_carry_transition (T u L) L 4 hi hT.2.2.2.1).2
  have hRt := (folded_carry_transition (R u L) L 4 hi hR.2.2.2.1).2
  rw [hIndex, hBack] at hUt
  rw [hIndex] at hTt hRt
  have hUe := folded_emission_no_overflow u L 4 hi hu.2.2.2.1 hcU
  have hTe := folded_emission_no_overflow (T u L) L 4 hi hT.2.2.2.1 hcT
  change T u L 4 = (u 4 + carry u 4) % 10 +
    (u 4 + carry u (L - 1 - 4)) % 10 at hUe
  change R u L 4 = (T u L 4 + carry (T u L) 4) % 10 +
    (T u L 4 + carry (T u L) (L - 1 - 4)) % 10 at hTe
  rw [hIndex, hContinuation.1] at hUe
  rw [hIndex, hTenRow.1, Nat.add_zero] at hTe
  have hULower : 9 ≤ u 4 := by omega
  have hLinearU : T u L 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) := by omega
  have hTSmall : T u L 4 ≤ 4 := by omega
  have hTBack : carry (T u L) (L - 4) = 0 := by omega
  have hRBack : carry (R u L) (L - 4) = 1 := by
    have hQ := hTenRow.2
    omega
  have hRLower : 9 ≤ R u L 4 := by omega
  have hLinearT : R u L 4 = 2 * T u L 4 + carry (T u L) (L - 5) := by omega
  have hTFour : T u L 4 = 4 := by omega
  exact ⟨by omega, by omega⟩


theorem global_not_nine_fifteen_ten_zero_back
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_small_fourth_bounds t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hTen
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  rcases hPrefix with ⟨hU0, hU1, _, _, _, _, _, hEither⟩
  have hQ2 : Q u L 2 = 7 := by
    rcases hEither with hA | hB
    · exact hA.2.2.2.1
    · have hx := hB.1
      omega
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  have hNotTen : Q u L 3 ≠ 10 := by
    intro hQTen
    rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
    have hAdmG :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
    have hG2 : columnSum g W 2 = 7 :=
      (hQMap 2 (by omega)).symm.trans hQ2
    have hG3 : columnSum g W 3 = 10 :=
      (hQMap 3 (by omega)).symm.trans hQTen
    have hEmit := eleven_two_seven_ten_grows_eight
      (columnSum g W) W hAdmG (by omega) hgrow ⟨hEleven, hTwo, hG2, hG3⟩
    have hIncomingWidth := hfull.previous.original.entry.incoming_width
    have hIncoming := hfull.previous.original.entry.incoming_columns 3 (by omega)
    have hE3 : columnSum e ell 3 = 8 := hIncoming.symm.trans hEmit
    have hProfile :=
      hfull.previous.original.entry.full.profiled.three (by rfl) 3 (by omega)
    exact hProfile.2.2.2.1 hE3
  have hBit := carry_bounded u L hu.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hBackZero : carry u (L - 4) = 0 := by
    by_cases hZero : carry u (L - 4) = 0
    · exact hZero
    · have hOne : carry u (L - 4) = 1 := by omega
      have hForced := fifteen_ten_back_one_forces_eleven
        u L hu (by omega) hcU hcT hOld.1.1.1 hTen
        (hOld.2.2.1 hTen) hOne hNotTen
      have hTime := hCommon.1
      have hClock : t - 7 + 1 = t - 6 := by omega
      have hStep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
        change orbit 196 (t - 7 + 1) = orbit 196 (t - 6)
        rw [hClock]
      have hCan : Canonical (step (orbit 196 (t - 7))) p L := by
        rw [hStep]
        exact hp
      have hAfterZero := canonical_one_seven_fifteen_ten_eleven_zero_back
        (orbit 196 (t - 7)) p L (orbit_positive 196 (by decide) (t - 7))
        hCan (by omega) ⟨hU0, hU1, hFifteen, hTen, hForced.1⟩
      change carry u (L - 5) = 0 at hAfterZero
      have hAfterOne := hForced.2
      omega
  have hTransition := (folded_carry_transition u L 4 (by omega) hu.2.2.2.1).2
  have hIndex : L - 1 - 4 = L - 5 := by omega
  rw [hIndex, hBackZero] at hTransition
  exact ⟨hBackZero, by omega⟩


#print axioms physical_one_seven_fifteen_ten_eleven_zero_back
#print axioms canonical_one_seven_fifteen_ten_eleven_zero_back
#print axioms fifteen_ten_back_one_forces_eleven
#print axioms global_not_nine_fifteen_ten_zero_back

/-! Additive necessary following ports for U3nine. Both U4 phases and every unassigned following reflected bit are retained. -/

/-- Exact following ports for the nine arm; all reflected bits at5 remain
free unless an implication below explicitly correlates them. -/
def NineFollowing (u : Nat → Nat) (L : Nat) : Prop :=
  carry (T u L) (L - 4) = 0 ∧ carry (R u L) (L - 4) = 0 ∧
  Q u L 3 = 2 ∧ carry u 5 = 1 ∧ carry (T u L) 5 = 0 ∧
  carry (R u L) 5 = 0 ∧ T u L 4 ≤ 2 ∧
  R u L 4 = 2 * T u L 4 + carry (T u L) (L - 5) ∧ R u L 4 ≤ 5 ∧
  (u 4 = 9 → carry u (L - 5) = 1 ∧ T u L 4 = 0) ∧
  (u 4 = 10 → T u L 4 = 1 + carry u (L - 5))

private theorem eleven_two_seven_two_grows_nine
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hRoom : 4 ≤ L) (hGrow : carry q L = 1)
    (hPrefix : q 0 = 11 ∧ q 1 = 2 ∧ q 2 = 7 ∧ q 3 = 2) :
    nextColumns q L 3 = 9 := by
  have hLow1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [hPrefix.1]
    rfl
  have hLow2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hPrefix.2.1, hLow1]
    rfl
  have hLow3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hPrefix.2.2.1, hLow2]
    rfl
  have hLow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hPrefix.2.2.2, hLow3]
    rfl
  have hAfter := carry_bounded q L hq.2.2.1 (L - 4) (Nat.sub_le _ _)
  have hT3 := (folded_carry_transition q L 3 (by omega) hq.2.2.2.1).2
  have hI3 : L - 1 - 3 = L - 4 := by omega
  rw [hI3, hPrefix.2.2.2] at hT3
  have hBack3 : carry q (L - 3) = 0 := by omega
  have hT2 := (folded_carry_transition q L 2 (by omega) hq.2.2.2.1).2
  have hI2 : L - 1 - 2 = L - 3 := by omega
  rw [hI2, hPrefix.2.2.1, hBack3] at hT2
  have hBack2 : carry q (L - 2) = 0 := by omega
  have hBalance := next_column_overflow_interior q L 3
    (by decide) (by omega) hq.2.2.2.1 hGrow
  have hIndex : L - 3 + 1 = L - 2 := by omega
  rw [hIndex] at hBalance
  change nextColumns q L 3 + 10 * (carry q 4 + carry q (L - 2)) =
    q 3 + q 2 + carry q 3 + carry q (L - 3) at hBalance
  have hThree := hPrefix.2.2.2
  have hTwo := hPrefix.2.2.1
  omega

theorem fifteen_nine_following_ports
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hRoom : 5 ≤ L)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hContinuation : FifteenContinuation u L)
    (hNine : u 3 = 9) (hUpper : u 4 ≤ 10) :
    NineFollowing u L := by
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hNineRow : carry (T u L) 4 = 0 ∧ carry u (L - 4) = 1 ∧
      Q u L 3 = 2 + 2 * carry (T u L) (L - 4) +
        carry (R u L) (L - 4) := by
    rcases hContinuation.2.2.1 with hA | hB | hC | hD
    · exact ⟨hA.2.1, hA.2.2.1, hA.2.2.2.2.2⟩
    · have hx := hB.1
      omega
    · have hx := hC.1
      omega
    · have hx := hD.1
      omega
  have hi : 4 < L := by omega
  have hIndex : L - 1 - 4 = L - 5 := by omega
  have hUAfter := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hTAfter := carry_bounded (T u L) L hT.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hRAfter := carry_bounded (R u L) L hR.2.2.1 (L - 5) (Nat.sub_le _ _)
  have hUt := (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hTt := (folded_carry_transition (T u L) L 4 hi hT.2.2.2.1).2
  have hRt := (folded_carry_transition (R u L) L 4 hi hR.2.2.2.1).2
  rw [hIndex, hNineRow.2.1] at hUt
  rw [hIndex] at hTt hRt
  have hUe := folded_emission_no_overflow u L 4 hi hu.2.2.2.1 hcU
  have hTe := folded_emission_no_overflow (T u L) L 4 hi hT.2.2.2.1 hcT
  change T u L 4 = (u 4 + carry u 4) % 10 +
    (u 4 + carry u (L - 1 - 4)) % 10 at hUe
  change R u L 4 = (T u L 4 + carry (T u L) 4) % 10 +
    (T u L 4 + carry (T u L) (L - 1 - 4)) % 10 at hTe
  rw [hIndex, hContinuation.1] at hUe
  rw [hIndex, hNineRow.1, Nat.add_zero] at hTe
  have hULower : 9 ≤ u 4 := by omega
  have hLinearU : T u L 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) := by omega
  have hTSmall : T u L 4 ≤ 2 := by omega
  have hTBack : carry (T u L) (L - 4) = 0 := by omega
  have hLinearT : R u L 4 = 2 * T u L 4 + carry (T u L) (L - 5) := by omega
  have hRSmall : R u L 4 ≤ 5 := by omega
  have hRBack : carry (R u L) (L - 4) = 0 := by omega
  have hQTwo : Q u L 3 = 2 := by
    have hQ := hNineRow.2.2
    omega
  have hULow5 : carry u 5 = 1 := by
    change (u 4 + carry u 4) / 10 = 1
    rw [hContinuation.1]
    omega
  have hTLow5 : carry (T u L) 5 = 0 := by
    change (T u L 4 + carry (T u L) 4) / 10 = 0
    rw [hNineRow.1]
    omega
  have hRLow5 : carry (R u L) 5 = 0 := by
    change (R u L 4 + carry (R u L) 4) / 10 = 0
    rw [hContinuation.2.1]
    omega
  refine ⟨hTBack, hRBack, hQTwo, hULow5, hTLow5, hRLow5,
    hTSmall, hLinearT, hRSmall, ?_, ?_⟩
  · intro hFourNine
    exact ⟨by omega, by omega⟩
  · intro hFourTen
    omega


theorem global_not_nine_fifteen_nine_following
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_ten_zero_back t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  rcases hHistory with ⟨hp, hL, hWidth, hMap, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hPhysical := fifteen_nine_following_ports
    u L hu (by omega) hcU hcT hOld.1.1.1.1 hNine (hOld.1.2.1 hNine).2
  refine ⟨hPhysical, ?_⟩
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hQ2 : Q u L 2 = 7 := by
    rcases hPrefix with ⟨_, _, _, _, _, _, _, hEither⟩
    rcases hEither with hA | hB
    · exact hA.2.2.2.1
    · have hx := hB.1
      omega
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  rcases hK3 with ⟨_, _, hg, hgrow, _, hfull, _⟩
  have hAdmG :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) g W hg
  have hG2 : columnSum g W 2 = 7 :=
    (hQMap 2 (by omega)).symm.trans hQ2
  have hG3 : columnSum g W 3 = 2 :=
    (hQMap 3 (by omega)).symm.trans hPhysical.2.2.1
  have hEmit := eleven_two_seven_two_grows_nine
    (columnSum g W) W hAdmG (by omega) hgrow ⟨hEleven, hTwo, hG2, hG3⟩
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hIncoming := hfull.previous.original.entry.incoming_columns 3 (by omega)
  exact hIncoming.symm.trans hEmit


#print axioms fifteen_nine_following_ports
#print axioms global_not_nine_fifteen_nine_following

/-! Additive SAME incoming predecessor restrictions for U3nine. Existing scalar and ray consumers are reused with their exact domains; no new classifier or global seed. -/

/-- SAME incoming predecessor for the retained U3=9 arm.
Both U4=9 predecessor phases and all unassigned following bits are retained. -/
def NineIncoming (p : Nat → Nat) (N : Nat) : Prop :=
  (p 0 = 10 ∧
    (p 1 = 6 + 9 * backCarry p N 1 ∧ carry p 2 = backCarry p N 1) ∧
    (p 2 = 9 + 9 * backCarry p N 2 ∧ carry p 3 = backCarry p N 2)) ∧
  (p 3 = 9 * backCarry p N 3 ∧ carry p 4 = backCarry p N 3) ∧
  (p 3 = 0 ∨ p 3 = 9) ∧
  (p 3 = 9 → p 2 = 18) ∧
  (nextColumns p N 4 = 9 →
    p 4 = 9 + 9 * backCarry p N 4 ∧ carry p 5 = backCarry p N 4 ∧
    (p 4 = 9 → p 3 = 0 ∧ backCarry p N 5 = 0) ∧
    (p 4 = 9 ∨ p 4 = 18)) ∧
  (nextColumns p N 4 = 10 →
    p 3 = 0 ∧ carry p 4 = 0 ∧ p 4 = 9 ∧ carry p 5 = 0 ∧
    backCarry p N 4 = 1 ∧ backCarry p N 5 = 1 ∧
    backCarry (nextColumns p N) (N + 1) 5 = 0)

theorem physical_one_seven_fifteen_nine_incoming
    (p : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hRoom : 6 ≤ N)
    (hGrow : carry p N = 1)
    (hPrefix : nextColumns p N 0 = 1 ∧ nextColumns p N 1 = 7 ∧
      nextColumns p N 2 = 15 ∧ nextColumns p N 3 = 9) :
    NineIncoming p N := by
  have hEarlier := physical_one_seven_fifteen_small_fourth_ports
    p N hp (by omega) hGrow ⟨hPrefix.1, hPrefix.2.1, hPrefix.2.2.1⟩
  have hThird := hEarlier.2.1 hPrefix.2.2.2
  have hP3 := hThird.1.1
  have hLow4 := hThird.1.2
  have hGrowth4 := next_column_overflow_interior p N 4
    (by decide) (by omega) hp.2.2.2.1 hGrow
  have hIndex4 : N - 4 + 1 = N - 3 := by omega
  rw [hIndex4] at hGrowth4
  change nextColumns p N 4 + 10 * (carry p 5 + backCarry p N 3) =
    p 4 + p 3 + carry p 4 + backCarry p N 4 at hGrowth4
  rw [hP3, hLow4] at hGrowth4
  have hBalance4 : p 4 + backCarry p N 4 =
      nextColumns p N 4 + 10 * carry p 5 := by omega
  have hBack3Bit := carry_bounded p N hp.2.2.1 (N - 3) (Nat.sub_le _ _)
  have hBack4Bit := carry_bounded p N hp.2.2.1 (N - 4) (Nat.sub_le _ _)
  have hBack5Bit := carry_bounded p N hp.2.2.1 (N - 5) (Nat.sub_le _ _)
  change backCarry p N 3 ≤ 1 at hBack3Bit
  change backCarry p N 4 ≤ 1 at hBack4Bit
  change backCarry p N 5 ≤ 1 at hBack5Bit
  refine ⟨hEarlier.1, hThird.1, hThird.2.1, hThird.2.2.1, ?_, ?_⟩
  · intro hNine
    have hBack4 := (folded_carry_transition p N 4 (by omega) hp.2.2.2.1).2
    have hIndexBack4 : N - 1 - 4 = N - 5 := by omega
    rw [hIndexBack4] at hBack4
    change backCarry p N 4 = (p 4 + backCarry p N 5) / 10 at hBack4
    have hFourth := incoming_offset_nine (p 4) (backCarry p N 5)
      (backCarry p N 4) (carry p 5) (hp.2.2.1 4 (by omega))
      hBack5Bit hBack4 (by omega)
    refine ⟨hFourth.1, hFourth.2, ?_, ?_⟩
    · intro hP4Nine
      have hBack4Zero : backCarry p N 4 = 0 := by
        have hMatched := hFourth.1
        omega
      have hLow5Zero : carry p 5 = 0 := hFourth.2.trans hBack4Zero
      have hLow5 := (folded_carry_transition p N 4 (by omega) hp.2.2.2.1).1
      change carry p 5 = (p 4 + carry p 4) / 10 at hLow5
      rw [hP4Nine, hLow4] at hLow5
      have hBack3Zero : backCarry p N 3 = 0 := by omega
      have hP3Zero : p 3 = 0 := by omega
      have hBack5Zero : backCarry p N 5 = 0 := by omega
      exact ⟨hP3Zero, hBack5Zero⟩
    · have hMatched := hFourth.1
      omega
  · intro hTen
    have hGrowing : 11 + 10 * carry p 5 =
        p 4 + 1 + backCarry p N 4 := by omega
    have hColumn := column_equation p 4
    change output p 4 + 10 * carry p 5 = p 4 + carry p 4 at hColumn
    rw [hLow4] at hColumn
    have hBackColumn := back_column_equation p N 4 hp.2.2.2.1 (by omega)
    have hBackOutput : backOutput p N 4 ≤ 9 := output_bounded p (N - 1 - 4)
    obtain ⟨hPreviousBackZero, hP4Nine, hLow5Zero, hBack4One, hBack5One⟩ :=
      P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar
        (p 4) (backCarry p N 4) (backCarry p N 5) (carry p 5)
        (backCarry p N 3) (output p 4)
        (hp.2.2.1 4 (by omega)) hBack4Bit hBack5Bit
        (by omega) (by omega) hGrowing hColumn (output_bounded p 4)
    have hP3Zero : p 3 = 0 := by omega
    have hLow4Zero : carry p 4 = 0 := hLow4.trans hPreviousBackZero
    have hNext : Admissible (N + 1) (nextColumns p N) := by
      simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using
        NormalizationBridge.admissible_next p N hp
    have hNextBit := carry_bounded (nextColumns p N) (N + 1)
      hNext.2.2.1 ((N + 1) - 5) (Nat.sub_le _ _)
    change backCarry (nextColumns p N) (N + 1) 5 ≤ 1 at hNextBit
    have hNextBackZero : backCarry (nextColumns p N) (N + 1) 5 = 0 := by
      by_cases hZero : backCarry (nextColumns p N) (N + 1) 5 = 0
      · exact hZero
      · have hOne : backCarry (nextColumns p N) (N + 1) 5 = 1 := by omega
        exact False.elim
          (P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
            p (nextColumns p N) N 5 hp hNext (by decide) (by omega) hGrow
            (fun _ _ => rfl) hP4Nine hBack4One hLow5Zero hOne)
    exact ⟨hP3Zero, hLow4Zero, hP4Nine, hLow5Zero, hBack4One, hBack5One,
      hNextBackZero⟩

theorem canonical_one_seven_fifteen_nine_incoming
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) (hL : 7 ≤ L)
    (hPrefix : columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) :
    ∃ (p : Nat → Nat) (N : Nat),
      Canonical n p N ∧ carry (columnSum p N) N = 1 ∧ N + 1 = L ∧
      (∀ i, i < L → nextColumns (columnSum p N) N i = columnSum d L i) ∧
      NineIncoming (columnSum p N) N := by
  obtain ⟨p, N, hp, hGrow, hWidth, hMap⟩ :=
    canonical_outer_one_predecessor n d L hn hd hPrefix.1
  let q := columnSum p N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible n p N hp
  have hNextPrefix : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 7 ∧
      nextColumns q N 2 = 15 ∧ nextColumns q N 3 = 9 :=
    ⟨(hMap 0 (by omega)).trans hPrefix.1,
     (hMap 1 (by omega)).trans hPrefix.2.1,
     (hMap 2 (by omega)).trans hPrefix.2.2.1,
     (hMap 3 (by omega)).trans hPrefix.2.2.2⟩
  have hPhysical := physical_one_seven_fifteen_nine_incoming
    q N hq (by omega) hGrow hNextPrefix
  exact ⟨p, N, hp, hGrow, hWidth, hMap, hPhysical⟩

theorem global_not_nine_fifteen_nine_incoming
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        (((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_following t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  have hFollowing := (hOld.2 hNine).1
  rcases hFollowing with
    ⟨_, _, _, _, _, _, _, _, _, hNineFollowing, _⟩
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hTime := hCommon.1
  have hClock : t - 7 + 1 = t - 6 := by omega
  have hStep : step (orbit 196 (t - 7)) = orbit 196 (t - 6) := by
    change orbit 196 (t - 7 + 1) = orbit 196 (t - 6)
    rw [hClock]
  have hCan : Canonical (step (orbit 196 (t - 7))) p L := by
    rw [hStep]
    exact hp
  obtain ⟨a, N, ha, hGrow, hWidth, hMap, hPorts⟩ :=
    canonical_one_seven_fifteen_nine_incoming
      (orbit 196 (t - 7)) p L (orbit_positive 196 (by decide) (t - 7))
      hCan (by omega) ⟨hPrefix.1, hPrefix.2.1, hFifteen, hNine⟩
  refine ⟨a, N, ha, hGrow, hWidth, hMap, hPorts, ?_, ?_⟩
  · intro hNine4
    have hBackFive := (hNineFollowing hNine4).1
    change backCarry u L 5 = 1 at hBackFive
    have hBackSix := carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le _ _)
    change backCarry u L 6 ≤ 1 at hBackSix
    have hBackColumn := back_column_equation u L 5 hu.2.2.2.1 (by omega)
    change 9 ≤ u 5
    omega
  · intro hTen4
    have hOutputTen : nextColumns (columnSum a N) N 4 = 10 :=
      (hMap 4 (by omega)).trans hTen4
    have hTenPorts := hPorts.2.2.2.2.2 hOutputTen
    rcases hTenPorts with ⟨_, _, _, _, _, _, hBackPhysical⟩
    have hCarry := carry_congr_upto (nextColumns (columnSum a N) N) u L
      hMap (L - 5) (Nat.sub_le _ _)
    change carry (nextColumns (columnSum a N) N) (N + 1 - 5) = 0 at hBackPhysical
    rw [hWidth] at hBackPhysical
    have hBackFive : backCarry u L 5 = 0 := hCarry.symm.trans hBackPhysical
    refine ⟨hBackFive, ?_⟩
    have hBackColumn := back_column_equation u L 5 hu.2.2.2.1 (by omega)
    have hBackOutput : backOutput u L 5 ≤ 9 := output_bounded u (L - 1 - 5)
    change u 5 ≤ 9
    omega

#print axioms physical_one_seven_fifteen_nine_incoming
#print axioms canonical_one_seven_fifteen_nine_incoming
#print axioms global_not_nine_fifteen_nine_incoming

/-! Uniform finite first-exit reduction for the SAME U15nine incoming history. Both zero/nine matched exit phases remain. This is a necessary reduction, not a branch contradiction or a new global seed. -/

/-- The two SAME incoming matched phases alternate while the output stays nine. -/
def ZeroNineIncomingAt (p : Nat → Nat) (N k : Nat) : Prop :=
  (p (k - 1) = 9 * backCarry p N (k - 1) ∨
    p (k - 1) = 9 + 9 * backCarry p N (k - 1)) ∧
  carry p k = backCarry p N (k - 1)

/-- A finite first exit, with both incoming phases and unassigned after-bits retained. -/
def UniformNineIncomingExit (p u : Nat → Nat) (N : Nat) : Prop :=
  ∃ j, 4 ≤ j ∧ j + 1 < N ∧ 10 ≤ u j ∧ u j ≤ 18 ∧
    carry u j = 1 ∧ backCarry u (N + 1) j = 1 ∧
    ZeroNineIncomingAt p N j ∧
    (∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u (N + 1) k = 1 ∧
      ZeroNineIncomingAt p N k) ∧
    (p (j - 1) = 9 * backCarry p N (j - 1) →
      p (j - 1) = 0 ∧ u j = 10 ∧ carry p j = 0 ∧
      p j = 9 ∧ carry p (j + 1) = 0 ∧
      backCarry p N j = 1 ∧ backCarry p N (j + 1) = 1 ∧
      backCarry u (N + 1) (j + 1) = 0) ∧
    (p (j - 1) = 9 + 9 * backCarry p N (j - 1) →
      p j = (u j - 9) + 9 * backCarry p N j ∧
      carry p (j + 1) = backCarry p N j)

private theorem nine_zero_nine_incoming_step
    (p u : Nat → Nat) (N k : Nat)
    (hp : Admissible N p) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hk0 : 0 < k) (hk : k < N)
    (hMatched : ZeroNineIncomingAt p N k) (hNine : u k = 9) :
    ZeroNineIncomingAt p N (k + 1) := by
  obtain ⟨hPrevious, hLow⟩ := hMatched
  have hGrowth := next_column_overflow_interior p N k hk0 hk hp.2.2.2.1 hGrow
  have hIndex : N - k + 1 = N - (k - 1) := by omega
  rw [hIndex] at hGrowth
  change nextColumns p N k + 10 * (carry p (k + 1) + backCarry p N (k - 1)) =
    p k + p (k - 1) + carry p k + backCarry p N k at hGrowth
  rw [hMap k (by omega), hNine, hLow] at hGrowth
  have hBack := (folded_carry_transition p N k hk hp.2.2.2.1).2
  have hBackIndex : N - 1 - k = N - (k + 1) := by omega
  rw [hBackIndex] at hBack
  change backCarry p N k = (p k + backCarry p N (k + 1)) / 10 at hBack
  have hNextBit := carry_bounded p N hp.2.2.1 (N - (k + 1)) (Nat.sub_le _ _)
  change backCarry p N (k + 1) ≤ 1 at hNextBit
  change (p k = 9 * backCarry p N k ∨
      p k = 9 + 9 * backCarry p N k) ∧ carry p (k + 1) = backCarry p N k
  rcases hPrevious with hZero | hOffsetNine
  · have hBalance : p k + backCarry p N k = 9 + 10 * carry p (k + 1) := by omega
    have hNext := incoming_offset_nine (p k) (backCarry p N (k + 1))
      (backCarry p N k) (carry p (k + 1)) (hp.2.2.1 k hk)
      hNextBit hBack hBalance
    exact ⟨Or.inr hNext.1, hNext.2⟩
  · have hBalance : p k + backCarry p N k = 10 * carry p (k + 1) := by omega
    have hNext := incoming_offset_zero (p k) (backCarry p N (k + 1))
      (backCarry p N k) (carry p (k + 1)) (hp.2.2.1 k hk)
      hNextBit hBack hBalance
    exact ⟨Or.inl hNext.1, hNext.2⟩

theorem nine_incoming_uniform_first_exit
    (p u : Nat → Nat) (N : Nat)
    (hp : Admissible N p) (hu : Admissible (N + 1) u)
    (hRoom : 6 ≤ N) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hUOne : u 1 = 7) (hLow : carry u 4 = 1)
    (hBack : backCarry u (N + 1) 4 = 1)
    (hInitial : ZeroNineIncomingAt p N 4) :
    UniformNineIncomingExit p u N := by
  classical
  have hEnd : u (N - 1) = 7 := by
    have hs := hu.2.2.2.1 1 (by omega)
    have hi : N + 1 - 1 - 1 = N - 1 := by omega
    rw [hi, hUOne] at hs
    exact hs.symm
  have hExists : ∃ j, 4 ≤ j ∧ j < N ∧ u j ≠ 9 :=
    ⟨N - 1, by omega, by omega, by omega⟩
  have hLeast : ∀ b, (4 ≤ b ∧ b < N ∧ u b ≠ 9) →
      ∃ j, (4 ≤ j ∧ j < N ∧ u j ≠ 9) ∧
        ∀ k, k < j → ¬ (4 ≤ k ∧ k < N ∧ u k ≠ 9) := by
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hEarlier : ∃ k, k < b ∧ (4 ≤ k ∧ k < N ∧ u k ≠ 9)
      · obtain ⟨k, hkb, hk⟩ := hEarlier
        exact ih k hkb hk
      · refine ⟨b, hb, ?_⟩
        intro k hkb hk
        exact hEarlier ⟨k, hkb, hk⟩
  obtain ⟨b, hb⟩ := hExists
  obtain ⟨j, hj, hMinimal⟩ := hLeast b hb
  have hPrefix : ∀ k, 4 ≤ k → k < j → u k = 9 := by
    intro k hk hkj
    apply Classical.byContradiction
    intro hNot
    exact hMinimal k hkj ⟨hk, by omega, hNot⟩
  have hInlets : ∀ k, 4 ≤ k → k ≤ j → ZeroNineIncomingAt p N k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkj
      by_cases hFour : k = 4
      · subst k
        exact hInitial
      · have hPrevious := ih (k - 1) (by omega) (by omega) (by omega)
        have hNine := hPrefix (k - 1) (by omega) (by omega)
        have hStep := nine_zero_nine_incoming_step p u N (k - 1) hp hGrow hMap
          (by omega) (by omega) hPrevious hNine
        have hIndex : k - 1 + 1 = k := by omega
        simpa only [hIndex] using hStep
  have hPorts : ∀ k, 4 ≤ k → k ≤ j →
      carry u k = 1 ∧ backCarry u (N + 1) k = 1 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkj
      by_cases hFour : k = 4
      · subst k
        exact ⟨hLow, hBack⟩
      · have hPrevious := ih (k - 1) (by omega) (by omega) (by omega)
        have hNine := hPrefix (k - 1) (by omega) (by omega)
        have hIndex : k - 1 + 1 = k := by omega
        have hLower : carry u (k - 1 + 1) = 1 := by
          simp only [carry, hNine, hPrevious.1]
        have hRef := back_column_equation u (N + 1) (k - 1)
          hu.2.2.2.1 (by omega)
        rw [hIndex, hNine, hPrevious.2] at hRef
        have hBit := carry_bounded u (N + 1) hu.2.2.1 ((N + 1) - k) (Nat.sub_le _ _)
        change backCarry u (N + 1) k ≤ 1 at hBit
        have hReflected : backCarry u (N + 1) k = 1 := by omega
        exact ⟨by simpa only [hIndex] using hLower, hReflected⟩
  have hAt := hInlets j hj.1 (Nat.le_refl j)
  have hAtPorts := hPorts j hj.1 (Nat.le_refl j)
  have hBackColumn := back_column_equation u (N + 1) j hu.2.2.2.1 (by omega)
  rw [hAtPorts.2] at hBackColumn
  have hAfterBit := carry_bounded u (N + 1) hu.2.2.1 ((N + 1) - (j + 1)) (Nat.sub_le _ _)
  change backCarry u (N + 1) (j + 1) ≤ 1 at hAfterBit
  have hNotNine := hj.2.2
  have hLower : 10 ≤ u j := by omega
  have hUpper := hu.2.2.1 j (by omega)
  have hNextRoom : j + 1 < N := by
    apply Classical.byContradiction
    intro hNot
    have hLast : j = N - 1 := by omega
    have hValue := hLower
    rw [hLast, hEnd] at hValue
    omega
  refine ⟨j, hj.1, hNextRoom, hLower, hUpper, hAtPorts.1, hAtPorts.2, hAt, ?_, ?_, ?_⟩
  · intro k hk hkj
    have hpj := hPorts k hk (by omega)
    exact ⟨hPrefix k hk hkj, hpj.1, hpj.2, hInlets k hk (by omega)⟩
  · intro hZeroBase
    have hPreviousIndex : j - 1 + 1 = j := by omega
    have hBound :=
      P196.Direct196Nongrowth.OlderHighAdjacentBounds.growing_next_bound_of_matched_previous
        p u N (j - 1) 0 hp hGrow
        (by simpa only [hPreviousIndex] using hMap j (by omega))
        (by omega) (by omega)
    change u (j - 1 + 1) + backCarry p N (j - 1) ≤ 10 at hBound
    rw [hPreviousIndex] at hBound
    have hTen : u j = 10 := by omega
    have hPreviousBackZero : backCarry p N (j - 1) = 0 := by omega
    have hPreviousZero : p (j - 1) = 0 := by omega
    have hLowZero : carry p j = 0 := hAt.2.trans hPreviousBackZero
    have hGrowing := next_column_overflow_interior p N j (by omega) hj.2.1 hp.2.2.2.1 hGrow
    have hIndex : N - j + 1 = N - (j - 1) := by omega
    rw [hIndex] at hGrowing
    change nextColumns p N j + 10 * (carry p (j + 1) + backCarry p N (j - 1)) =
      p j + p (j - 1) + carry p j + backCarry p N j at hGrowing
    rw [hMap j (by omega), hTen, hPreviousZero, hLowZero, hPreviousBackZero] at hGrowing
    have hScalarGrowth : 11 + 10 * carry p (j + 1) =
        p j + 1 + backCarry p N j := by omega
    have hColumn := column_equation p j
    have hRef := back_column_equation p N j hp.2.2.2.1 hj.2.1
    have hRefOut : backOutput p N j ≤ 9 := output_bounded p (N - 1 - j)
    have hBit := carry_bounded p N hp.2.2.1 (N - j) (Nat.sub_le _ _)
    have hNextBit := carry_bounded p N hp.2.2.1 (N - (j + 1)) (Nat.sub_le _ _)
    obtain ⟨_, hNine, hLowNext, hBackAt, hBackNext⟩ :=
      P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar.one_eleven_scalar
        (p j) (backCarry p N j) (backCarry p N (j + 1)) (carry p (j + 1))
        (carry p j) (output p j) (hp.2.2.1 j hj.2.1) hBit hNextBit
        (by omega) (by omega) hScalarGrowth hColumn (output_bounded p j)
    have hOutputBack : backCarry u (N + 1) (j + 1) = 0 := by
      by_cases hZero : backCarry u (N + 1) (j + 1) = 0
      · exact hZero
      · have hOne : backCarry u (N + 1) (j + 1) = 1 := by omega
        exact False.elim
          (P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible
            p u N (j + 1) hp hu (by omega) hNextRoom hGrow
            (fun r hr => hMap r (by omega))
            hNine hBackAt hLowNext hOne)
    exact ⟨hPreviousZero, hTen, hLowZero, hNine, hLowNext, hBackAt, hBackNext, hOutputBack⟩
  · intro hNineBase
    by_cases hEighteen : u j = 18
    · have hGrowing := next_column_overflow_interior p N j (by omega) hj.2.1 hp.2.2.2.1 hGrow
      have hIndex : N - j + 1 = N - (j - 1) := by omega
      rw [hIndex] at hGrowing
      change nextColumns p N j + 10 * (carry p (j + 1) + backCarry p N (j - 1)) =
        p j + p (j - 1) + carry p j + backCarry p N j at hGrowing
      rw [hMap j (by omega), hEighteen, hNineBase, hAt.2] at hGrowing
      have hBalance : p j + backCarry p N j = 9 + 10 * carry p (j + 1) := by omega
      have hRef := (folded_carry_transition p N j hj.2.1 hp.2.2.2.1).2
      have hIndexNext : N - 1 - j = N - (j + 1) := by omega
      rw [hIndexNext] at hRef
      change backCarry p N j = (p j + backCarry p N (j + 1)) / 10 at hRef
      have hNextBit := carry_bounded p N hp.2.2.1 (N - (j + 1)) (Nat.sub_le _ _)
      have hMatched := incoming_offset_nine (p j) (backCarry p N (j + 1))
        (backCarry p N j) (carry p (j + 1)) (hp.2.2.1 j hj.2.1)
        hNextBit hRef hBalance
      simpa only [hEighteen] using hMatched
    · have hOutput : nextColumns p N j = 9 + (u j - 9) := by
        have hm := hMap j (by omega)
        omega
      exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        p N j 9 (u j - 9) (backCarry p N (j - 1)) hp ⟨by omega, hj.2.1⟩ hGrow
        hNineBase hAt.2 rfl hOutput ⟨by omega, by omega⟩

theorem global_not_nine_fifteen_nine_uniform_exit
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 → columnSum p L 2 = 15 →
        ((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_incoming t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  let u := columnSum p L
  change u 3 = 9 at hNine
  have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1
  have hBackU : backCarry u L 4 = 1 := by
    rcases hContinuation.2.2.1 with hNineCase | hTenCase | hElevenCase | hFourteenCase
    · exact hNineCase.2.2.1
    · have hx := hTenCase.1
      omega
    · have hx := hElevenCase.1
      omega
    · have hx := hFourteenCase.1
      omega
  obtain ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, _, _⟩ := hOld.2 hNine
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have huL : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL
  let q := columnSum a N
  have hq : Admissible N q :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 7)) a N ha
  have hMapped : ∀ i, i < N + 1 → nextColumns q N i = u i := by
    intro i hi
    exact hMap i (by omega)
  have hInitial : ZeroNineIncomingAt q N 4 := by
    change (q 3 = 9 * backCarry q N 3 ∨ q 3 = 9 + 9 * backCarry q N 3) ∧
      carry q 4 = backCarry q N 3
    exact ⟨Or.inl hIncoming.2.1.1, hIncoming.2.1.2⟩
  have hBack : backCarry u (N + 1) 4 = 1 := by simpa only [hWidth] using hBackU
  have hUniform := nine_incoming_uniform_first_exit
    q u N hq hu (by omega) hGrow hMapped hPrefix.2.1 hContinuation.1 hBack hInitial
  exact ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, hUniform⟩

#print axioms nine_incoming_uniform_first_exit
#print axioms global_not_nine_fifteen_nine_uniform_exit

/-! SAME-history uniform G/E restriction at the first exit. The initial j=4/5 boundaries and both incoming matched phases are retained. No branch contradiction or universal selected seed is claimed. -/

/-- The already-retained first-exit body, now named at its SAME chosen index. -/
def UniformNineIncomingExitAt (p u : Nat → Nat) (N j : Nat) : Prop :=
  4 ≤ j ∧ j + 1 < N ∧ 10 ≤ u j ∧ u j ≤ 18 ∧
    carry u j = 1 ∧ backCarry u (N + 1) j = 1 ∧
    ZeroNineIncomingAt p N j ∧
    (∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u (N + 1) k = 1 ∧
      ZeroNineIncomingAt p N k) ∧
    (p (j - 1) = 9 * backCarry p N (j - 1) →
      p (j - 1) = 0 ∧ u j = 10 ∧ carry p j = 0 ∧
      p j = 9 ∧ carry p (j + 1) = 0 ∧
      backCarry p N j = 1 ∧ backCarry p N (j + 1) = 1 ∧
      backCarry u (N + 1) (j + 1) = 0) ∧
    (p (j - 1) = 9 + 9 * backCarry p N (j - 1) →
      p j = (u j - 9) + 9 * backCarry p N j ∧
      carry p (j + 1) = backCarry p N j)

/-- Exact three-nongrowing ports before the first exit. Following reflected
bits remain free; each small output is correlated with those SAME bits. -/
def NineZeroStripAt (u : Nat → Nat) (L k : Nat) : Prop :=
  T u L k = 0 ∧ carry (T u L) k = 0 ∧ carry (R u L) k = 0 ∧
  R u L k = backCarry (T u L) L (k + 1) ∧
  backCarry (T u L) L k = 0 ∧ backCarry (R u L) L k = 0 ∧
  Q u L k = 2 * backCarry (T u L) L (k + 1) +
    backCarry (R u L) L (k + 1) ∧
  Q u L k ≤ 3 ∧
  carry (T u L) (k + 1) = 0 ∧ carry (R u L) (k + 1) = 0 ∧
  carry (Q u L) (k + 1) = 0 ∧ backCarry (Q u L) L k = 0

/-- A necessary G/E restriction at an arbitrary exit beyond the initial two
boundary indices. Both individual exit bits and all incoming phases remain. -/
def GuardedNineZeroExit (u : Nat → Nat) (L j : Nat) : Prop :=
  (∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k) ∧
  Q u L (j - 2) = 0 ∧
  Q u L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j ∧
  carry (Q u L) (j - 1) = 0 ∧ carry (Q u L) j = 0 ∧
  backCarry (Q u L) L (j - 2) = 0 ∧ backCarry (Q u L) L (j - 1) = 0 ∧
  nextColumns (Q u L) L (j - 1) =
    2 * backCarry (T u L) L j + backCarry (R u L) L j ∧
  backCarry (T u L) L j + backCarry (R u L) L j ≤ 1 ∧
  nextColumns (Q u L) L (j - 1) ≤ 2 ∧
  carry (nextColumns (Q u L) L) j = 0 ∧
  backCarry (nextColumns (Q u L) L) (L + 1) (j - 1) = 0

private theorem nine_zero_strip_step
    (u : Nat → Nat) (L k : Nat)
    (hu : Admissible L u) (hk : k < L)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hNine : u k = 9) (hULow : carry u k = 1)
    (hUBack : backCarry u L k = 1)
    (hTLow : carry (T u L) k = 0) (hRLow : carry (R u L) k = 0) :
    NineZeroStripAt u L k := by
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hQ : Admissible L (Q u L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R u L) L hR
  have hIndex : L - 1 - k = L - (k + 1) := by omega
  have hUBit := carry_bounded u L hu.2.2.1 (L - (k + 1)) (Nat.sub_le _ _)
  change backCarry u L (k + 1) ≤ 1 at hUBit
  have hUEquation := back_column_equation u L k hu.2.2.2.1 hk
  rw [hNine, hUBack] at hUEquation
  have hUAfter : backCarry u L (k + 1) = 1 := by omega
  have hUEmission := folded_emission_no_overflow u L k hk hu.2.2.2.1 hcU
  rw [hIndex] at hUEmission
  change T u L k = (u k + carry u k) % 10 +
    (u k + backCarry u L (k + 1)) % 10 at hUEmission
  have hTZero : T u L k = 0 := by
    rw [hNine, hULow, hUAfter] at hUEmission
    exact hUEmission
  have hTBit := carry_bounded (T u L) L hT.2.2.1
    (L - (k + 1)) (Nat.sub_le _ _)
  change backCarry (T u L) L (k + 1) ≤ 1 at hTBit
  have hTEquation := back_column_equation (T u L) L k hT.2.2.2.1 hk
  rw [hTZero] at hTEquation
  have hTBack : backCarry (T u L) L k = 0 := by omega
  have hTEmission := folded_emission_no_overflow (T u L) L k hk hT.2.2.2.1 hcT
  rw [hIndex] at hTEmission
  change R u L k = (T u L k + carry (T u L) k) % 10 +
    (T u L k + backCarry (T u L) L (k + 1)) % 10 at hTEmission
  rw [hTZero, hTLow] at hTEmission
  have hRValue : R u L k = backCarry (T u L) L (k + 1) := by omega
  have hRBit := carry_bounded (R u L) L hR.2.2.1
    (L - (k + 1)) (Nat.sub_le _ _)
  change backCarry (R u L) L (k + 1) ≤ 1 at hRBit
  have hREquation := back_column_equation (R u L) L k hR.2.2.2.1 hk
  have hRBack : backCarry (R u L) L k = 0 := by omega
  have hREmission := folded_emission_no_overflow (R u L) L k hk hR.2.2.2.1 hcR
  rw [hIndex] at hREmission
  change Q u L k = (R u L k + carry (R u L) k) % 10 +
    (R u L k + backCarry (R u L) L (k + 1)) % 10 at hREmission
  rw [hRLow] at hREmission
  have hQValue : Q u L k = 2 * backCarry (T u L) L (k + 1) +
      backCarry (R u L) L (k + 1) := by omega
  have hQSmall : Q u L k ≤ 3 := by omega
  have hQLowBit := carry_bounded (Q u L) L hQ.2.2.1 k (by omega)
  have hQBit := carry_bounded (Q u L) L hQ.2.2.1
    (L - (k + 1)) (Nat.sub_le _ _)
  change backCarry (Q u L) L (k + 1) ≤ 1 at hQBit
  have hQEquation := back_column_equation (Q u L) L k hQ.2.2.2.1 hk
  have hQBack : backCarry (Q u L) L k = 0 := by omega
  have hTLowNext : carry (T u L) (k + 1) = 0 := by
    change (T u L k + carry (T u L) k) / 10 = 0
    rw [hTZero, hTLow]
    rfl
  have hRLowNext : carry (R u L) (k + 1) = 0 := by
    change (R u L k + carry (R u L) k) / 10 = 0
    rw [hRLow]
    omega
  have hQLowNext : carry (Q u L) (k + 1) = 0 := by
    change (Q u L k + carry (Q u L) k) / 10 = 0
    omega
  exact ⟨hTZero, hTLow, hRLow, hRValue, hTBack, hRBack, hQValue,
    hQSmall, hTLowNext, hRLowNext, hQLowNext, hQBack⟩

theorem nine_zero_strip_before_exit
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hTLow : carry (T u L) 4 = 0) (hRLow : carry (R u L) 4 = 0)
    (hRoom : j < L)
    (hStrip : ∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u L k = 1) :
    ∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hFour hk
    have hLower : carry (T u L) k = 0 ∧ carry (R u L) k = 0 := by
      by_cases hFirst : k = 4
      · simpa only [hFirst] using And.intro hTLow hRLow
      · have hPrevious := ih (k - 1) (by omega) (by omega) (by omega)
        rcases hPrevious with ⟨_, _, _, _, _, _, _, _, hTNext, hRNext, _, _⟩
        have hIndex : k - 1 + 1 = k := by omega
        simpa only [hIndex] using And.intro hTNext hRNext
    obtain ⟨hNine, hULow, hUBack⟩ := hStrip k hFour hk
    exact nine_zero_strip_step u L k hu (by omega) hcU hcT hcR
      hNine hULow hUBack hLower.1 hLower.2


theorem nine_zero_exit_guarded_ports
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0) (hcT : carry (T u L) L = 0)
    (hcR : carry (R u L) L = 0)
    (hTLow : carry (T u L) 4 = 0) (hRLow : carry (R u L) 4 = 0)
    (hRoom : 6 ≤ j ∧ j < L)
    (hStrip : ∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u L k = 1)
    (hQGrow : carry (Q u L) L = 1)
    (hEGuard : nextColumns (Q u L) L (j - 1) ≠ 3) :
    GuardedNineZeroExit u L j := by
  have hAll := nine_zero_strip_before_exit u L j hu hcU hcT hcR
    hTLow hRLow hRoom.2 hStrip
  have hPrevious := hAll (j - 1) (by omega) (by omega)
  have hBefore := hAll (j - 2) (by omega) (by omega)
  rcases hPrevious with ⟨_, _, _, _, hTBack, hRBack, hQPrevious,
    _, _, _, hQLow, hQBackPrevious⟩
  rcases hBefore with ⟨_, _, _, _, _, _, hQBefore, _, _, _,
    hQLowPrevious, hQBackBefore⟩
  have hIndex1 : j - 1 + 1 = j := by omega
  have hIndex2 : j - 2 + 1 = j - 1 := by omega
  rw [hIndex1] at hQPrevious hQLow
  rw [hIndex2] at hQBefore hQLowPrevious
  have hQZero : Q u L (j - 2) = 0 := by
    rw [hTBack, hRBack] at hQBefore
    exact hQBefore
  have hT : Admissible L (T u L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hQ : Admissible L (Q u L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R u L) L hR
  have hTBit := carry_bounded (T u L) L hT.2.2.1 (L - j) (Nat.sub_le _ _)
  have hRBit := carry_bounded (R u L) L hR.2.2.1 (L - j) (Nat.sub_le _ _)
  change backCarry (T u L) L j ≤ 1 at hTBit
  change backCarry (R u L) L j ≤ 1 at hRBit
  have hGrowth := next_column_overflow_interior (Q u L) L (j - 1)
    (by omega) (by omega) hQ.2.2.2.1 hQGrow
  have hBeforeIndex : j - 1 - 1 = j - 2 := by omega
  have hBackIndex : L - (j - 1) + 1 = L - (j - 2) := by omega
  rw [hIndex1, hBeforeIndex, hBackIndex] at hGrowth
  change nextColumns (Q u L) L (j - 1) +
      10 * (carry (Q u L) j + backCarry (Q u L) L (j - 2)) =
    Q u L (j - 1) + Q u L (j - 2) +
      carry (Q u L) (j - 1) + backCarry (Q u L) L (j - 1) at hGrowth
  have hEValue : nextColumns (Q u L) L (j - 1) =
      2 * backCarry (T u L) L j + backCarry (R u L) L j := by omega
  have hNotBoth : backCarry (T u L) L j + backCarry (R u L) L j ≤ 1 := by
    apply Classical.byContradiction
    intro hBad
    have hThree : nextColumns (Q u L) L (j - 1) = 3 := by omega
    exact hEGuard hThree
  have hESmall : nextColumns (Q u L) L (j - 1) ≤ 2 := by omega
  have hE : Admissible (L + 1) (nextColumns (Q u L) L) := by
    simpa only [nextWidth, hQGrow, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q u L) L hQ
  have hELowBit := carry_bounded (nextColumns (Q u L) L) (L + 1)
    hE.2.2.1 (j - 1) (by omega)
  have hELow : carry (nextColumns (Q u L) L) j = 0 := by
    rw [← hIndex1]
    change (nextColumns (Q u L) L (j - 1) +
      carry (nextColumns (Q u L) L) (j - 1)) / 10 = 0
    omega
  have hEBit := carry_bounded (nextColumns (Q u L) L) (L + 1)
    hE.2.2.1 (L + 1 - j) (Nat.sub_le _ _)
  have hEEquation := back_column_equation (nextColumns (Q u L) L) (L + 1)
    (j - 1) hE.2.2.2.1 (by omega)
  rw [hIndex1] at hEEquation
  change backCarry (nextColumns (Q u L) L) (L + 1) j ≤ 1 at hEBit
  have hEBack : backCarry (nextColumns (Q u L) L) (L + 1) (j - 1) = 0 := by omega
  exact ⟨hAll, hQZero, hQPrevious, hQLowPrevious, hQLow, hQBackBefore,
    hQBackPrevious, hEValue, hNotBoth, hESmall, hELow, hEBack⟩


theorem global_not_nine_fifteen_nine_guarded_exit
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_uniform_exit t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  let u := columnSum p L
  change u 3 = 9 at hNine
  have hContinuation : FifteenContinuation u L := hOld.1.1.1.1.1.1.1
  have hTLow : carry (T u L) 4 = 0 := by
    rcases hContinuation.2.2.1 with hNineCase | hTenCase | hElevenCase | hFourteenCase
    · exact hNineCase.2.1
    · have hx := hTenCase.1
      omega
    · have hx := hElevenCase.1
      omega
    · have hx := hFourteenCase.1
      omega
  obtain ⟨a, N, ha, hGrow, hWidth, hMap, hIncoming, hUniform⟩ := hOld.2 hNine
  obtain ⟨j, hExit⟩ := hUniform
  refine ⟨a, N, j, ha, hGrow, hWidth, hMap, hIncoming, hExit, ?_⟩
  intro hSix
  rcases hExit with ⟨_, hRoom, _, _, _, _, _, hStrip, _, _⟩
  rcases hHistory with ⟨hp, hL, hPairWidth, hPairMap, _, _, _, _⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hStripU : ∀ k, 4 ≤ k → k < j →
      u k = 9 ∧ carry u k = 1 ∧ backCarry u L k = 1 := by
    intro k hFour hk
    obtain ⟨hValue, hLow, hBack, _⟩ := hStrip k hFour hk
    exact ⟨hValue, hLow, by simpa only [hWidth] using hBack⟩
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hPairMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  rcases hK3 with ⟨_, _, _, hgrow, _, hfull, _⟩
  have hGrowGL : carry (columnSum g W) L = 1 := by
    simpa only [hWL] using hgrow
  have hQGrow : carry (Q u L) L = 1 :=
    (carry_congr_upto (Q u L) (columnSum g W) L hQMap L (Nat.le_refl L)).trans hGrowGL
  have hNextL : nextColumns (Q u L) L (j - 1) =
      nextColumns (columnSum g W) L (j - 1) := by
    simp only [nextColumns, hQGrow, hGrowGL, Nat.one_ne_zero, if_false,
      columnSum, reflected]
    rw [extended_congr_upto (Q u L) (columnSum g W) L hQMap (j - 1),
      extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - (j - 1))]
  have hNextG : nextColumns (Q u L) L (j - 1) =
      nextColumns (columnSum g W) W (j - 1) := by
    simpa only [hWL] using hNextL
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hEMap : nextColumns (Q u L) L (j - 1) = columnSum e ell (j - 1) :=
    hNextG.trans (hfull.previous.original.entry.incoming_columns (j - 1) (by omega))
  have hEGuard : nextColumns (Q u L) L (j - 1) ≠ 3 := by
    intro hThree
    have hProfile := hfull.previous.original.entry.full.profiled.three (by rfl) (j - 1) (by omega)
    exact hProfile.2.2.1 (hEMap.symm.trans hThree)
  have hGuarded := nine_zero_exit_guarded_ports
    u L j hu hcU hcT hcR hTLow hContinuation.2.1
    ⟨hSix, by omega⟩ hStripU hQGrow hEGuard
  refine ⟨hGuarded, ?_⟩
  have hEValue := hGuarded.2.2.2.2.2.2.2.1
  exact hEMap.symm.trans hEValue


#print axioms nine_zero_strip_before_exit
#print axioms nine_zero_exit_guarded_ports
#print axioms global_not_nine_fifteen_nine_guarded_exit

/-! Preserve the same finite first exit and append its uniform upper bound after the two initial boundary indices. -/

theorem global_not_nine_fifteen_nine_guarded_exit_upper
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_guarded_exit t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩ := hOld.2 hNine
  refine ⟨a, N, j, ha, hGrow, hWidth, hMap, hIncoming, hExit, ?_⟩
  intro hSix
  have hOldGuard := hGuarded hSix
  have hPorts := hOldGuard.1
  rcases hPorts with ⟨_, _, _, _, _, _, _, _, hBackSum, _, _, _⟩
  let u := columnSum p L
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hHistory.1
  have hRoom := hExit.2.1
  have hLow : carry u j = 1 := hExit.2.2.2.2.1
  change backCarry (nextColumns u L) L j +
    backCarry (nextColumns (nextColumns u L) L) L j ≤ 1 at hBackSum
  have hUpper :=
    P196.Direct196Nongrowth.TwoNongrowingHighExitBound.two_nongrowing_low_one_small_back_sum
      u L j hu (by omega) hcU hcT hLow hBackSum
  exact ⟨hOldGuard, hUpper⟩

#print axioms global_not_nine_fifteen_nine_guarded_exit_upper


/-! Uniform incoming phase parity at the same finite first exit. Both parity complements and all following reflected phases remain explicit. SOURCE_ONLY_UNCOMPILED. -/

def UniformNineIncomingParity (p u : Nat → Nat) (N j : Nat) : Prop :=
  (∀ k, 4 ≤ k → k ≤ j →
    p (k - 1) = 9 * (k % 2) + 9 * backCarry p N (k - 1)) ∧
  ((j % 2 = 0 ∧
      p (j - 1) = 0 ∧ u j = 10 ∧ carry p j = 0 ∧
      p j = 9 ∧ carry p (j + 1) = 0 ∧
      backCarry p N j = 1 ∧ backCarry p N (j + 1) = 1 ∧
      backCarry u (N + 1) (j + 1) = 0) ∨
    (j % 2 = 1 ∧
      p j = (u j - 9) + 9 * backCarry p N j ∧
      carry p (j + 1) = backCarry p N j))

theorem uniform_nine_incoming_exit_parity
    (p u : Nat → Nat) (N j : Nat)
    (hp : Admissible N p) (hGrow : carry p N = 1)
    (hMap : ∀ i, i < N + 1 → nextColumns p N i = u i)
    (hInitial : p 3 = 9 * backCarry p N 3)
    (hExit : UniformNineIncomingExitAt p u N j) :
    UniformNineIncomingParity p u N j := by
  rcases hExit with ⟨hFour, hRoom, _, _, _, _, hAt, hStrip, hZero, hNine⟩
  have hMatched : ∀ k, 4 ≤ k → k ≤ j → ZeroNineIncomingAt p N k := by
    intro k hk hkj
    by_cases hEnd : k = j
    · subst k
      exact hAt
    · exact (hStrip k hk (by omega)).2.2.2
  have hPhase : ∀ k, 4 ≤ k → k ≤ j →
      p (k - 1) = 9 * (k % 2) + 9 * backCarry p N (k - 1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk hkj
      by_cases hStart : k = 4
      · subst k
        omega
      · have hPrevious := ih (k - 1) (by omega) (by omega) (by omega)
        have hBefore := hMatched (k - 1) (by omega) (by omega)
        have hCurrent := hMatched k hk hkj
        have hNineAt := (hStrip (k - 1) (by omega) (by omega)).1
        have hPreviousIndex : k - 1 - 1 = k - 2 := by omega
        have hNextIndex : k - 1 + 1 = k := by omega
        have hBackIndex : N - (k - 1) + 1 = N - (k - 2) := by omega
        rw [hPreviousIndex] at hPrevious
        have hBeforeLow : carry p (k - 1) = backCarry p N (k - 2) := by
          simpa only [hPreviousIndex] using hBefore.2
        have hGrowth := next_column_overflow_interior p N (k - 1)
          (by omega) (by omega) hp.2.2.2.1 hGrow
        rw [hPreviousIndex, hNextIndex, hBackIndex] at hGrowth
        change nextColumns p N (k - 1) +
            10 * (carry p k + backCarry p N (k - 2)) =
          p (k - 1) + p (k - 2) + carry p (k - 1) +
            backCarry p N (k - 1) at hGrowth
        rw [hMap (k - 1) (by omega), hNineAt, hBeforeLow, hCurrent.2] at hGrowth
        have hParity : k % 2 + (k - 1) % 2 = 1 := by omega
        omega
  have hAtPhase := hPhase j hFour (Nat.le_refl j)
  refine ⟨hPhase, ?_⟩
  by_cases hEven : j % 2 = 0
  · have hPreviousZero : p (j - 1) = 9 * backCarry p N (j - 1) := by omega
    exact Or.inl ⟨hEven, hZero hPreviousZero⟩
  · have hOdd : j % 2 = 1 := by omega
    have hPreviousNine : p (j - 1) = 9 + 9 * backCarry p N (j - 1) := by omega
    exact Or.inr ⟨hOdd, hNine hPreviousNine⟩

#print axioms uniform_nine_incoming_exit_parity

theorem global_not_nine_fifteen_nine_exit_parity
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_guarded_exit_upper t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hWhole⟩ := hOld.2 hNine
  rcases hWhole with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  have haAdm : Admissible N (columnSum a N) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 7)) a N ha
  have hInitial : columnSum a N 3 = 9 * backCarry (columnSum a N) N 3 :=
    hIncoming.2.1.1
  have hParity := uniform_nine_incoming_exit_parity
    (columnSum a N) (columnSum p L) N j haAdm hGrow hMap hInitial hExit
  exact ⟨a, N, j, ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩, hParity⟩

#print axioms global_not_nine_fifteen_nine_exit_parity


/-! Preserve the SAME first exit and append its even-phase small return, using only the original three E guards. -/

theorem global_not_nine_fifteen_nine_even_exit_small_return
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_exit_parity t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hBefore, hParity⟩ := hOld.2 hNine
  refine ⟨a, N, j, ⟨hBefore, hParity⟩, ?_⟩
  intro hSix hEven
  rcases hBefore with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  let u := columnSum p L
  have hTenPorts : u j = 10 ∧ backCarry u L (j + 1) = 0 := by
    rcases hParity.2 with hEvenCase | hOddCase
    · rcases hEvenCase.2 with ⟨_, hTen, _, _, _, _, _, hUBack⟩
      exact ⟨hTen, by simpa only [hWidth] using hUBack⟩
    · have hOdd := hOddCase.1
      omega
  have hExitRoom := hExit.2.1
  have hULow : carry u j = 1 := hExit.2.2.2.2.1
  have hGuard := (hGuarded hSix).1.1
  rcases hGuard with ⟨hAll, _, hQPrevious, _, hQLow, _, hQPreviousBack,
    _, _, _, _, _⟩
  have hPrevious := hAll (j - 1) (by omega) (by omega)
  rcases hPrevious with ⟨_, _, _, _, _, _, _, _, hTLow, hRLow, _, _⟩
  have hPreviousIndex : j - 1 + 1 = j := by omega
  rw [hPreviousIndex] at hTLow hRLow
  rcases hHistory with ⟨hp, hL, hPairWidth, hPairMap, _, _, _, _⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hPairMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  rcases hK3 with ⟨_, _, _, hgrow, _, hfull, _⟩
  have hGrowGL : carry (columnSum g W) L = 1 := by
    simpa only [hWL] using hgrow
  have hQGrow : carry (Q u L) L = 1 :=
    (carry_congr_upto (Q u L) (columnSum g W) L hQMap L (Nat.le_refl L)).trans hGrowGL
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hEMap : ∀ i, i < L + 1 →
      nextColumns (Q u L) L i = columnSum e ell i := by
    intro i hi
    have hNextL : nextColumns (Q u L) L i =
        nextColumns (columnSum g W) L i := by
      simp only [nextColumns, hQGrow, hGrowGL, Nat.one_ne_zero, if_false,
        columnSum, reflected]
      rw [extended_congr_upto (Q u L) (columnSum g W) L hQMap i,
        extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)]
    have hNextG : nextColumns (Q u L) L i =
        nextColumns (columnSum g W) W i := by
      simpa only [hWL] using hNextL
    exact hNextG.trans (hfull.previous.original.entry.incoming_columns i (by omega))
  have hSeven : nextColumns (Q u L) L j = 7 →
      backCarry (nextColumns (Q u L) L) (L + 1) (j + 1) = 0 := by
    intro hValue
    have hActual : columnSum e ell j = 7 :=
      (hEMap j (by omega)).symm.trans hValue
    have hGuard := (hfull.previous.original.entry.full.profiled.three (by rfl) j (by omega)).1
    unfold DoubleLowGuard at hGuard
    rw [hActual] at hGuard
    have hRefZero : carry (columnSum e ell) (ell - 1 - j) = 0 := by omega
    have hCarry := carry_congr_upto (nextColumns (Q u L) L) (columnSum e ell)
      (L + 1) hEMap (L + 1 - (j + 1)) (Nat.sub_le _ _)
    have hIndex : L + 1 - (j + 1) = ell - 1 - j := by omega
    change carry (nextColumns (Q u L) L) (L + 1 - (j + 1)) = 0
    exact hCarry.trans (by simpa only [hIndex] using hRefZero)
  have hNotThirteen : nextColumns (Q u L) L (j + 1) ≠ 13 := by
    intro hValue
    have hProfile := hfull.previous.original.entry.full.profiled.three (by rfl) (j + 1) (by omega)
    exact hProfile.2.2.2.2.1 ((hEMap (j + 1) (by omega)).symm.trans hValue)
  have hNotEighteen : nextColumns (Q u L) L (j + 2) ≠ 18 := by
    intro hValue
    have hProfile := hfull.previous.original.entry.full.profiled.three (by rfl) (j + 2) (by omega)
    exact hProfile.2.2.2.2.2 ((hEMap (j + 2) (by omega)).symm.trans hValue)
  exact P196.Direct196Nongrowth.TenNinePairInterruption.ten_first_exit_small_return
    u L j hu ⟨by omega, by omega⟩ hcU hcT hcR hQGrow hTenPorts.1 hULow
    hTenPorts.2 hTLow hRLow hQLow hQPrevious hQPreviousBack
    hSeven hNotThirteen hNotEighteen

#print axioms global_not_nine_fifteen_nine_even_exit_small_return


/-! Preserve the SAME small return and append its predecessor ports, with strict room derived from the original symmetric prefix. -/

theorem global_not_nine_fifteen_nine_even_exit_incoming_small_return
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_even_exit_small_return t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hBefore, hReturn⟩ := hOld.2 hNine
  refine ⟨a, N, j, ⟨hBefore, hReturn⟩, ?_⟩
  intro hSix hEven
  have hRet := hReturn hSix hEven
  rcases hBefore with ⟨hFirst, hParity⟩
  rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  rcases hParity.2 with hEvenCase | hOddCase
  · rcases hEvenCase.2 with
      ⟨_, hTen, _, hPNine, hPLower, hPBack, hPNextBack, _⟩
    let u := columnSum p L
    have hu : Admissible L u :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hHistory.1
    have hA : Admissible N (columnSum a N) :=
      NormalizationBridge.canonical_admissible (orbit 196 (t - 7)) a N ha
    have hExitRoom := hExit.2.1
    have hU15 : u 2 = 15 := hFifteen
    have hU10 : u j = 10 := hTen
    have hStrict : j + 2 < N := by
      by_cases hLt : j + 2 < N
      · exact hLt
      · have hN : N = j + 2 := by omega
        have hSym := hu.2.2.2.1 j (by omega)
        have hIndex : L - 1 - j = 2 := by omega
        rw [hIndex] at hSym
        omega
    have hMapA : ∀ i, i < N + 1 →
        nextColumns (columnSum a N) N i = u i := by
      intro i hi
      exact hMap i (by omega)
    have hRetN :
        P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn u (N + 1) j := by
      simpa only [hWidth] using hRet
    refine ⟨hStrict, ?_⟩
    exact P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.even_exit_incoming_small_return
      (columnSum a N) u N j hA hGrow hMapA ⟨by omega, hStrict⟩
      hPNine hPLower hPBack hPNextBack hRetN
  · have hOdd := hOddCase.1
    omega
#print axioms global_not_nine_fifteen_nine_even_exit_incoming_small_return


/-! Retain the same even-return witness and export its smaller boundary-corrected residual. -/

theorem global_not_nine_fifteen_nine_even_residual
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_even_exit_incoming_small_return
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hBefore, hIncomingReturn⟩ := hOld.2 hNine
  refine ⟨a, N, j, ⟨hBefore, hIncomingReturn⟩, ?_⟩
  intro hSix hEven
  rcases hBefore with ⟨hPair, hSmallReturn⟩
  have hSmallL := hSmallReturn hSix hEven
  have hIncomingR := hIncomingReturn hSix hEven
  rcases hIncomingR with ⟨hStrict, hIncomingPorts⟩
  rcases hPair with ⟨hFirst, hParity⟩
  rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  rcases hHistory with ⟨hp, hL, _, _, _, _, _, hTail⟩
  let u := columnSum p L
  let q := columnSum a N
  have huL : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL
  have hq : Admissible N q :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 7)) a N ha
  have hPrefix : ThreeZeroPrefix u L :=
    (hTail hEleven hcU hcT hcR).2.1 hTwo
  have hOuter : q 0 = 10 := hIncoming.1.1
  have hOne : u 1 = 7 := hPrefix.2.1
  have hTwoU : u 2 = 15 := hFifteen
  have hThreeU : u 3 = 9 := hNine
  have hMapA : ∀ i, i < N + 1 → nextColumns q N i = u i := by
    intro i hi
    exact hMap i (by omega)
  have hSmallN :
      P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn u (N + 1) j := by
    simpa only [hWidth] using hSmallL
  rcases hExit with ⟨_, hExitRoom, hExitLower, _, _, _, _, hStrip, _, _⟩
  have hBeforeAt (r : Nat) (hRange : j < r ∧ r ≤ j + 2)
      (hDelayed : r = j + 2 → u (j + 1) = 9) :
      ∀ k, 1 < k → k < r → 9 ≤ u k := by
    intro k hk1 hkr
    by_cases h2 : k = 2
    · subst k
      omega
    · by_cases h3 : k = 3
      · subst k
        omega
      · by_cases hkj : k < j
        · have hNineK := (hStrip k (by omega) hkj).1
          exact Nat.le_of_eq hNineK.symm
        · by_cases hj : k = j
          · subst k
            omega
          · have hk : k = j + 1 := by omega
            have hr : r = j + 2 := by omega
            have hNineK := hDelayed hr
            omega
  have hFinish (r : Nat) (hChoice : r = j + 1 ∨ r = j + 2)
      (hrN : r < N) (hSmall : u r ≤ 8) (hULow : carry u r = 1)
      (hUBack : backCarry u (N + 1) r = 0) (hUNext : carry u (r + 1) = 0)
      (hPrevious : q (r - 1) = 9) (hMatch : q r = u r + 10)
      (hQLow : carry q r = 0) (hQBack : backCarry q N r = 1)
      (hQNext : carry q (r + 1) = 1)
      (hBeforeR : ∀ k, 1 < k → k < r → 9 ≤ u k) :
      P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual q u N j r := by
    have hrPositive : 1 < r := by
      rcases hChoice with hFirst | hSecond <;> omega
    have hMid :=
      P196.Direct196Nongrowth.UniformEvenResidual.first_small_return_before_midpoint
        q u N r hq hu ⟨hrPositive, hrN⟩ hOuter hOne hBeforeR hSmall
        ⟨hMatch, hPrevious⟩
    have hResidual :=
      P196.Direct196Nongrowth.UniformEvenResidual.cropped_growing_return
        q u N r hq ⟨by omega, hMid⟩ hGrow hMapA ⟨hMatch, hSmall⟩ hQLow
    exact ⟨hChoice, hSmall, hULow, hUBack, hUNext, hPrevious, hMatch,
      hQLow, hQBack, hQNext, hMid, hResidual⟩
  rcases hParity.2 with hEvenCase | hOddCase
  · rcases hEvenCase.2 with ⟨_, _, _, hPNine, hPLower, _, hPNextBack, _⟩
    rcases hSmallN with ⟨hULowOne, hUBackOne, hNow | hLater⟩
    · rcases hIncomingPorts with hIncomingNow | hIncomingLater
      · refine ⟨j + 1, ?_⟩
        exact hFinish (j + 1) (Or.inl rfl) (by omega)
          hNow.1 hULowOne hUBackOne hNow.2 hPNine hIncomingNow.2.1
          hPLower hPNextBack hIncomingNow.2.2
          (hBeforeAt (j + 1) ⟨by omega, by omega⟩ (by intro hBad; omega))
      · have hNineLater := hIncomingLater.1
        omega
    · rcases hLater with ⟨hNineNext, hULowTwo, hUBackTwo, hSmallTwo, hUNext⟩
      rcases hIncomingPorts with hIncomingNow | hIncomingLater
      · have hSmallOne := hIncomingNow.1
        omega
      · rcases hIncomingLater with
          ⟨_, hPNineNext, hPLowerTwo, hPBackTwo, _, hPMatchTwo, hPLowerThree⟩
        refine ⟨j + 2, ?_⟩
        exact hFinish (j + 2) (Or.inr rfl) hStrict
          hSmallTwo hULowTwo hUBackTwo hUNext hPNineNext hPMatchTwo
          hPLowerTwo hPBackTwo hPLowerThree
          (hBeforeAt (j + 2) ⟨by omega, by omega⟩ (by intro _; exact hNineNext))
  · have hOdd := hOddCase.1
    omega
#print axioms global_not_nine_fifteen_nine_even_residual


/-! Retain the same midpoint residual and exclude its exceptional output-crop terminal carry. -/

theorem global_not_nine_fifteen_nine_even_residual_clock_safe
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        (((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0)))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_even_residual
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hBefore, hResidualReturn⟩ := hOld.2 hNine
  refine ⟨a, N, j, ⟨hBefore, hResidualReturn⟩, ?_⟩
  intro hSix hEven
  obtain ⟨r, hResidual⟩ := hResidualReturn hSix hEven
  refine ⟨r, hResidual, ?_⟩
  intro hEight
  rcases hBefore with ⟨hPairReturn, hIncomingReturn⟩
  rcases hPairReturn with ⟨hPair, hSmallReturn⟩
  rcases hPair with ⟨hFirst, hParity⟩
  rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  let u := columnSum p L
  have hTenPorts : u j = 10 ∧ backCarry u L (j + 1) = 0 := by
    rcases hParity.2 with hEvenCase | hOddCase
    · rcases hEvenCase.2 with ⟨_, hTen, _, _, _, _, _, hUBack⟩
      exact ⟨hTen, by simpa only [hWidth] using hUBack⟩
    · have hOdd := hOddCase.1
      omega
  have hExitRoom := hExit.2.1
  have hULow : carry u j = 1 := hExit.2.2.2.2.1
  have hGuard := (hGuarded hSix).1.1
  rcases hGuard with ⟨hAll, _, hQPrevious, _, hQLow, _, hQPreviousBack,
    _, _, _, _, _⟩
  have hPrevious := hAll (j - 1) (by omega) (by omega)
  rcases hPrevious with ⟨_, _, _, _, _, _, _, _, hTLow, hRLow, _, _⟩
  have hPreviousIndex : j - 1 + 1 = j := by omega
  rw [hPreviousIndex] at hTLow hRLow
  rcases hHistory with ⟨hp, hL, hPairWidth, hPairMap, _, _, _, _⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hp
  have hCT : carry (nextColumns u L) L = 0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L = 0 := hcR
  have hWL : W = L := by
    have hZero : (iterPairs u L 3).1 = L := by
      simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]
    omega
  have hQMap : ∀ i, i < L → Q u L i = columnSum g W i := by
    intro i hi
    have hm := hPairMap i (by omega)
    simpa only [iterPairs, nextWidth, hcU, hCT, hCR, if_true, Q, R, T] using hm
  rcases hK3 with ⟨_, _, _, hgrow, _, hfull, _⟩
  have hGrowGL : carry (columnSum g W) L = 1 := by
    simpa only [hWL] using hgrow
  have hQGrow : carry (Q u L) L = 1 :=
    (carry_congr_upto (Q u L) (columnSum g W) L hQMap L (Nat.le_refl L)).trans hGrowGL
  have hIncomingWidth := hfull.previous.original.entry.incoming_width
  have hEMap : ∀ i, i < L + 1 →
      nextColumns (Q u L) L i = columnSum e ell i := by
    intro i hi
    have hNextL : nextColumns (Q u L) L i =
        nextColumns (columnSum g W) L i := by
      simp only [nextColumns, hQGrow, hGrowGL, Nat.one_ne_zero, if_false,
        columnSum, reflected]
      rw [extended_congr_upto (Q u L) (columnSum g W) L hQMap i,
        extended_congr_upto (Q u L) (columnSum g W) L hQMap (L + 1 - 1 - i)]
    have hNextG : nextColumns (Q u L) L i =
        nextColumns (columnSum g W) W i := by
      simpa only [hWL] using hNextL
    exact hNextG.trans (hfull.previous.original.entry.incoming_columns i (by omega))
  have hSeven : nextColumns (Q u L) L j = 7 →
      backCarry (nextColumns (Q u L) L) (L + 1) (j + 1) = 0 := by
    intro hValue
    have hActual : columnSum e ell j = 7 :=
      (hEMap j (by omega)).symm.trans hValue
    have hGuard := (hfull.previous.original.entry.full.profiled.three (by rfl) j (by omega)).1
    unfold DoubleLowGuard at hGuard
    rw [hActual] at hGuard
    have hRefZero : carry (columnSum e ell) (ell - 1 - j) = 0 := by omega
    have hCarry := carry_congr_upto (nextColumns (Q u L) L) (columnSum e ell)
      (L + 1) hEMap (L + 1 - (j + 1)) (Nat.sub_le _ _)
    have hIndex : L + 1 - (j + 1) = ell - 1 - j := by omega
    change carry (nextColumns (Q u L) L) (L + 1 - (j + 1)) = 0
    exact hCarry.trans (by simpa only [hIndex] using hRefZero)
  have hChoice : r = j + 1 ∨ (r = j + 2 ∧ u (j + 1) = 9) := by
    rcases hResidual.1 with hNow | hLater
    · exact Or.inl hNow
    · refine Or.inr ⟨hLater, ?_⟩
      have hPreviousR := hResidual.2.2.2.2.2.1
      have hPorts := (hIncomingReturn hSix hEven).2
      rcases hPorts with hNow | hDelayed
      · have hMatch := hNow.2.1
        rw [hLater] at hPreviousR
        change columnSum a N (j + 1) = 9 at hPreviousR
        omega
      · exact hDelayed.1
  have hEightU : u r = 8 := hEight
  have hSafe :=
    P196.Direct196Nongrowth.TenSmallReturnClockSafe.ten_small_return_eight_reflection_zero
      u L j r hu ⟨by omega, by omega⟩ hcU hcT hcR hQGrow
      hTenPorts.1 hULow hTenPorts.2 hTLow hRLow hQLow
      hQPrevious hQPreviousBack hSeven hChoice hEightU
  simpa only [hWidth] using hSafe

#print axioms global_not_nine_fifteen_nine_even_residual_clock_safe


/-! Actual corrected residual: first output row is nongrowing, with exact transport retained. SOURCE_ONLY_UNCOMPILED. -/

def CroppedNongrowingOutput (a u : Nat → Nat) (N r : Nat) : Prop :=
  let M := N - 2 * r
  let v := nextColumns (P196.Direct196Nongrowth.UniformEvenResidual.Crop a r) M
  Admissible (M + 1) v ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected
      u v r (M + 1) ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport
      u v (N + 1) r (M + 1) ∧
    carry v (M + 1) = 0 ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected
      (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)

theorem global_not_nine_fifteen_nine_even_residual_nongrowing
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat),
      EarlierHistory t W g p L ∧
      (columnSum g W 0 = 11 →
        carry (columnSum p L) L = 0 →
        carry (T (columnSum p L) L) L = 0 →
        carry (R (columnSum p L) L) L = 0 →
        columnSum g W 1 = 2 →
        columnSum p L 2 = 15 →
        ((((((((((((((((FifteenContinuation (columnSum p L) L ∧
            (columnSum p L 3 = 14 → columnSum p L 4 ≤ 1)) ∧
          columnSum p L 3 ≠ 14 ∧
          (columnSum p L 3 = 9 ∨ columnSum p L 3 = 10 ∨ columnSum p L 3 = 11)) ∧
        (columnSum p L 3 = 9 → 9 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 10) ∧
        (columnSum p L 3 = 10 → columnSum p L 4 ≤ 11) ∧
        (columnSum p L 3 = 11 → 1 ≤ columnSum p L 4 ∧ columnSum p L 4 ≤ 12)) ∧
        (columnSum p L 3 = 10 → carry (columnSum p L) (L - 4) = 0 ∧
          columnSum p L 4 ≤ 9)) ∧
        (columnSum p L 3 = 9 → NineFollowing (columnSum p L) L ∧
          columnSum e ell 3 = 9)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            (columnSum p L 4 = 9 → 9 ≤ columnSum p L 5) ∧
            (columnSum p L 4 = 10 →
              backCarry (columnSum p L) L 5 = 0 ∧ columnSum p L 5 ≤ 9))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExit (columnSum a N) (columnSum p L) N)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              GuardedNineZeroExit (columnSum p L) L j ∧
              columnSum e ell (j - 1) =
                2 * backCarry (T (columnSum p L) L) L j +
                  backCarry (R (columnSum p L) L) L j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j)) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j))))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            (((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0)))) ∧
        (columnSum p L 3 = 9 →
          ∃ (a : Nat → Nat) (N j : Nat),
            ((((((Canonical (orbit 196 (t - 7)) a N ∧
            carry (columnSum a N) N = 1 ∧ N + 1 = L ∧
            (∀ i, i < L →
              nextColumns (columnSum a N) N i = columnSum p L i) ∧
            NineIncoming (columnSum a N) N ∧
            UniformNineIncomingExitAt (columnSum a N) (columnSum p L) N j ∧
            (6 ≤ j →
              (GuardedNineZeroExit (columnSum p L) L j ∧
                columnSum e ell (j - 1) =
                  2 * backCarry (T (columnSum p L) L) L j +
                    backCarry (R (columnSum p L) L) L j) ∧
              columnSum p L j ≤ 16)) ∧
            UniformNineIncomingParity (columnSum a N) (columnSum p L) N j) ∧
            (6 ≤ j → j % 2 = 0 →
              P196.Direct196Nongrowth.TenNinePairInterruption.SmallReturn (columnSum p L) L j)) ∧
            (6 ≤ j → j % 2 = 0 →
              j + 2 < N ∧
              P196.Direct196Nongrowth.EvenExitIncomingSmallReturn.IncomingSmallReturn
                (columnSum a N) (columnSum p L) N j)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r)) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r, P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                (columnSum a N) (columnSum p L) N j r ∧
                (columnSum p L r = 8 →
                  backCarry (columnSum p L) (N + 1) (r + 1) = 0))) ∧
            (6 ≤ j → j % 2 = 0 →
              ∃ r,
                (P196.Direct196Nongrowth.UniformEvenResidual.EvenResidual
                  (columnSum a N) (columnSum p L) N j r ∧
                  (columnSum p L r = 8 →
                    backCarry (columnSum p L) (N + 1) (r + 1) = 0)) ∧
                CroppedNongrowingOutput (columnSum a N) (columnSum p L) N r))) := by
  obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :=
    global_not_nine_fifteen_nine_even_residual_clock_safe
      t ell W d e g hCommon hK3
  refine ⟨hExisting, p, L, hHistory, ?_⟩
  intro hEleven hcU hcT hcR hTwo hFifteen
  have hOld := hBranch hEleven hcU hcT hcR hTwo hFifteen
  refine ⟨hOld, ?_⟩
  intro hNine
  obtain ⟨a, N, j, hBefore, hSafeReturn⟩ := hOld.2 hNine
  refine ⟨a, N, j, ⟨hBefore, hSafeReturn⟩, ?_⟩
  intro hSix hEven
  obtain ⟨r, hResidual, hSafe⟩ := hSafeReturn hSix hEven
  refine ⟨r, ⟨hResidual, hSafe⟩, ?_⟩
  rcases hBefore.1.1.1.1 with
    ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩
  let u := columnSum p L
  have huL : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 6)) p L hHistory.1
  have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL
  have hOriginalNG : carry u (N + 1) = 0 := by
    simpa only [hWidth] using hcU
  rcases hResidual with
    ⟨hChoice, hSmall, hLow, hBack, hNextLow, hPrevious,
      hMatch, hPLow, hPBack, hPNextLow, hMid, hCorrected⟩
  let M := N - 2 * r
  let v := nextColumns
    (P196.Direct196Nongrowth.UniformEvenResidual.Crop (columnSum a N) r) M
  have hTransport :=
    P196.Direct196Nongrowth.UniformEvenResidualOutput.corrected_residual_output_transport
      (columnSum a N) u N r hu hCorrected ⟨hLow, hBack, hSmall⟩
  change Admissible (M + 1) v ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected
      u v r (M + 1) ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport
      u v (N + 1) r (M + 1) at hTransport
  have hOutputs := hTransport.2.2
  have hCarry := hOutputs.1
  rcases hCarry with ⟨hShift, hBackShift, hTerminal, hOne, hZero⟩
  have hSafeDisjunction : u r ≤ 7 ∨ backCarry u (N + 1) (r + 1) = 0 := by
    by_cases hEight : u r = 8
    · exact Or.inr (hSafe hEight)
    · exact Or.inl (by omega)
  have hNG : carry v (M + 1) = 0 := hZero.mpr hSafeDisjunction
  have hNext := hOutputs.2.2.2 hOriginalNG hNG
  change Admissible (M + 1) v ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected
      u v r (M + 1) ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport
      u v (N + 1) r (M + 1) ∧
    carry v (M + 1) = 0 ∧
    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected
      (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)
  exact ⟨hTransport.1, hTransport.2.1, hOutputs, hNG, hNext⟩

#print axioms global_not_nine_fifteen_nine_even_residual_nongrowing

end Direct196Nongrowth.K3NotNineFifteenIncomingLower
