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
end Direct196Nongrowth.K3NotNineFifteenIncomingLower
