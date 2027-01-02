import P196.Direct196Nongrowth.KFourAliasNineResidueCountertrace
import P196.Direct196Nongrowth.KFourNineMapNeutralAliasPadding

/-!
Exact original-history tests of the already selected countertrace.
The three pre-cut cells are deterministic completions of its saved cut;
there is no search or replacement suffix. The paired E mass is104,
whose mod9 residue5 is allowed only at the actual E clock1mod6.
This is not an actual196 realization. The same fixed widths violate
the existing late47 theorem. The old zero-output padding cycle has
different E/A ports at every active selected control.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourAliasCountertraceActualConditions

open DecimalDigits FoldedDecimal DecimalMass Lychrel196
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapFirstHighAliasTrap
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourCompletedControlResidue
open Direct196Nongrowth.KFourCompletedGammaZeroTransfer
open Direct196Nongrowth.KFourFourteenAliasNineTransfer
open Direct196Nongrowth.KFourAliasFourTerminalPorts
open Direct196Nongrowth.KFourAliasNineResidueFreedom
open Direct196Nongrowth.KFourAliasNineResidueCountertrace
open Direct196Nongrowth.KFourNineMapNeutralAliasPadding
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory

set_option autoImplicit false
set_option Elab.async false

def precutOrigin : NineControl :=
  ⟨initial 1, initial 0, initial 0, initial 1, initial 0,
    initial 1, initial 0, initial 0, initial 0⟩

def precutOne : NineControl :=
  ⟨⟨1, 1, 0, 2, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨1, 1, 0, 4, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨1, 1, 1, 1, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨0, 0, 1, -1, true⟩⟩

def precutTwo : NineControl :=
  ⟨⟨1, 0, 0, 7, true⟩, ⟨0, 1, 0, -1, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨1, 0, 1, 1, true⟩,
    ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 2, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩,
    ⟨0, 1, 0, -1, true⟩⟩

/-- These are the unchanged nine initial states, not arbitrary ports. -/
theorem precut_origin_fields :
    precutOrigin.w = initial 1 ∧ precutOrigin.v = initial 0 ∧
    precutOrigin.u = initial 0 ∧ precutOrigin.p = initial 1 ∧
    precutOrigin.h = initial 0 ∧ precutOrigin.g = initial 1 ∧
    precutOrigin.e = initial 0 ∧ precutOrigin.a = initial 0 ∧
    precutOrigin.b = initial 0 := by
  decide

/-- The saved cut has an exact original-cell path from the genuine origin.
This supplies finite pre-cut equations only, not canonical orbit membership. -/
theorem counter_pre_cut_cells :
    FlaggedNineCell precutOrigin ⟨false, false, false⟩
      ⟨12, 3, 7, 14, 5, 10, 1, 2, 4, 9⟩
      precutOne ⟨false, false, false⟩ ∧
    FlaggedNineCell precutOne ⟨false, false, false⟩
      ⟨7, 10, 0, 0, 5, 11, 3, 6, 12, 4⟩
      precutTwo ⟨false, false, true⟩ ∧
    FlaggedNineCell precutTwo ⟨false, false, true⟩
      ⟨2, 9, 9, 18, 9, 9, 2, 4, 9, 9⟩
      (counterStates 3) (counterFlags 3) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, by decide⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

/-- Complete left half of the E row for the selected odd-W terminal:
E has even width28, so index13 is a pair, not a true E center. -/
def counterECore (i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 2
  else if i ≤ 12 then (counterLabels i).e else if i = 13 then 10 else 0

theorem counter_e_core_zero (i : Nat) (outside : 14 ≤ i) :
    counterECore i = 0 := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  have h12 : ¬ i ≤ 12 := by omega
  have h13 : i ≠ 13 := by omega
  simp [counterECore, h0, h1, h2, h12, h13]

theorem counter_e_core_mass :
    wordSum counterECore 28 = 104 ∧ 104 % 3 = 2 ∧ 104 % 9 = 5 := by
  decide

/-- Conditional canonical mass calculation for this SAME complete E pattern. -/
theorem canonical_counter_e_mass (clock : Nat) (e : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) e 28)
    (paired : ∀ i, i < 14 → columnSum e 28 i = counterECore i) :
    digitSum (orbit 196 clock) = 104 := by
  have columns : ∀ i, i < 28 →
      columnSum e 28 i = counterECore i + reflected counterECore 28 i := by
    intro i hi
    by_cases left : i < 14
    · have rz : counterECore (28 - 1 - i) = 0 :=
        counter_e_core_zero _ (by omega)
      rw [paired i left]
      simp [reflected, rz]
    · have reflectedLeft : 28 - 1 - i < 14 := by omega
      have iz : counterECore i = 0 := counter_e_core_zero _ (by omega)
      rw [columnSum_symmetric e 28 i hi, paired (28 - 1 - i) reflectedLeft]
      simp [reflected, iz]
  have full := wordSum_congr (columnSum e 28)
    (fun i => counterECore i + reflected counterECore 28 i) 28 columns
  rw [wordSum_add, wordSum_reflected, counter_e_core_mass.1] at full
  have halves := wordSum_columns e 28
  have digits := digitSum_value e 28 canonical.2.1
  rw [canonical.2.2.2] at digits
  omega

theorem canonical_counter_e_phase (clock : Nat) (e : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) e 28)
    (paired : ∀ i, i < 14 → columnSum e 28 i = counterECore i) :
    digitSum (orbit 196 clock) = 104 ∧ clock % 6 = 1 := by
  have mass := canonical_counter_e_mass clock e canonical paired
  have phaseEq := P196.Direct196Overflow.Population.orbit_mass_phase clock
  rw [mass] at phaseEq
  by_cases h0 : clock % 6 = 0
  · simp [P196.Direct196Overflow.Population.phase, h0] at phaseEq
  by_cases h1 : clock % 6 = 1
  · exact ⟨mass, h1⟩
  by_cases h2 : clock % 6 = 2
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2] at phaseEq
  by_cases h3 : clock % 6 = 3
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3] at phaseEq
  by_cases h4 : clock % 6 = 4
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at phaseEq
  simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at phaseEq

/-- The comparison specifies only the already fixed countertrace pattern.
Its first three E coefficients are supplied by the original caller below. -/
structure CounterEPatternAt (L : Nat) (e : Nat → Nat) : Prop where
  width : L = 28
  interior : ∀ i, 3 ≤ i → i ≤ 12 → columnSum e L i = (counterLabels i).e
  extra_pair : columnSum e L 13 = 10

theorem actual_counter_e_restriction
(t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (W : Nat) (e g : Nat → Nat)
    (hzero : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hcarry : carry (columnSum g W) W = 1)
    (hlater : ∀ u, t - 4 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0)
    (hentry : IncomingEntryProfiledRun t L 4 W d e g)
    (h p : Nat → Nat) (U K : Nat)
    (history : LargeSecondHistoryAt t L W e g h U)
    (terminal : LargeSecondTerminalAt (columnSum e L)
      (nextColumns (columnSum e L) L)
      (nextColumns (nextColumns (columnSum e L) L) L)
      (columnSum d L) L)
    (third : LargeSecondThirdAt L W U d e g h)
    (previous : LargeSecondEarlierAt t U h p K)
    (eleven : columnSum g W 1 = 11)
    (held : IncomingElevenTwelveHistoryAt t L W U K d e g h p)
    (endOne : carry (columnSum p K) K = 1) :
    IncomingElevenTwelveHistoryAt t L W U K d e g h p ∧
      (CounterEPatternAt L e →
        digitSum (orbit 196 (t - 4 + 1)) = 104 ∧
        (t - 4 + 1) % 6 = 1 ∧ t % 6 = 4) := by
  refine ⟨held, ?_⟩
  intro matching
  have original := held.original.original.original
  obtain ⟨_roomW, _roomL, _hNine, _gNine, eTwo, _gBackTwo, _gBackThree⟩ :=
    original.growing endOne
  have eOne : columnSum e L 1 = 3 := by
    rcases history.correlated with ten | elevenCase
    · have wrong := ten.1
      omega
    · exact elevenCase.2.2
  have eZero := terminal.heads.1
  have canonical := (hentry.strong.four rfl).full.profiled.run.start
  have width := matching.width
  have interior := matching.interior
  have extra := matching.extra_pair
  rw [width] at canonical eZero eOne eTwo interior extra
  have paired : ∀ i, i < 14 → columnSum e 28 i = counterECore i := by
    intro i hi
    by_cases h0 : i = 0
    · subst i
      simpa [counterECore] using eZero
    by_cases h1 : i = 1
    · subst i
      simpa [counterECore] using eOne
    by_cases h2 : i = 2
    · subst i
      simpa [counterECore] using eTwo
    by_cases within : i ≤ 12
    · have same := interior i (by omega) within
      simpa [counterECore, h0, h1, h2, within] using same
    · have last : i = 13 := by omega
      subst i
      simpa [counterECore] using extra
  have result := canonical_counter_e_phase (t - 4 + 1) e canonical paired
  refine ⟨result.1, result.2, ?_⟩
  have timeShift : t - 4 + 1 + 3 = t := by omega
  omega

/-- Exact SAME predecessor-clock rejection; no replacement canonical row. -/
theorem counter_previous_width_incompatible
    (t K J : Nat) (v w : Nat → Nat) (time : 110 ≤ t)
    (previous : TwelveSevenSixteenPreviousAt t K v w J)
    (matching : J = 25) : False := by
  have bound := actual_previous_late_width t K J v w time previous
  omega

theorem padding_cycle_ea_ports (q : Nat) :
    (phaseControl q).e.low = 0 ∧ (phaseControl q).e.high = 0 ∧
    (phaseControl q).a.low = 0 ∧ (phaseControl q).a.high = 0 := by
  by_cases h0 : q = 0
  · simp [phaseControl, h0, cycleD, cycleA]
  by_cases h1 : q = 1
  · simp [phaseControl, h0, h1, cycleA]
  by_cases h2 : q = 2
  · simp [phaseControl, h0, h1, h2, cycleB, cycleA]
  simp [phaseControl, h0, h1, h2, cycleC, cycleA]

theorem counter_active_ea_port (i : Nat) (lower : 3 ≤ i) (upper : i ≤ 14) :
    (counterStates i).e.low = 1 ∨ (counterStates i).e.high = 1 ∨
      (counterStates i).a.low = 1 ∨ (counterStates i).a.high = 1 := by
  have positions : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The existing four-cycle cannot be inserted at any selected active control
by identifying ports. This does not rule out an unprovided different padding. -/
theorem counter_padding_ports_differ (i q : Nat)
    (lower : 3 ≤ i) (upper : i ≤ 14) :
    counterStates i ≠ phaseControl q := by
  intro same
  have active := counter_active_ea_port i lower upper
  have zeros := padding_cycle_ea_ports q
  rw [same] at active
  omega

end Direct196Nongrowth.KFourAliasCountertraceActualConditions
