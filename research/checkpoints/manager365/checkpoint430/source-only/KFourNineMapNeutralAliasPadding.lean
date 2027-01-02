import P196.Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
import P196.Direct196Overflow.MaskPopulation
import P196.Agent124ForwardInvariant.A124W3Final

/-!
The exact neutral continuation of the selected finite countertrace.
All cells below use the unchanged original Transition/emit/TerminalLink.
The four-step cycle changes W only and emits paired E/A/B/D zeros.
No search, transition generator, diagnostic replay, or Lean execution occurs.
This source is SOURCE_ONLY_UNCOMPILED and supplies no actual196 membership.
-/
namespace Direct196Nongrowth.KFourNineMapNeutralAliasPadding

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Lychrel196 DecimalMass
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapFirstHighAliasTrap
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion

open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage

set_option autoImplicit false
set_option Elab.async false

/-- The first continuation of completedControl; all three flags stay set. -/
def bridgeOne : NineControl :=
  ⟨⟨1, 0, 1, 2, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 0, 9, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩, ⟨0, 1, 0, -1, true⟩⟩

def bridgeLabels : NineLabels := ⟨1, 9, 9, 9, 9, 9, 7, 15, 10, 1⟩

def settleLabels : NineLabels := ⟨17, 9, 9, 9, 9, 9, 0, 0, 1, 3⟩

def cycleA : NineControl :=
  ⟨⟨1, 0, 0, 8, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨0, 0, 1, -1, true⟩,
    ⟨1, 1, 0, 9, true⟩, ⟨0, 0, 1, -1, true⟩, ⟨1, 1, 1, 0, true⟩,
    ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩, ⟨0, 0, 0, -1, true⟩⟩

def cycleB : NineControl := { cycleA with w := ⟨1, 0, 1, 2, true⟩ }
def cycleC : NineControl := { cycleA with w := ⟨1, 1, 1, 8, true⟩ }
def cycleD : NineControl := { cycleA with w := ⟨1, 1, 0, 0, true⟩ }

def cycleLabelsA : NineLabels := ⟨1, 9, 9, 9, 9, 9, 0, 0, 0, 0⟩
def cycleLabelsB : NineLabels := ⟨17, 9, 9, 9, 9, 9, 0, 0, 0, 0⟩
def cycleLabelsC : NineLabels := ⟨10, 9, 9, 9, 9, 9, 0, 0, 0, 0⟩
def cycleLabelsD : NineLabels := ⟨8, 9, 9, 9, 9, 9, 0, 0, 0, 0⟩

theorem bridge_edges :
    NineBounds bridgeOne ∧
    FlaggedNineCell completedControl ⟨true, true, true⟩
      bridgeLabels bridgeOne ⟨true, true, true⟩ ∧
    FlaggedNineCell bridgeOne ⟨true, true, true⟩
      settleLabels cycleC ⟨true, true, true⟩ := by
  refine ⟨by decide, ?_, ?_⟩
  all_goals
    refine ⟨?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

theorem cycle_bounds :
    NineBounds cycleA ∧ NineBounds cycleB ∧
    NineBounds cycleC ∧ NineBounds cycleD := by
  exact ⟨by decide, by decide, by decide, by decide⟩

theorem four_original_cycle_cells :
    NineCell cycleA cycleLabelsA cycleB ∧
    NineCell cycleB cycleLabelsB cycleC ∧
    NineCell cycleC cycleLabelsC cycleD ∧
    NineCell cycleD cycleLabelsD cycleA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide

/-- Inactive W/V/U/P are retained without extra post-terminal transitions. -/
def cycleTerminal : NineControl :=
  { cycleA with h := ⟨0, 1, 1, -1, true⟩ }

def cycleTerminalLabels : NineLabels := ⟨0, 16, 12, 4, 14, 9, 0, 0, 0, 0⟩

def zeroCenters : LastFour := ⟨0, 0, 0, 0⟩

theorem cycle_even_terminal :
    NineBounds cycleTerminal ∧
    EvenCenterBlock cycleA cycleTerminal cycleTerminalLabels zeroCenters
      ⟨true, true, true⟩ ⟨true, true, true⟩ := by
  refine ⟨by decide, {
    w_end := by decide
    v_end := by decide
    u_end := by decide
    p_end := by decide
    pair_h := by decide
    pair_g := by decide
    pair_e := by decide
    pair_a := by decide
    pair_b := by decide
    h_end := by decide
    g_end := by decide
    e_end := by decide
    a_end := by decide
    b_end := by decide
    d_pair_low := by decide
    d_center_low := by decide
    d_center_even := by decide
    flags := rfl
  }⟩

/-- Phase0=D, phase1=A, phase2=B, phase3=C, aligned with indices7 onward. -/
def phaseControl (q : Nat) : NineControl :=
  if q = 0 then cycleD else if q = 1 then cycleA
  else if q = 2 then cycleB else cycleC

def phaseLabels (q : Nat) : NineLabels :=
  if q = 0 then cycleLabelsD else if q = 1 then cycleLabelsA
  else if q = 2 then cycleLabelsB else cycleLabelsC

private theorem phase_bounds (q : Nat) : NineBounds (phaseControl q) := by
  unfold phaseControl
  split
  · exact cycle_bounds.2.2.2
  · split
    · exact cycle_bounds.1
    · split
      · exact cycle_bounds.2.1
      · exact cycle_bounds.2.2.1

private theorem phase_cell (i : Nat) :
    NineCell (phaseControl (i % 4)) (phaseLabels (i % 4))
      (phaseControl ((i + 1) % 4)) := by
  have modes : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases modes with m | m | m | m
  · have next : (i + 1) % 4 = 1 := by omega
    simpa [phaseControl, phaseLabels, m, next] using four_original_cycle_cells.2.2.2
  · have next : (i + 1) % 4 = 2 := by omega
    simpa [phaseControl, phaseLabels, m, next] using four_original_cycle_cells.1
  · have next : (i + 1) % 4 = 3 := by omega
    simpa [phaseControl, phaseLabels, m, next] using four_original_cycle_cells.2.1
  · have next : (i + 1) % 4 = 0 := by omega
    simpa [phaseControl, phaseLabels, m, next] using four_original_cycle_cells.2.2.1

def walkState (i : Nat) : NineControl :=
  if i = 3 then cutControl savedBits
  else if i = 4 then middleControl
  else if i = 5 then completedControl
  else if i = 6 then bridgeOne
  else phaseControl (i % 4)

def walkLabel (i : Nat) : NineLabels :=
  if i = 3 then firstLabels else if i = 4 then birthLabels
  else if i = 5 then bridgeLabels else if i = 6 then settleLabels
  else phaseLabels (i % 4)

private theorem walk_bounds (i : Nat) : NineBounds (walkState i) := by
  by_cases h3 : i = 3
  · subst i
    exact saved_first_step.2.2.2.1
  by_cases h4 : i = 4
  · subst i
    exact saved_first_step.2.2.2.2.1
  by_cases h5 : i = 5
  · subst i
    exact neutral_birth_step.1
  by_cases h6 : i = 6
  · subst i
    exact bridge_edges.1
  simpa [walkState, h3, h4, h5, h6] using phase_bounds (i % 4)

private theorem walk_cell (i : Nat) (lower : 3 ≤ i) :
    FlaggedNineCell (walkState i) (completedFlags i) (walkLabel i)
      (walkState (i + 1)) (completedFlags (i + 1)) := by
  by_cases h3 : i = 3
  · subst i
    exact saved_first_step.2.2.2.2.2
  by_cases h4 : i = 4
  · subst i
    exact neutral_birth_step.2.1
  by_cases h5 : i = 5
  · subst i
    exact bridge_edges.2.1
  by_cases h6 : i = 6
  · subst i
    exact bridge_edges.2.2
  have room : 7 ≤ i := by omega
  have n3 : i + 1 ≠ 3 := by omega
  have n4 : i + 1 ≠ 4 := by omega
  have n5 : i + 1 ≠ 5 := by omega
  have n6 : i + 1 ≠ 6 := by omega
  have f : completedFlags i = ⟨true, true, true⟩ := by
    simp [completedFlags, show ¬ i ≤ 3 by omega, h4]
  have fn : completedFlags (i + 1) = ⟨true, true, true⟩ := by
    simp [completedFlags, show ¬ i + 1 ≤ 3 by omega, n4]
  have cell : FlaggedNineCell (phaseControl (i % 4)) ⟨true, true, true⟩
      (phaseLabels (i % 4)) (phaseControl ((i + 1) % 4))
      ⟨true, true, true⟩ := ⟨phase_cell i, rfl⟩
  simpa [walkState, walkLabel, h3, h4, h5, h6, n3, n4, n5, n6, f, fn] using cell

def terminalIndex (r : Nat) : Nat := 9 + 4 * r

def paddedStates (r i : Nat) : NineControl :=
  if i ≤ terminalIndex r then walkState i else cycleTerminal

def paddedLabels (r i : Nat) : NineLabels :=
  if i = terminalIndex r then cycleTerminalLabels else walkLabel i

theorem padded_residual_trace (r : Nat) :
    ResidualTrace (terminalIndex r) .even
      (paddedStates r) (paddedLabels r) completedFlags := by
  have room : 9 ≤ terminalIndex r := by unfold terminalIndex; omega
  have atEnd : walkState (terminalIndex r) = cycleA := by
    have m : terminalIndex r % 4 = 1 := by unfold terminalIndex; omega
    simp [walkState, show terminalIndex r ≠ 3 by omega,
      show terminalIndex r ≠ 4 by omega, show terminalIndex r ≠ 5 by omega,
      show terminalIndex r ≠ 6 by omega, m, phaseControl]
  refine {
    room := by omega
    start := ⟨savedBits, saved_first_step.1, ?_⟩
    initial_flags := rfl
    bounded := ?_
    steps := ?_
    terminal := ?_
  }
  · simp [paddedStates, show 3 ≤ terminalIndex r by omega, walkState]
  · intro i lower upper
    by_cases before : i ≤ terminalIndex r
    · simpa [paddedStates, before] using walk_bounds i
    · simpa [paddedStates, before] using cycle_even_terminal.1
  · intro i lower upper
    have before : i ≤ terminalIndex r := by omega
    have after : i + 1 ≤ terminalIndex r := by omega
    have different : i ≠ terminalIndex r := by omega
    simpa [paddedStates, paddedLabels, before, after, different] using walk_cell i lower
  · refine ⟨zeroCenters, ?_⟩
    have f : completedFlags (terminalIndex r) = ⟨true, true, true⟩ := by
      simp [completedFlags, show ¬ terminalIndex r ≤ 3 by omega,
        show terminalIndex r ≠ 4 by omega]
    have fn : completedFlags (terminalIndex r + 2) = ⟨true, true, true⟩ := by
      simp [completedFlags, show ¬ terminalIndex r + 2 ≤ 3 by omega,
        show terminalIndex r + 2 ≠ 4 by omega]
    simpa [paddedStates, paddedLabels, show ¬ terminalIndex r + 1 ≤ terminalIndex r by omega,
      atEnd, f, fn] using cycle_even_terminal.2

theorem padded_all_high (r : Nat) :
    ResidualTrace (terminalIndex r) .even
      (paddedStates r) (paddedLabels r) completedFlags ∧
    completedFlags (terminalIndex r + 2) = ⟨true, true, true⟩ := by
  refine ⟨padded_residual_trace r, ?_⟩
  have room : 9 ≤ terminalIndex r := by unfold terminalIndex; omega
  simp [completedFlags, show ¬ terminalIndex r + 2 ≤ 3 by omega,
    show terminalIndex r + 2 ≠ 4 by omega]

theorem padded_widths (r : Nat) :
    2 * terminalIndex r = 18 + 8 * r ∧
    (2 * terminalIndex r) / 2 = terminalIndex r ∧
    (4 ≤ r → 47 ≤ 2 * terminalIndex r) := by
  unfold terminalIndex
  omega

theorem padded_e_zero_after_six (r i : Nat)
    (lower : 6 ≤ i) (upper : i ≤ terminalIndex r) :
    (paddedLabels r i).e = 0 := by
  by_cases endHere : i = terminalIndex r
  · simp [paddedLabels, endHere, cycleTerminalLabels]
  by_cases six : i = 6
  · subst i
    simp [paddedLabels, endHere, walkLabel, settleLabels]
  have a : i ≠ 3 := by omega
  have b : i ≠ 4 := by omega
  have c : i ≠ 5 := by omega
  have same : (phaseLabels (i % 4)).e = 0 := by
    unfold phaseLabels
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  simpa [paddedLabels, endHere, walkLabel, a, b, c, six] using same

/-- Complete paired E pattern, including the retained original columns0..2. -/
def eCore (i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 2
  else if i = 3 then 5 else if i = 4 then 12 else if i = 5 then 7 else 0

def pairedE (r i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 2
  else (paddedLabels r i).e

private theorem e_core_zero (i : Nat) (lower : 6 ≤ i) : eCore i = 0 := by
  simp [eCore, show i ≠ 0 by omega, show i ≠ 1 by omega,
    show i ≠ 2 by omega, show i ≠ 3 by omega,
    show i ≠ 4 by omega, show i ≠ 5 by omega]

theorem paired_e_exact (r i : Nat) (upper : i ≤ terminalIndex r) :
    pairedE r i = eCore i := by
  have room : 9 ≤ terminalIndex r := by unfold terminalIndex; omega
  by_cases h0 : i = 0
  · subst i
    rfl
  by_cases h1 : i = 1
  · subst i
    rfl
  by_cases h2 : i = 2
  · subst i
    rfl
  by_cases h3 : i = 3
  · subst i
    simp [pairedE, eCore, paddedLabels, show 3 ≠ terminalIndex r by omega,
      walkLabel, firstLabels]
  by_cases h4 : i = 4
  · subst i
    simp [pairedE, eCore, paddedLabels, show 4 ≠ terminalIndex r by omega,
      walkLabel, birthLabels]
  by_cases h5 : i = 5
  · subst i
    simp [pairedE, eCore, paddedLabels, show 5 ≠ terminalIndex r by omega,
      walkLabel, bridgeLabels]
  have lower : 6 ≤ i := by omega
  simpa [pairedE, h0, h1, h2, e_core_zero i lower] using
    padded_e_zero_after_six r i lower upper

private theorem e_core_sum (L : Nat) (room : 6 ≤ L) :
    wordSum eCore L = 30 := by
  have tail : ∀ s, wordSum eCore (6 + s) = 30 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [show 6 + (s + 1) = (6 + s) + 1 by omega, wordSum, ih,
        e_core_zero (6 + s) (by omega)]
      rfl
  simpa only [show 6 + (L - 6) = L by omega] using tail (L - 6)

theorem paired_e_mass (r : Nat) :
    wordSum (pairedE r) (terminalIndex r + 1) = 30 ∧ zeroCenters.e = 0 := by
  have same : wordSum (pairedE r) (terminalIndex r + 1) =
      wordSum eCore (terminalIndex r + 1) :=
    wordSum_congr _ _ _ (fun i hi => paired_e_exact r i (by omega))
  have room : 6 ≤ terminalIndex r + 1 := by unfold terminalIndex; omega
  exact ⟨same.trans (e_core_sum _ room), rfl⟩

/-- The reflected half contributes the same paired mass. The genuine odd
E-center is zero; no paired coefficient is counted twice as a digit sum. -/
theorem canonical_e_core_mass (n clock : Nat) (e : Nat → Nat)
    (room : 5 ≤ n)
    (canonical : Canonical (orbit 196 clock) e (2 * n + 3))
    (paired : ∀ i, i ≤ n → columnSum e (2 * n + 3) i = eCore i)
    (center : columnSum e (2 * n + 3) (n + 1) = 0) :
    digitSum (orbit 196 clock) = 30 := by
  have columns : ∀ i, i < 2 * n + 3 →
      columnSum e (2 * n + 3) i =
        eCore i + reflected eCore (2 * n + 3) i := by
    intro i hi
    by_cases left : i ≤ n
    · have rz : eCore (2 * n + 3 - 1 - i) = 0 :=
        e_core_zero _ (by omega)
      rw [paired i left]
      simp [reflected, rz]
    by_cases atCenter : i = n + 1
    · subst i
      have cz : eCore (n + 1) = 0 := e_core_zero _ (by omega)
      have mirror : 2 * n + 3 - 1 - (n + 1) = n + 1 := by omega
      rw [center]
      simp [reflected, mirror, cz]
    · have reflectedLeft : 2 * n + 3 - 1 - i ≤ n := by omega
      have iz : eCore i = 0 := e_core_zero _ (by omega)
      rw [columnSum_symmetric e (2 * n + 3) i hi,
        paired (2 * n + 3 - 1 - i) reflectedLeft]
      simp [reflected, iz]
  have full := wordSum_congr (columnSum e (2 * n + 3))
    (fun i => eCore i + reflected eCore (2 * n + 3) i) (2 * n + 3) columns
  rw [wordSum_add, wordSum_reflected, e_core_sum (2 * n + 3) (by omega)] at full
  have halves := wordSum_columns e (2 * n + 3)
  have digits := digitSum_value e (2 * n + 3) canonical.2.1
  rw [canonical.2.2.2] at digits
  omega

/-- Reuse of the existing actual196 phase theorem, for this E pattern only. -/
theorem canonical_e_core_impossible (n clock : Nat) (e : Nat → Nat)
    (room : 5 ≤ n)
    (canonical : Canonical (orbit 196 clock) e (2 * n + 3))
    (paired : ∀ i, i ≤ n → columnSum e (2 * n + 3) i = eCore i)
    (center : columnSum e (2 * n + 3) (n + 1) = 0) : False := by
  have mass := canonical_e_core_mass n clock e room canonical paired center
  have phaseEq := P196.Direct196Overflow.Population.orbit_mass_phase clock
  rw [mass] at phaseEq
  by_cases h0 : clock % 6 = 0
  · simp [P196.Direct196Overflow.Population.phase, h0] at phaseEq
  by_cases h1 : clock % 6 = 1
  · simp [P196.Direct196Overflow.Population.phase, h0, h1] at phaseEq
  by_cases h2 : clock % 6 = 2
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2] at phaseEq
  by_cases h3 : clock % 6 = 3
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3] at phaseEq
  by_cases h4 : clock % 6 = 4
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at phaseEq
  simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at phaseEq

/-- Every original16 premise is retained. The result excludes only matching
the complete paired E pattern and its true center; other traces stay open. -/
theorem actual_original16_no_padding_family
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
    (hentry : IncomingEntryProfiledRun t L 4 W d e g) :
    IncomingEntryProfiledRun t L 4 W d e g ∧
    ¬ ∃ r : Nat, L = 2 * terminalIndex r + 3 ∧
      (∀ i, i ≤ terminalIndex r → columnSum e L i = pairedE r i) ∧
      columnSum e L (terminalIndex r + 1) = 0 := by
  refine ⟨hentry, ?_⟩
  intro forbidden
  obtain ⟨r, width, paired, center⟩ := forbidden
  have given := hentry.strong.four rfl
  have canonical := given.full.profiled.run.start
  rw [width] at canonical paired center
  have exactPairs : ∀ i, i ≤ terminalIndex r →
      columnSum e (2 * terminalIndex r + 3) i = eCore i :=
    fun i hi => (paired i hi).trans (paired_e_exact r i hi)
  exact canonical_e_core_impossible (terminalIndex r) (t - 4 + 1) e
    (by unfold terminalIndex; omega) canonical exactPairs center

/-- The already used time100 source argument, with its width47 conclusion
exported explicitly. No finite-prefix membership or provider admission is used. -/
theorem canonical_late_width (clock L : Nat) (d : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) d L) (late : 100 ≤ clock) :
    47 ≤ L := by
  obtain ⟨s, rfl⟩ : ∃ s, clock = 100 + s := ⟨clock - 100, by omega⟩
  have canonical' : Canonical (orbit Agent124.Forward.N100 s) d L := by
    simpa only [LychrelCertificates.orbit_add, Agent124.Forward.orbit196_100]
      using canonical
  obtain ⟨f, hf, _representation⟩ :=
    OverflowCarryNormalization.iterPairs_representation
      Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100 47 s
      Agent124.Forward.canonical100 (fun _ _ => rfl)
  have sameWidth :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique canonical' hf).1
  have lower := Agent124.Forward.iterPairs_width_ge Agent124.Forward.q100 47 s
  omega

theorem actual_previous_late_width
    (t K J : Nat) (v w : Nat → Nat) (time : 110 ≤ t)
    (previous : TwelveSevenSixteenPreviousAt t K v w J) : 47 ≤ J :=
  canonical_late_width (t - 9) J w previous.canonical (by omega)

/-- The original caller and its complete selected tuple are retained. Width47
is attached to that SAME w,J using its existing t-9 canonical field. -/
theorem actual_original16_prefix_to_center_late_width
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
      ∃ (u v w : Nat → Nat) (J : Nat),
        SevenZeroNinePreviousAt t K p u ∧
        ThreeTenPreviousAt t K u v ∧
        columnSum v K 2 = 9 ∧ carry (columnSum v K) 3 = 1 ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum u K) 3) ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset
          (SevenColumnProjection.wordPrefix (columnSum v K) 3) ∧
        TwelveSevenSixteenPreviousAt t K v w J ∧
        NinePrefixToCenterAt L W U K J d e g h p u v w ∧ 47 ≤ J := by
  obtain ⟨sameHeld, u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory, path⟩ :=
    actual_original16_prefix_to_center t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry h p U K history terminal third previous eleven held endOne
  exact ⟨sameHeld, u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory, path,
    actual_previous_late_width t K J v w ht wHistory⟩

end Direct196Nongrowth.KFourNineMapNeutralAliasPadding
