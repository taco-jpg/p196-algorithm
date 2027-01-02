import P196.Direct196Nongrowth.KFourNineMapNeutralAliasPadding

/-!
Exact affine identities of the unchanged OriginalCell and TerminalLink.
Both ordinary/reflected carries and the growing-row delay are retained.
The folded boundary terms cancel; the resulting modulo3 law is the
existing decimal mass transfer, not a new zero-mass exclusion.
SOURCE_ONLY_UNCOMPILED. No transition generation, search, or native run.
-/
namespace Direct196Nongrowth.KFourNineMapAffineMassTransfer

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourNineMapActualPrefix
open Direct196Nongrowth.KFourNineMapResidualRelation
open Direct196Nongrowth.KFourNineMapNeutralAliasPadding

open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourNineMapFirstHighAliasTrap
open Direct196Nongrowth.KFourNineMapNeutralAliasCompletion
open Direct196Nongrowth.KFourIncomingLargeSecond
open Direct196Nongrowth.KFourIncomingElevenTwelveHistory
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.KFourIncomingLargeSecondEarlier
open Direct196Nongrowth.KFourIncomingElevenSevenImage

set_option autoImplicit false
set_option Elab.async false

def delayMass (s : State) : Nat :=
  if s.overflow = 0 then 0 else s.delay.toNat

def potentialPositive (s : State) : Nat := s.low + delayMass s

def potentialNegative (s : State) : Nat := s.high

def pairCharge (s next : State) : Nat := next.low + s.high

def terminalCharge (s : State) (input : Option Nat) : Nat :=
  match input with
  | none => 0
  | some _ => s.high

def terminalMass (extra center : Option Nat) : Nat :=
  2 * extra.getD 0 + center.getD 0

def CellAffine (s : State) (x : Nat) (next : State) (y : Nat) : Prop :=
  y + potentialPositive next + potentialNegative s + 9 * pairCharge s next =
    2 * x + potentialPositive s + potentialNegative next

/-- The reflected quotient is retained, including coefficient9 aliases. -/
theorem original_cell_affine
    (s next : State) (x y : Nat) (cell : OriginalCell s x next y) :
    CellAffine s x next y := by
  have tr := cell.1
  have ordinary : next.low = (x + s.low) / 10 := by
    simpa [nextState] using congrArg State.low tr.2.2.2.2
  have reflected : (x + next.high) / 10 = s.high := tr.2.2.2.1
  have ending : next.overflow = s.overflow := by
    simpa [nextState] using congrArg State.overflow tr.2.2.2.2
  have ordinaryDivision := Nat.mod_add_div (x + s.low) 10
  have reflectedDivision := Nat.mod_add_div (x + next.high) 10
  by_cases flat : s.overflow = 0
  · have emitted : (x + s.low) % 10 + (x + next.high) % 10 = y := by
      simpa [emit, flat] using cell.2
    have sourceDelay : delayMass s = 0 := by simp [delayMass, flat]
    have nextDelay : delayMass next = 0 := by simp [delayMass, ending, flat]
    unfold CellAffine potentialPositive potentialNegative pairCharge
    rw [sourceDelay, nextDelay]
    omega
  · have emitted : (x + s.low) % 10 + s.delay.toNat = y := by
      simpa [emit, flat] using cell.2
    have delayValue : next.delay.toNat = (x + next.high) % 10 := by
      have exactDelay := congrArg State.delay tr.2.2.2.2
      simpa [nextState, flat] using congrArg Int.toNat exactDelay
    have sourceDelay : delayMass s = s.delay.toNat := by simp [delayMass, flat]
    have nextDelay : delayMass next = (x + next.high) % 10 := by
      simp [delayMass, ending, flat, delayValue]
    unfold CellAffine potentialPositive potentialNegative pairCharge
    rw [sourceDelay, nextDelay]
    omega

def TerminalAffine (s : State) (input extra center : Option Nat) : Prop :=
  terminalMass extra center + 2 * potentialNegative s +
      18 * terminalCharge s input =
    2 * input.getD 0 + 2 * potentialPositive s

/-- All four flat/growing and absent/true-center cases use the original
terminal contract. The true-center reflected carry remains in the charge. -/
theorem original_terminal_affine
    (s : State) (input extra center : Option Nat)
    (link : TerminalLink s input extra center) :
    TerminalAffine s input extra center := by
  cases input with
  | none =>
    have joined : s.low = s.high := link.1.2
    by_cases flat : s.overflow = 0
    · have ex : extra = none := by
        simpa [terminalExtra, flat] using link.2.1.symm
      have ce : center = none := by
        simpa [terminalCenter, flat] using link.2.2.symm
      have delay : delayMass s = 0 := by simp [delayMass, flat]
      unfold TerminalAffine
      rw [ex, ce]
      dsimp [terminalMass, terminalCharge, potentialPositive, potentialNegative]
      rw [delay]
      omega
    · have ex : extra = none := by
        simpa [terminalExtra, flat] using link.2.1.symm
      have ce : center = some (2 * s.delay.toNat) := by
        simpa [terminalCenter, flat] using link.2.2.symm
      have delay : delayMass s = s.delay.toNat := by simp [delayMass, flat]
      unfold TerminalAffine
      rw [ex, ce]
      dsimp [terminalMass, terminalCharge, potentialPositive, potentialNegative]
      rw [delay]
      omega
  | some value =>
    have quotient : (value + s.low) / 10 = s.high := link.1.2.2.2
    have division := Nat.mod_add_div (value + s.low) 10
    by_cases flat : s.overflow = 0
    · have ex : extra = none := by
        simpa [terminalExtra, flat] using link.2.1.symm
      have ce : center = some (2 * ((value + s.low) % 10)) := by
        simpa [terminalCenter, flat] using link.2.2.symm
      have delay : delayMass s = 0 := by simp [delayMass, flat]
      unfold TerminalAffine
      rw [ex, ce]
      dsimp [terminalMass, terminalCharge, potentialPositive, potentialNegative]
      rw [delay]
      omega
    · have ex : extra = some ((value + s.low) % 10 + s.delay.toNat) := by
        simpa [terminalExtra, flat] using link.2.1.symm
      have ce : center = none := by
        simpa [terminalCenter, flat] using link.2.2.symm
      have delay : delayMass s = s.delay.toNat := by simp [delayMass, flat]
      unfold TerminalAffine
      rw [ex, ce]
      dsimp [terminalMass, terminalCharge, potentialPositive, potentialNegative]
      rw [delay]
      omega

def pairCharges (states : Nat → State) (i : Nat) : Nat :=
  pairCharge (states i) (states (i + 1))

/-- The actual endpoint potentials, not independent carries, telescope. -/
theorem original_cells_telescope
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (cells : ∀ i, i < n →
      OriginalCell (states i) (input i) (states (i + 1)) (output i)) :
    wordSum output n + potentialPositive (states n) +
      potentialNegative (states 0) + 9 * wordSum (pairCharges states) n =
    2 * wordSum input n + potentialPositive (states 0) +
      potentialNegative (states n) := by
  revert cells
  induction n with
  | zero =>
    intro cells
    simp only [wordSum]
    omega
  | succ n ih =>
    intro cells
    have earlier := ih (fun i hi => cells i (by omega))
    have lastCell := original_cell_affine (states n) (states (n + 1))
      (input n) (output n) (cells n (by omega))
    unfold CellAffine at lastCell
    simp only [wordSum]
    change wordSum output n + output n +
      potentialPositive (states (n + 1)) + potentialNegative (states 0) +
      9 * (wordSum (pairCharges states) n + pairCharge (states n) (states (n + 1))) =
      2 * (wordSum input n + input n) + potentialPositive (states 0) +
        potentialNegative (states (n + 1))
    omega

def inputMass (n : Nat) (q : Nat → Nat) (center : Option Nat) : Nat :=
  2 * wordSum q n + center.getD 0

def outputMass (n : Nat) (q : Nat → Nat) (extra center : Option Nat) : Nat :=
  2 * wordSum q n + terminalMass extra center

def CompleteAffine
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (inputCenter extra outputCenter : Option Nat) : Prop :=
  outputMass n output extra outputCenter +
      18 * (wordSum (pairCharges states) n + terminalCharge (states n) inputCenter) =
    2 * inputMass n input inputCenter

/-- With the genuine initial state, the two terminal potentials cancel.
This is the folded form of the existing decimal mass/carry identity. -/
theorem original_complete_affine
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (inputCenter extra outputCenter : Option Nat)
    (origin : ∃ ending, ending ≤ 1 ∧ states 0 = initial ending)
    (cells : ∀ i, i < n →
      OriginalCell (states i) (input i) (states (i + 1)) (output i))
    (terminal : TerminalLink (states n) inputCenter extra outputCenter) :
    CompleteAffine n states input output inputCenter extra outputCenter := by
  have allCells := original_cells_telescope n states input output cells
  have last := original_terminal_affine (states n) inputCenter extra outputCenter terminal
  have initialBalance : potentialPositive (states 0) = potentialNegative (states 0) := by
    obtain ⟨ending, bit, start⟩ := origin
    rw [start]
    have modes : ending = 0 ∨ ending = 1 := by omega
    rcases modes with rfl | rfl <;> decide
  unfold TerminalAffine at last
  unfold CompleteAffine outputMass inputMass
  omega

theorem complete_affine_mod_three
    (n : Nat) (states : Nat → State) (input output : Nat → Nat)
    (inputCenter extra outputCenter : Option Nat)
    (balance : CompleteAffine n states input output inputCenter extra outputCenter) :
    outputMass n output extra outputCenter % 3 =
      (2 * inputMass n input inputCenter) % 3 := by
  unfold CompleteAffine at balance
  omega

def ActualRowAffine (L : Nat) (q : Nat → Nat) : Prop :=
  CompleteAffine (L / 2) (actualState L q) q
    (fun i => emit (actualState L q i) (q i) (actualState L q (i + 1)).high)
    (inputCenter L q)
    (terminalExtra (actualState L q (L / 2)) (inputCenter L q))
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))

/-- The original actual_accepts supplies the initial state and both genuine
center parities. No independent terminal bit or delay is selected. -/
theorem actual_row_affine (L : Nat) (q : Nat → Nat) (ad : Admissible L q) :
    ActualRowAffine L q := by
  have accepted := actual_accepts L q ad
  exact original_complete_affine (L / 2) (actualState L q) q
    (fun i => emit (actualState L q i) (q i) (actualState L q (i + 1)).high)
    (inputCenter L q)
    (terminalExtra (actualState L q (L / 2)) (inputCenter L q))
    (terminalCenter (actualState L q (L / 2)) (inputCenter L q))
    accepted.1 (fun i hi => ⟨accepted.2.1 i hi, rfl⟩)
    ⟨accepted.2.2, rfl, rfl⟩

structure NineAffineAt (J : Nat) (q : NineWords) : Prop where
  w : ActualRowAffine J q.w
  v : ActualRowAffine (J + 1) q.v
  u : ActualRowAffine (J + 1) q.u
  p : ActualRowAffine (J + 1) q.p
  h : ActualRowAffine (J + 2) q.h
  g : ActualRowAffine (J + 2) q.g
  e : ActualRowAffine (J + 3) q.e
  a : ActualRowAffine (J + 3) q.a
  b : ActualRowAffine (J + 3) q.b

theorem physical_nine_affine (J : Nat) (q : NineWords)
    (physical : PhysicalNineRowsAt J q) :
    PhysicalNineRowsAt J q ∧ NineAffineAt J q := by
  exact ⟨physical, ⟨actual_row_affine J q.w physical.ad_w,
    actual_row_affine (J + 1) q.v physical.ad_v,
    actual_row_affine (J + 1) q.u physical.ad_u,
    actual_row_affine (J + 1) q.p physical.ad_p,
    actual_row_affine (J + 2) q.h physical.ad_h,
    actual_row_affine (J + 2) q.g physical.ad_g,
    actual_row_affine (J + 3) q.e physical.ad_e,
    actual_row_affine (J + 3) q.a physical.ad_a,
    actual_row_affine (J + 3) q.b physical.ad_b⟩⟩

structure EvenAffineBoundary (s next : NineControl) (x : NineLabels)
    (center : LastFour) : Prop where
  w : TerminalAffine s.w none none (some x.v)
  v : TerminalAffine s.v (some x.v) none (some x.u)
  u : TerminalAffine s.u (some x.u) none (some x.p)
  p : TerminalAffine s.p (some x.p) (some x.h) none
  h : TerminalAffine next.h none none none
  g : TerminalAffine next.g none none (some center.e)
  e : TerminalAffine next.e (some center.e) none (some center.a)
  a : TerminalAffine next.a (some center.a) none (some center.b)
  b : TerminalAffine next.b (some center.b) none (some center.d)

theorem even_boundary_affine
    (s next : NineControl) (x : NineLabels) (center : LastFour)
    (before after : HighFlags)
    (block : EvenCenterBlock s next x center before after) :
    EvenCenterBlock s next x center before after ∧
      EvenAffineBoundary s next x center := by
  exact ⟨block, ⟨
    original_terminal_affine _ _ _ _ block.w_end,
    original_terminal_affine _ _ _ _ block.v_end,
    original_terminal_affine _ _ _ _ block.u_end,
    original_terminal_affine _ _ _ _ block.p_end,
    original_terminal_affine _ _ _ _ block.h_end,
    original_terminal_affine _ _ _ _ block.g_end,
    original_terminal_affine _ _ _ _ block.e_end,
    original_terminal_affine _ _ _ _ block.a_end,
    original_terminal_affine _ _ _ _ block.b_end⟩⟩

structure OddAffineBoundary (s next lastState : NineControl)
    (x : NineLabels) (hCenter gCenter : Nat) (last : LastFour) : Prop where
  w : TerminalAffine s.w (some x.w) (some x.v) none
  v : TerminalAffine next.v none none none
  u : TerminalAffine next.u none none none
  p : TerminalAffine next.p none none (some hCenter)
  h : TerminalAffine next.h (some hCenter) none (some gCenter)
  g : TerminalAffine next.g (some gCenter) (some last.e) none
  e : TerminalAffine lastState.e none none none
  a : TerminalAffine lastState.a none none none
  b : TerminalAffine lastState.b none none none

theorem odd_boundary_affine
    (s next lastState : NineControl) (x : NineLabels)
    (hCenter gCenter : Nat) (last : LastFour) (before after : HighFlags)
    (block : OddCenterBlock s next lastState x hCenter gCenter last before after) :
    OddCenterBlock s next lastState x hCenter gCenter last before after ∧
      OddAffineBoundary s next lastState x hCenter gCenter last := by
  exact ⟨block, ⟨
    original_terminal_affine _ _ _ _ block.w_end,
    original_terminal_affine _ _ _ _ block.v_end,
    original_terminal_affine _ _ _ _ block.u_end,
    original_terminal_affine _ _ _ _ block.p_end,
    original_terminal_affine _ _ _ _ block.h_end,
    original_terminal_affine _ _ _ _ block.g_end,
    original_terminal_affine _ _ _ _ block.e_end,
    original_terminal_affine _ _ _ _ block.a_end,
    original_terminal_affine _ _ _ _ block.b_end⟩⟩

/-- The entire selected path is first. Inactive coordinates acquire no
extra transition; every affine terminal uses its original parity block. -/
structure SameAffineAt
    (L W U K J : Nat) (d e g h p u v w : Nat → Nat) : Prop where
  original : NinePrefixToCenterAt L W U K J d e g h p u v w
  rows : NineAffineAt J (witnessWords L W U K J d e g h p u v w)
  terminal :
    (J = 2 * (J / 2) ∧
      EvenAffineBoundary
        (controlAt J (witnessWords L W U K J d e g h p u v w) (J / 2))
        (controlAt J (witnessWords L W U K J d e g h p u v w) (J / 2 + 1))
        (labelsAt (witnessWords L W U K J d e g h p u v w) (J / 2))
        (lastAt (witnessWords L W U K J d e g h p u v w) (J / 2 + 1))) ∨
    (J = 2 * (J / 2) + 1 ∧
      OddAffineBoundary
        (controlAt J (witnessWords L W U K J d e g h p u v w) (J / 2))
        (controlAt J (witnessWords L W U K J d e g h p u v w) (J / 2 + 1))
        (controlAt J (witnessWords L W U K J d e g h p u v w) (J / 2 + 2))
        (labelsAt (witnessWords L W U K J d e g h p u v w) (J / 2))
        (columnSum h U (J / 2 + 1)) (columnSum g W (J / 2 + 1))
        (lastAt (witnessWords L W U K J d e g h p u v w) (J / 2 + 1)))

theorem same_affine_at_witness
    (L W U K J : Nat) (d e g h p u v w : Nat → Nat)
    (path : NinePrefixToCenterAt L W U K J d e g h p u v w) :
    SameAffineAt L W U K J d e g h p u v w := by
  refine ⟨path, (physical_nine_affine J _ path.physical).2, ?_⟩
  rcases path.terminal with even | odd
  · exact Or.inl ⟨even.1, (even_boundary_affine _ _ _ _ _ _ even.2).2⟩
  · exact Or.inr ⟨odd.1, (odd_boundary_affine _ _ _ _ _ _ _ _ _ odd.2).2⟩

/-- Only the homogeneous mass quotient of the nine full-row balances.
This predicate does not assert any original digit word, prefix, center,
OriginalCell, ResidualTrace, canonical196 row, or first-hit property. -/
def NineMassCongruences (mass : Nat → Nat) : Prop :=
  ∀ i, i < 9 → mass (i + 1) % 3 = (2 * mass i) % 3

theorem nine_balances_mod_three
    (mass charge : Nat → Nat)
    (balances : ∀ i, i < 9 → mass (i + 1) + 18 * charge i = 2 * mass i) :
    NineMassCongruences mass := by
  intro i hi
  have supplied := balances i hi
  omega

def alternatingMass (residue i : Nat) : Nat :=
  if i % 2 = 0 then residue else 2 * residue

/-- An algebraic freedom of the quotient, not a new physical fixture.
Index6 is the E row; both unit residue classes remain admissible here. -/
theorem affine_quotient_allows_unit
    (residue : Nat) (unit : residue % 3 ≠ 0) :
    NineMassCongruences (alternatingMass residue) ∧
      alternatingMass residue 6 % 3 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have parity : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases parity with even | odd
    · have next : (i + 1) % 2 = 1 := by omega
      simp [alternatingMass, even, next]
    · have next : (i + 1) % 2 = 0 := by omega
      simp [alternatingMass, odd, next] <;> omega
  · simpa [alternatingMass] using unit

/-- Existing seed phase instantiated at the SAME full canonical row.
No induction on the orbit or replacement canonical witness is introduced. -/
private theorem canonical_columns_mod_three_nonzero
    (clock L : Nat) (e : Nat → Nat)
    (canonical : Canonical (orbit 196 clock) e L) :
    wordSum (columnSum e L) L % 3 ≠ 0 := by
  have full := wordSum_columns e L
  have digits := digitSum_value e L canonical.2.1
  rw [canonical.2.2.2] at digits
  have residue := P196.Direct196Overflow.Population.orbit_mass_phase clock
  by_cases h0 : clock % 6 = 0
  · simp [P196.Direct196Overflow.Population.phase, h0] at residue
    omega
  by_cases h1 : clock % 6 = 1
  · simp [P196.Direct196Overflow.Population.phase, h0, h1] at residue
    omega
  by_cases h2 : clock % 6 = 2
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2] at residue
    omega
  by_cases h3 : clock % 6 = 3
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3] at residue
    omega
  by_cases h4 : clock % 6 = 4
  · simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at residue
    omega
  simp [P196.Direct196Overflow.Population.phase, h0, h1, h2, h3, h4] at residue
  omega

/-- Whole original16 and the selected u/v/w/J tuple remain first. The new
conclusion supplies the affine identities alongside the actual nonzero mass;
it does not assert that the affine quotient has a physical realization. -/
theorem actual_original16_affine_mass_transfer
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
        NinePrefixToCenterAt L W U K J d e g h p u v w ∧ 47 ≤ J ∧
        SameAffineAt L W U K J d e g h p u v w ∧
        wordSum (columnSum e L) L % 3 ≠ 0 := by
  obtain ⟨sameHeld, u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory, path, lateWidth⟩ :=
    actual_original16_prefix_to_center_late_width t L d ht hcan hfirst hpal W e g hzero hlow hg hcarry hlater hentry h p U K history terminal third previous eleven held endOne
  have canonical := (hentry.strong.four rfl).full.profiled.run.start
  have seedMass := canonical_columns_mod_three_nonzero (t - 4 + 1) L e canonical
  exact ⟨sameHeld, u, v, w, J, uHistory, vHistory, vThird, vOrdinary,
    uMember, vMember, wHistory, path, lateWidth,
    same_affine_at_witness L W U K J d e g h p u v w path, seedMass⟩

/-- The exact mass balances, not only their modulo3 quotient, have this
homogeneous freedom with every carry charge held fixed. This is a
statement about aggregate equations; it supplies no bounded digit word. -/
theorem exact_mass_balances_allow_shift
    (mass charge : Nat → Nat) (delta : Nat)
    (balances : ∀ i, i < 9 → mass (i + 1) + 18 * charge i = 2 * mass i) :
    ∀ i, i < 9 →
      (mass (i + 1) + 2 ^ (i + 1) * delta) + 18 * charge i =
        2 * (mass i + 2 ^ i * delta) := by
  intro i hi
  have original := balances i hi
  have homogeneous : 2 ^ (i + 1) * delta = 2 * (2 ^ i * delta) := by
    simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- Even full-column-mass increments preserve parity but can change the
E residue. This is the explicit limitation of the aggregate affine route,
not a claim that the shifted totals lift to an original physical path. -/
theorem shifted_e_mass_residue (mass : Nat → Nat) (delta : Nat) :
    (mass 6 + 2 ^ 6 * (2 * delta)) % 3 = (mass 6 + 2 * delta) % 3 := by
  change (mass 6 + 64 * (2 * delta)) % 3 = (mass 6 + 2 * delta) % 3
  omega

end Direct196Nongrowth.KFourNineMapAffineMassTransfer
