import P196.Direct196Nongrowth.TwoEntryOriginalStartSelectorImages
import P196.Direct196Overflow.MaskPopulation

/-!
SOURCE_ONLY_UNCOMPILED.
An exact physical countermodel to the local Original9 selector antecedent.
The nine canonical integers form eight actual reverse-add transitions.
The first palindrome occurs at the eighth transition of THIS window.
Labels 111..119 match the existing phase and numeric width inequalities;
they are not asserted to be actual196 orbit times.

The finite ancestry retains both genuine earlier images [3,0,9] and
[6,0,18], the growing [12,1,17] source, full canonical digit maps,
all true centers, the whole-word SourceGuard and existing selector classifier.
The omitted original196 seed link and earlier minimality are explicit below.
No new classifier, search, native execution or actual196 occurrence is supplied.
-/
namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

set_option autoImplicit false
set_option Elab.async false

def exampleValue (j : Nat) : Nat :=
  match j with
  | 0 => 309650000003096500000030965000000309650000
  | 1 => 309706903003097069030030970690300309706903
  | 2 => 619314806006193148060061931480600619314806
  | 3 => 1227728722012277287220122772872201227728722
  | 4 => 3506005943035060059430350600594303506005943
  | 5 => 7001011996070010119960700101199607001011996
  | 6 => 13992113003139921130031399211300313992113003
  | 7 => 44023242934440232429344402324293444023242934
  | 8 => 87947474978879474749788794747497887947474978
  | _ => 0

def exampleWidth (j : Nat) : Nat :=
  if j ≤ 2 then 42 else if j ≤ 5 then 43 else 44

def exampleDigits (j i : Nat) : Nat :=
  (exampleValue j / 10 ^ i) % 10

def exampleColumns (j : Nat) : Nat → Nat :=
  columnSum (exampleDigits j) (exampleWidth j)

/-- Every center condition is part of the SAME admissible canonical word.
The phase clock is only a label until Original196Completion is supplied. -/
def PhysicalWindow (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (clock : Nat) : Prop :=
  110 ≤ clock + 7 ∧
  (∀ j, j ≤ 8 → Canonical (N j) (d j) (W j)) ∧
  (∀ j, j ≤ 8 → Admissible (W j) (columnSum (d j) (W j))) ∧
  (∀ j, j < 8 → step (N j) = N (j + 1)) ∧
  (∀ j, j < 8 → SameIncomingDigits (d j) (d (j + 1)) (W j) (W (j + 1))) ∧
  (∀ j, j < 8 → ¬ Palindrome (N j)) ∧ Palindrome (N 8) ∧
  (∀ j, j ≤ 8 →
    DecimalMass.digitSum (N j) % 9 =
      P196.Direct196Overflow.Population.phase (clock + j)) ∧
  (∀ j, j ≤ 8 → clock + j + 11 ≤ 4 * W j ∧ 2 * W j ≤ clock + j + 7)

/-- Orbit-free clauses of the existing two-predecessor image record.
The omitted Canonical(orbit196 ...) clauses are NOT inferred here. -/
def Finite349Images (W : Nat → Nat) (d : Nat → Nat → Nat) : Prop :=
  ThreeZeroNinePorts (columnSum (d 0) (W 0)) (W 0) (W 1) ∧
  SixZeroEighteenPorts (columnSum (d 1) (W 1)) (W 1) (W 2) ∧
  Surviving349 (columnSum (d 2) (W 2)) (W 2) (W 3) ∧
  SixZeroEighteenDigits (d 1) (W 1) ∧
  TwelveOneSeventeenDigits (d 2) (W 2) ∧
  Output349Digits (d 3) (W 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 0) (W 0)) 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 1) (W 1)) 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 2) (W 2)) 3)

/-- A strong local antecedent: all finite physical/center/phase/width
facts plus the complete existing guard and fourth-column supplier. -/
def LocalSelectorAntecedent (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (clock : Nat) : Prop :=
  PhysicalWindow N W d clock ∧ Finite349Images W d ∧
  W 3 = W 4 ∧ W 4 = W 5 ∧
  SameGuardContext (W 3) (W 4)
    (columnSum (d 3) (W 3)) (columnSum (d 4) (W 4))
    (columnSum (d 5) (W 5)) false ∧
  wordPrefix (columnSum (d 3) (W 3)) 3 = [3, 4, 9] ∧
  Next349FourthData (W 3) (W 4)
    (columnSum (d 3) (W 3)) (columnSum (d 4) (W 4))
    (columnSum (d 5) (W 5))

/-- These are the original seed/history obligations absent from the
physical countermodel. No inhabitant of this proposition is supplied. -/
def Original196Completion (N : Nat → Nat) (clock : Nat) : Prop :=
  N 0 = orbit 196 clock ∧
  ∀ u, u < clock → ¬ Palindrome (orbit 196 u)

theorem example_canonical (j : Nat) (hj : j ≤ 8) :
    Canonical (exampleValue j) (exampleDigits j) (exampleWidth j) := by
  have hb (i : Nat) : exampleDigits j i ≤ 9 := by
    dsimp only [exampleDigits]
    have hm := Nat.mod_lt (exampleValue j / 10 ^ i) (by decide : 0 < 10)
    omega
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, fun i _ => hb i, by decide, by decide⟩

theorem example_admissible (j : Nat) (hj : j ≤ 8) :
    Admissible (exampleWidth j) (exampleColumns j) := by
  exact NormalizationBridge.canonical_admissible
    (exampleValue j) (exampleDigits j) (exampleWidth j) (example_canonical j hj)

theorem example_steps (j : Nat) (hj : j < 8) :
    step (exampleValue j) = exampleValue (j + 1) := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_orbit (j : Nat) :
    j ≤ 8 → orbit (exampleValue 0) j = exampleValue j := by
  induction j with
  | zero =>
    intro _
    rfl
  | succ j ih =>
    intro hj
    change step (orbit (exampleValue 0) j) = exampleValue (j + 1)
    rw [ih (by omega)]
    exact example_steps j (by omega)

theorem example_incoming (j : Nat) (hj : j < 8) :
    SameIncomingDigits (exampleDigits j) (exampleDigits (j + 1))
      (exampleWidth j) (exampleWidth (j + 1)) := by
  exact canonical_step_digits (exampleValue j) (exampleValue (j + 1))
    (exampleWidth j) (exampleWidth (j + 1))
    (exampleDigits j) (exampleDigits (j + 1))
    (example_canonical j (by omega)) (example_canonical (j + 1) (by omega))
    (example_steps j hj)

theorem example_first_hit :
    (∀ j, j < 8 → ¬ Palindrome (exampleValue j)) ∧
      Palindrome (exampleValue 8) := by
  refine ⟨?_, by decide⟩
  intro j hj
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_phase_width (j : Nat) (hj : j ≤ 8) :
    DecimalMass.digitSum (exampleValue j) % 9 =
      P196.Direct196Overflow.Population.phase (111 + j) ∧
    111 + j + 11 ≤ 4 * exampleWidth j ∧
    2 * exampleWidth j ≤ 111 + j + 7 := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_physical_window :
    PhysicalWindow exampleValue exampleWidth exampleDigits 111 := by
  refine ⟨by decide, example_canonical, example_admissible, example_steps,
    example_incoming, example_first_hit.1, example_first_hit.2, ?_, ?_⟩
  · intro j hj
    exact (example_phase_width j hj).1
  · intro j hj
    exact (example_phase_width j hj).2

theorem example_finite_images :
    Finite349Images exampleWidth exampleDigits := by
  have hp0 : wordPrefix (exampleColumns 0) 3 = [3, 0, 9] := by decide
  have hp1 : wordPrefix (exampleColumns 1) 3 = [6, 0, 18] := by decide
  have hp2 : wordPrefix (exampleColumns 2) 3 = [12, 1, 17] := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · change Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (exampleColumns 0) 3)
    rw [hp0]
    exact Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words.2
  · change Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (exampleColumns 1) 3)
    rw [hp1]
    exact Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words.1
  · change Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (exampleColumns 2) 3)
    rw [hp2]
    exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.retained_predecessor_word

theorem example_source_guard :
    Direct196History100.SourceGuard (exampleColumns 5) 43 := by
  exact (Direct196History100.canonical_hundred_palindrome_iff_sourceGuard
    (exampleValue 5) 43 (exampleDigits 5) (example_canonical 5 (by decide))
    (by decide) (by decide) (by decide)).mp (by decide)

theorem example_guard_context :
    SameGuardContext 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) false := by
  refine ⟨by decide, example_admissible 3 (by decide),
    example_admissible 4 (by decide), example_admissible 5 (by decide),
    by decide, by decide, by decide, ?_, ?_, by decide, by decide,
    by decide, ?_, by decide, by decide, by decide, by decide,
    example_source_guard⟩
  · intro _
    decide
  · exact (example_incoming 3 (by decide)).columns
  · exact (example_incoming 4 (by decide)).columns

theorem example_guard_fourth :
    SameGuardProjection 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) false
      (carry (exampleColumns 3) 40) (carry (exampleColumns 4) 40)
      (carry (exampleColumns 5) 40)
      (carry (nextColumns (exampleColumns 5) 43) 41) ∧
    Survives false (exampleColumns 3 1) (exampleColumns 3 2)
      (carry (exampleColumns 3) 40) (carry (exampleColumns 4) 40)
      (carry (exampleColumns 5) 40)
      (carry (nextColumns (exampleColumns 5) 43) 41) ∧
    Next349FourthData 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) := by
  have hp : wordPrefix (exampleColumns 3) 3 = [3, 4, 9] := by decide
  have hm : Agent124.Forward.Mem Agent124.FwdW3.fset
      (wordPrefix (exampleColumns 3) 3) := by
    rw [hp]
    exact nongrowing_partial_survivor.2.1
  have hs := same_guard_survives 43 43 (exampleColumns 3)
    (exampleColumns 4) (exampleColumns 5) false example_guard_context hm
  have hn := next_guard_ports 43 43 (exampleColumns 3)
    (exampleColumns 4) (exampleColumns 5) false hs.1 (by decide)
    hp (by decide) hs.2
  exact ⟨hs.1, hs.2, next_guard_fourth 43 43 (exampleColumns 3)
    (exampleColumns 4) (exampleColumns 5) false hs.1 (by decide) hp hs.2 hn⟩

theorem example_local_antecedent :
    LocalSelectorAntecedent exampleValue exampleWidth exampleDigits 111 := by
  exact ⟨example_physical_window, example_finite_images, rfl, rfl,
    example_guard_context, by decide, example_guard_fourth.2.2⟩

/-- The whole old selector classifier is reused on the SAME physical rows.
Its lower-low alternative has G3=2, not the selected Original9 value9. -/
theorem example_selector_countermodel :
    LocalSelectorAntecedent exampleValue exampleWidth exampleDigits 111 ∧
    StartSelectorImages 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) ∧
    carry (exampleColumns 5) 40 = 0 ∧ exampleColumns 5 3 = 2 := by
  refine ⟨example_local_antecedent, ?_, by decide, by decide⟩
  exact actual_start_selector_images 43 43 (exampleColumns 3)
    (exampleColumns 4) (exampleColumns 5) false example_guard_fourth.1
    (by decide) example_guard_fourth.2.1 example_guard_fourth.2.2

theorem local_antecedent_does_not_force_original_nine :
    ¬ (∀ (N W : Nat → Nat) (d : Nat → Nat → Nat) (clock : Nat),
      LocalSelectorAntecedent N W d clock →
      carry (columnSum (d 5) (W 5)) (W 5 - 3) = 0 ∧
        columnSum (d 5) (W 5) 3 = 9) := by
  intro forced
  have h := (forced exampleValue exampleWidth exampleDigits 111
    example_local_antecedent).2
  have htwo : columnSum (exampleDigits 5) (exampleWidth 5) 3 = 2 := by decide
  omega

/-- The chosen initial INTEGER is not a reverse-add image: its outer
digits are 3 and 0. This is stronger than a missing orbit label, but is
not a claim that its folded coefficient word fails HistoryDomain. -/
theorem example_initial_not_canonical_image
    (n K : Nat) (d : Nat → Nat) (hcan : Canonical n d K) :
    step n ≠ exampleValue 0 := by
  intro hstep
  have hm := canonical_step_digits n (exampleValue 0) K 42
    d (exampleDigits 0) hcan (example_canonical 0 (by decide)) hstep
  rcases hm.digits with ⟨hc, hwidth, hd⟩ | ⟨hc, hwidth, hd⟩
  · have hK : K = 42 := by omega
    subst K
    have hz := hd 0 (by decide)
    have hl := hd 41 (by decide)
    have hb := columnSum_bounded d 42 hcan.2.1 0 (by decide)
    have hcarry := hm.carry_bounds 41 (by decide)
    have hsym : columnSum d 42 41 = columnSum d 42 0 := by
      simpa only [show 42 - 1 - 41 = 0 by decide] using
        columnSum_symmetric d 42 41 (by decide)
    change (columnSum d 42 0 + carry (columnSum d 42) 0) % 10 = 0 at hz
    change (columnSum d 42 41 + carry (columnSum d 42) 41) % 10 = 3 at hl
    rw [hsym] at hl
    have hzero : carry (columnSum d 42) 0 = 0 := rfl
    rw [hzero] at hz
    omega
  · have hK : K = 41 := by omega
    subst K
    have hl := hd 41 (by decide)
    have hext : extended (columnSum d 41) 41 41 = 1 := by
      simp only [extended, Nat.lt_irrefl, if_false, hc]
    have hlead : exampleDigits 0 41 = 3 := by decide
    rw [hext, hlead] at hl
    omega

theorem example_initial_not_step (n : Nat) :
    step n ≠ exampleValue 0 := by
  by_cases hz : n = 0
  · subst n
    decide
  · obtain ⟨d, K, hcan⟩ := canonical_exists n (Nat.pos_of_ne_zero hz)
    exact example_initial_not_canonical_image n K d hcan

/-- The exact physical example cannot be placed at any positive196 time.
This uses only the actual predecessor step, not orbit simulation. -/
theorem example_initial_not_late196 (clock : Nat) (hc : 0 < clock) :
    exampleValue 0 ≠ orbit 196 clock := by
  intro heq
  have hstep : step (orbit 196 (clock - 1)) = orbit 196 clock := by
    change orbit 196 ((clock - 1) + 1) = orbit 196 clock
    rw [show (clock - 1) + 1 = clock by omega]
  exact (example_initial_not_step (orbit 196 (clock - 1)))
    (hstep.trans heq.symm)

theorem example_no_original196_completion :
    ¬ Original196Completion exampleValue 111 := by
  intro h
  exact (example_initial_not_late196 111 (by decide)) h.1

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
