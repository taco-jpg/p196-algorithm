import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
A fixed original-physical obstruction with thirty-seven transitions and two
explicit substitutions. The theorem is uniform in an arbitrary predicate
on folded words. It assumes closure under every admissible original step
and rejection of original BadWord states.

Only the two substitutions are hypotheses. No DFA, sparse state bank,
predecessor signature, numeric-orbit occurrence after a substitution, or
unbounded safety conclusion is asserted by this source.
-/

namespace Agent107.FoldedTransducer.DepthTwoCountNineObstruction

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

def seed : Word := ⟨[7], some 18⟩
def firstInput : Word := ⟨[15, 8, 15, 4, 7, 9, 7], none⟩
def firstAlias : Word := ⟨[15, 4, 11, 8, 11, 9, 7], none⟩
def secondInput : Word := ⟨[16, 17, 1, 5, 10, 2, 2, 11], none⟩
def secondAlias : Word := ⟨[10, 18, 4, 18, 0, 9, 13, 10], none⟩
def terminal : Word := ⟨[3, 8, 9, 8, 5, 6, 6, 3, 2], none⟩

/-- Closure uses the complete original coefficient source and both physical maps. -/
def OriginalClosed (P : Word → Prop) : Prop :=
  ∀ (L : Nat) (q : Nat → Nat), Admissible L q →
    P (foldPrefix L q) →
    P (foldPrefix (nextWidth q L) (nextColumns q L))

/-- Safety rejects the original BadWord predicate on every admissible source. -/
def OriginalSafe (P : Word → Prop) : Prop :=
  ∀ (L : Nat) (q : Nat → Nat), Admissible L q →
    BadWord L q → ¬ P (foldPrefix L q)

private def full (w : Word) : List Nat :=
  w.pairs ++ w.center.toList ++ w.pairs.reverse

private def width (w : Word) : Nat := (full w).length
private def columns (w : Word) (i : Nat) : Nat := (full w).getD i 0

private def words : List Word :=
  [seed,
   ⟨[15], some 16⟩,
   ⟨[6, 13], none⟩,
   ⟨[13, 7], none⟩,
   ⟨[4, 11], some 14⟩,
   ⟨[9, 3], some 10⟩,
   ⟨[18, 7], some 0⟩,
   ⟨[9, 16, 7], none⟩,
   ⟨[10, 6, 14], some 14⟩,
   ⟨[1, 7, 11, 10], none⟩,
   ⟨[2, 15, 3, 2], none⟩,
   ⟨[5, 10, 7, 4], none⟩,
   ⟨[11, 0, 15, 8], none⟩,
   ⟨[2, 2, 6, 14], some 16⟩,
   ⟨[4, 4, 13, 9], some 14⟩,
   ⟨[8, 9, 7, 0], some 10⟩,
   ⟨[16, 18, 14, 1], some 0⟩,
   ⟨[7, 16, 14, 6, 1], none⟩,
   ⟨[15, 13, 9, 13, 2], none⟩,
   ⟨[6, 10, 4, 4, 6], some 4⟩,
   ⟨[13, 0, 9, 8, 12], some 8⟩,
   ⟨[4, 4, 9, 17, 11, 11], none⟩,
   ⟨[8, 9, 9, 15, 4, 4], none⟩,
   ⟨[17, 9, 9, 10, 9, 8], none⟩,
   ⟨[8, 8, 0, 1, 0, 18], some 16⟩,
   ⟨[16, 16, 0, 2, 1, 17], some 14⟩,
   ⟨[7, 14, 7, 2, 3, 9, 13], none⟩,
   firstInput,
   firstAlias,
   ⟨[6, 10, 6, 10, 10, 1, 17], some 14⟩,
   ⟨[13, 0, 14, 1, 1, 4, 15], some 10⟩,
   ⟨[4, 4, 5, 6, 2, 5, 10, 7], none⟩,
   ⟨[8, 8, 10, 12, 4, 11, 0, 15], none⟩,
   secondInput,
   secondAlias,
   ⟨[1, 10, 13, 13, 9, 10, 3, 5], some 2⟩,
   ⟨[3, 1, 8, 8, 0, 1, 7, 10], some 4⟩,
   ⟨[6, 2, 16, 16, 0, 2, 15, 0], some 10⟩,
   ⟨[12, 5, 13, 13, 1, 5, 10, 2], some 0⟩,
   terminal]

private def atWord (i : Nat) : Word := words.getD i seed

/-- The omitted consecutive pairs are precisely the two substitutions. -/
private def sourceIndex (i : Fin 37) : Nat :=
  if i.val < 27 then i.val else if i.val < 32 then i.val + 1 else i.val + 2

private def rowSource (i : Fin 37) : Word := atWord (sourceIndex i)
private def rowTarget (i : Fin 37) : Word := atWord (sourceIndex i + 1)

/-- Finite-index form of exactly the five original admissibility fields. -/
private def FiniteAdmissible (w : Word) : Prop :=
  0 < width w ∧ 0 < columns w 0 ∧
  (∀ i : Fin (width w), columns w i.val ≤ 18) ∧
  (∀ i : Fin (width w), columns w i.val = columns w (width w - 1 - i.val)) ∧
  (∀ i : Fin (width w),
    i.val = width w - 1 - i.val → columns w i.val % 2 = 0)

private instance (w : Word) : Decidable (FiniteAdmissible w) := by
  unfold FiniteAdmissible
  infer_instance

private theorem finite_admissible (w : Word) (h : FiniteAdmissible w) :
    Admissible (width w) (columns w) := by
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro i hi
    exact h.2.2.1 ⟨i, hi⟩
  · intro i hi
    exact h.2.2.2.1 ⟨i, hi⟩
  · intro i hi he
    exact h.2.2.2.2 ⟨i, hi⟩ he

private theorem rows_checked : ∀ i : Fin 37,
    FiniteAdmissible (rowSource i) ∧
    foldPrefix (width (rowSource i)) (columns (rowSource i)) = rowSource i ∧
    foldPrefix (nextWidth (columns (rowSource i)) (width (rowSource i)))
      (nextColumns (columns (rowSource i)) (width (rowSource i))) = rowTarget i := by
  decide

private theorem terminal_checked :
    FiniteAdmissible terminal ∧
    foldPrefix (width terminal) (columns terminal) = terminal ∧
    (∀ i : Fin (width terminal), columns terminal i.val ≤ 9) := by
  decide

private theorem advance (P : Word → Prop) (hClosed : OriginalClosed P)
    (i : Fin 37) (h : P (rowSource i)) : P (rowTarget i) := by
  have hc := rows_checked i
  have hInput : P (foldPrefix (width (rowSource i)) (columns (rowSource i))) := by
    rw [hc.2.1]
    exact h
  have hNext := hClosed (width (rowSource i)) (columns (rowSource i))
    (finite_admissible (rowSource i) hc.1) hInput
  rw [hc.2.2] at hNext
  exact hNext

private theorem terminal_rejected (P : Word → Prop) (hSafe : OriginalSafe P) :
    ¬ P terminal := by
  have hc := terminal_checked
  have hBad : BadWord (width terminal) (columns terminal) := by
    left
    intro i hi
    exact hc.2.2 ⟨i, hi⟩
  have h := hSafe (width terminal) (columns terminal)
    (finite_admissible terminal hc.1) hBad
  rw [hc.2.1] at h
  exact h

private theorem seed_to_first (P : Word → Prop) (hClosed : OriginalClosed P)
    (hStart : P seed) : P firstInput := by
  have h1 : P (atWord 1) := advance P hClosed ⟨0, by decide⟩ hStart
  have h2 : P (atWord 2) := advance P hClosed ⟨1, by decide⟩ h1
  have h3 : P (atWord 3) := advance P hClosed ⟨2, by decide⟩ h2
  have h4 : P (atWord 4) := advance P hClosed ⟨3, by decide⟩ h3
  have h5 : P (atWord 5) := advance P hClosed ⟨4, by decide⟩ h4
  have h6 : P (atWord 6) := advance P hClosed ⟨5, by decide⟩ h5
  have h7 : P (atWord 7) := advance P hClosed ⟨6, by decide⟩ h6
  have h8 : P (atWord 8) := advance P hClosed ⟨7, by decide⟩ h7
  have h9 : P (atWord 9) := advance P hClosed ⟨8, by decide⟩ h8
  have h10 : P (atWord 10) := advance P hClosed ⟨9, by decide⟩ h9
  have h11 : P (atWord 11) := advance P hClosed ⟨10, by decide⟩ h10
  have h12 : P (atWord 12) := advance P hClosed ⟨11, by decide⟩ h11
  have h13 : P (atWord 13) := advance P hClosed ⟨12, by decide⟩ h12
  have h14 : P (atWord 14) := advance P hClosed ⟨13, by decide⟩ h13
  have h15 : P (atWord 15) := advance P hClosed ⟨14, by decide⟩ h14
  have h16 : P (atWord 16) := advance P hClosed ⟨15, by decide⟩ h15
  have h17 : P (atWord 17) := advance P hClosed ⟨16, by decide⟩ h16
  have h18 : P (atWord 18) := advance P hClosed ⟨17, by decide⟩ h17
  have h19 : P (atWord 19) := advance P hClosed ⟨18, by decide⟩ h18
  have h20 : P (atWord 20) := advance P hClosed ⟨19, by decide⟩ h19
  have h21 : P (atWord 21) := advance P hClosed ⟨20, by decide⟩ h20
  have h22 : P (atWord 22) := advance P hClosed ⟨21, by decide⟩ h21
  have h23 : P (atWord 23) := advance P hClosed ⟨22, by decide⟩ h22
  have h24 : P (atWord 24) := advance P hClosed ⟨23, by decide⟩ h23
  have h25 : P (atWord 25) := advance P hClosed ⟨24, by decide⟩ h24
  have h26 : P (atWord 26) := advance P hClosed ⟨25, by decide⟩ h25
  have h27 : P (atWord 27) := advance P hClosed ⟨26, by decide⟩ h26
  exact h27

private theorem first_alias_to_second (P : Word → Prop) (hClosed : OriginalClosed P)
    (hStart : P firstAlias) : P secondInput := by
  have h1 : P (atWord 29) := advance P hClosed ⟨27, by decide⟩ hStart
  have h2 : P (atWord 30) := advance P hClosed ⟨28, by decide⟩ h1
  have h3 : P (atWord 31) := advance P hClosed ⟨29, by decide⟩ h2
  have h4 : P (atWord 32) := advance P hClosed ⟨30, by decide⟩ h3
  have h5 : P (atWord 33) := advance P hClosed ⟨31, by decide⟩ h4
  exact h5

private theorem second_alias_to_terminal (P : Word → Prop) (hClosed : OriginalClosed P)
    (hStart : P secondAlias) : P terminal := by
  have h1 : P (atWord 35) := advance P hClosed ⟨32, by decide⟩ hStart
  have h2 : P (atWord 36) := advance P hClosed ⟨33, by decide⟩ h1
  have h3 : P (atWord 37) := advance P hClosed ⟨34, by decide⟩ h2
  have h4 : P (atWord 38) := advance P hClosed ⟨35, by decide⟩ h3
  have h5 : P (atWord 39) := advance P hClosed ⟨36, by decide⟩ h4
  exact h5

/-- This is the exact folded column-sum word of the literal decimal seed196. -/
theorem seed_is_original196 :
    foldPrefix 3 (columnSum DecimalWidthGrowth.digits196 3) = seed := by
  decide

/-- The fixed endpoint is an admissible original BadWord of width18/count9. -/
theorem terminal_is_original_bad :
    ∃ (L : Nat) (q : Nat → Nat),
      L = 18 ∧ Admissible L q ∧ BadWord L q ∧ foldPrefix L q = terminal := by
  refine ⟨width terminal, columns terminal, by decide,
    finite_admissible terminal terminal_checked.1, ?_, terminal_checked.2.1⟩
  left
  intro i hi
  exact terminal_checked.2.2 ⟨i, hi⟩

/-- A safe original invariant cannot permit both exact substitutions. -/
theorem two_switches_impossible
    (P : Word → Prop) (hSeed : P seed)
    (hClosed : OriginalClosed P) (hSafe : OriginalSafe P)
    (hFirst : P firstInput → P firstAlias)
    (hSecond : P secondInput → P secondAlias) : False := by
  have hFirstInput := seed_to_first P hClosed hSeed
  have hSecondInput := first_alias_to_second P hClosed (hFirst hFirstInput)
  have hTerminal := second_alias_to_terminal P hClosed (hSecond hSecondInput)
  exact terminal_rejected P hSafe hTerminal

/-- At least one specified switch separates an accepted input from a rejected alias. -/
theorem necessary_switch_separation
    (P : Word → Prop) (hSeed : P seed)
    (hClosed : OriginalClosed P) (hSafe : OriginalSafe P) :
    (P firstInput ∧ ¬ P firstAlias) ∨
      (P secondInput ∧ ¬ P secondAlias) := by
  classical
  have hFirstInput := seed_to_first P hClosed hSeed
  by_cases hAlias : P firstAlias
  · right
    refine ⟨first_alias_to_second P hClosed hAlias, ?_⟩
    intro hSecond
    exact terminal_rejected P hSafe (second_alias_to_terminal P hClosed hSecond)
  · exact Or.inl ⟨hFirstInput, hAlias⟩

#print axioms seed_is_original196
#print axioms terminal_is_original_bad
#print axioms two_switches_impossible
#print axioms necessary_switch_separation

end Agent107.FoldedTransducer.DepthTwoCountNineObstruction
