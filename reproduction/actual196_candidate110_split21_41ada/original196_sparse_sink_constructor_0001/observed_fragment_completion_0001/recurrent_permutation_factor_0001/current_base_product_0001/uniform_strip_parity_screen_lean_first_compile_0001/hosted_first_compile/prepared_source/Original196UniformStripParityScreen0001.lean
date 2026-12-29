import P196.FoldedDFAMonitor.Original196Filter2ExactTailBridge0001

/- Source-only joint parity refinement.
   Bit A marks {1,9}; bit B marks {0,2,3,10,15}. This reuses the established
   parity-product method and the exact published filter2 transition table.
   It separates the25 long published forced words from all18 uniform-strip
   families, all six saved pairs, and every firstInput word. It states no
   Closed/Safe certificate, no particular graph projection, and no P196
   conclusion. The17 short forced words retain separate base obligations. -/
namespace Agent104.DFASafety.Original196UniformStripParityScreen0001

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def liftStep {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (letter : Nat) : α × (Bool × Bool) :=
  (step x.1 letter,
    (if letter = 1 ∨ letter = 9 then !x.2.1 else x.2.1,
     if letter = 0 ∨ letter = 2 ∨ letter = 3 ∨ letter = 10 ∨ letter = 15 then !x.2.2 else x.2.2))

def liftRun {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (word : List Nat) : α × (Bool × Bool) :=
  word.foldl (liftStep step) x

theorem projection {α : Type u} (step : α → Nat → α)
    (x : α × (Bool × Bool)) (word : List Nat) :
    (liftRun step x word).1 = word.foldl step x.1 := by
  induction word generalizing x with
  | nil => rfl
  | cons letter tail ih =>
      change (liftRun step (liftStep step x letter) tail).1 =
        tail.foldl step (step x.1 letter)
      exact ih (liftStep step x letter)

theorem old_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [7, 1, 13] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

/-- The six closed separation targets hold for every base transition function.
The base projection is unchanged; no result for fresh Horn or safety saturation
is assumed by any statement below. -/
theorem old_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [14, 3, 7] ≠
      liftRun step (q, (false, false)) [5, 17, 5] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

theorem old_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [11, 14, 11] ≠
      liftRun step (q, (false, false)) [11, 11, 0, 11] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change false = true at bitEquality
  cases bitEquality

theorem new_first_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [8, 1, 12] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

theorem new_second_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [16, 3, 5] ≠
      liftRun step (q, (false, false)) [5, 17, 9] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = false at bitEquality
  cases bitEquality

theorem new_third_alias_separated {α : Type u}
    (step : α → Nat → α) (q : α) :
    liftRun step (q, (false, false)) [11, 15, 0] ≠
      liftRun step (q, (false, false)) [11, 0, 0, 0] := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change false = true at bitEquality
  cases bitEquality

/-- This is the same block recurrence as the accepted pumped-clause source. -/
def blocks (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => blocks xs n ++ xs

def firstInput (n : Nat) : List Nat :=
  [7, 1] ++ blocks [13, 7, 1] n ++ [13]

private theorem first_blocks_preserve_bitB {α : Type u}
    (step : α → Nat → α) (n : Nat) (x : α × (Bool × Bool)) :
    (liftRun step x (blocks [13, 7, 1] n)).2.2 = x.2.2 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      change ((blocks [13, 7, 1] n ++ [13, 7, 1]).foldl (liftStep step) x).2.2 = x.2.2
      rw [List.foldl_append]
      change (liftRun step x (blocks [13, 7, 1] n)).2.2 = x.2.2
      exact ih x

theorem firstInput_bitB {α : Type u}
    (step : α → Nat → α) (q : α) (a b : Bool) (n : Nat) :
    (liftRun step (q, (a, b)) (firstInput n)).2.2 = b := by
  simp only [firstInput, liftRun, List.foldl_append]
  change (liftRun step
    (liftStep step (liftStep step (q, (a, b)) 7) 1)
    (blocks [13, 7, 1] n)).2.2 = b
  exact first_blocks_preserve_bitB step n _

/-- Every member of the current first-input family has no B-marked symbol,
while W has exactly one,10. The conclusion holds for arbitrary base transitions. -/
theorem first_family_separated {α : Type u}
    (step : α → Nat → α) (q : α) (n : Nat) :
    liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) (firstInput n) := by
  intro h
  have bitEquality := congrArg (fun x : α × (Bool × Bool) => x.2.2) h
  change true = (liftRun step (q, (false, false)) (firstInput n)).2.2 at bitEquality
  rw [firstInput_bitB step q false false n] at bitEquality
  cases bitEquality

/-- One audit endpoint covers all-word base projection, all six literal
separations, and the quantified first-family separation. It supplies
coordinate distinctions only; arbitrary accepting labels are unconstrained. -/
theorem refinement_facts {α : Type u} (step : α → Nat → α) (q : α) :
    (∀ (x : α × (Bool × Bool)) (word : List Nat),
      (liftRun step x word).1 = word.foldl step x.1) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [7, 1, 13]) ∧
    (liftRun step (q, (false, false)) [14, 3, 7] ≠
      liftRun step (q, (false, false)) [5, 17, 5]) ∧
    (liftRun step (q, (false, false)) [11, 14, 11] ≠
      liftRun step (q, (false, false)) [11, 11, 0, 11]) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [8, 1, 12]) ∧
    (liftRun step (q, (false, false)) [16, 3, 5] ≠
      liftRun step (q, (false, false)) [5, 17, 9]) ∧
    (liftRun step (q, (false, false)) [11, 15, 0] ≠
      liftRun step (q, (false, false)) [11, 0, 0, 0]) ∧
    (∀ n : Nat, liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) (firstInput n)) :=
  ⟨projection step, old_first_alias_separated step q,
   old_second_alias_separated step q, old_third_alias_separated step q,
   new_first_alias_separated step q, new_second_alias_separated step q,
   new_third_alias_separated step q, first_family_separated step q⟩



open Agent104.DFASafety.Original196Filter2ExactTailBridge0001

/-- Exact existing six-state A/B/identity action. -/
def phaseStep (state letter : Nat) : Nat :=
  if letter = 1 ∨ letter = 10 then [1, 0, 3, 2, 5, 4].getD state 0
  else if letter = 4 ∨ letter = 6 ∨ letter = 12 ∨ letter = 13 then
    [2, 4, 0, 5, 1, 3].getD state 0
  else state

def pairStep (state : Nat × Nat) (letter : Nat) : Nat × Nat :=
  (filter2Step state.1 letter, phaseStep state.2 letter)

abbrev Readout := (Nat × Nat) × (Bool × Bool)

def readout (word : List Nat) : Readout :=
  liftRun pairStep ((0, 0), (false, false)) word

structure WordSample where
  pairs : List Nat
  center : Option Nat
  deriving DecidableEq

/-- Seed followed by the exact41 entries of Fusion196.firstWords. -/
def forcedWords : List WordSample := [
  ⟨[7], some 18⟩,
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
  ⟨[15, 8, 15, 4, 7, 9, 7], none⟩,
  ⟨[6, 14, 14, 10, 11, 16, 16], some 14⟩,
  ⟨[13, 9, 10, 2, 4, 14, 14], some 10⟩,
  ⟨[4, 4, 1, 3, 6, 9, 10, 6], none⟩,
  ⟨[8, 8, 2, 6, 13, 9, 0, 13], none⟩,
  ⟨[16, 16, 4, 13, 6, 9, 2, 7], none⟩,
  ⟨[7, 14, 11, 8, 10, 15, 11, 9], some 14⟩,
  ⟨[15, 9, 3, 18, 1, 12, 4, 0], some 10⟩,
  ⟨[6, 5, 13, 12, 10, 4, 7, 4, 1], none⟩,
  ⟨[12, 11, 7, 6, 1, 9, 14, 8, 2], none⟩,
  ⟨[3, 5, 9, 13, 7, 11, 4, 13, 10], some 4⟩,
  ⟨[6, 11, 9, 6, 16, 2, 10, 7, 1], some 10⟩,
  ⟨[13, 2, 9, 14, 12, 6, 0, 15, 3], some 0⟩,
  ⟨[4, 6, 12, 4, 8, 9, 6, 6, 9, 3], none⟩,
  ⟨[8, 13, 4, 9, 16, 18, 12, 12, 18, 6], none⟩
]

def forcedWord (i : Fin 42) : WordSample :=
  forcedWords.getD i.val ⟨[], none⟩

structure StripSpec where
  front : List Nat
  letter : Nat
  back : List Nat
  fixedRepeats : Nat
  center : Option Nat
  deriving DecidableEq

/-- Exact case0..case17 front, letter, back, leftCount+rightCount and center. -/
def strips : List StripSpec := [
  ⟨[15], 0, [], 3, some 16⟩,
  ⟨[15], 1, [], 3, some 16⟩,
  ⟨[15], 2, [], 3, some 16⟩,
  ⟨[4, 11], 3, [], 3, some 14⟩,
  ⟨[4, 11], 4, [], 3, some 14⟩,
  ⟨[7], 5, [], 4, some 18⟩,
  ⟨[13, 7], 6, [], 3, none⟩,
  ⟨[6, 13], 7, [], 4, none⟩,
  ⟨[7], 8, [], 5, some 18⟩,
  ⟨[15], 9, [], 3, some 16⟩,
  ⟨[15], 10, [], 3, some 16⟩,
  ⟨[15], 11, [], 3, some 16⟩,
  ⟨[], 12, [4, 11], 3, some 14⟩,
  ⟨[], 13, [4, 11], 3, some 14⟩,
  ⟨[13, 7], 14, [], 3, none⟩,
  ⟨[13, 7], 15, [], 3, none⟩,
  ⟨[6, 13], 16, [], 3, none⟩,
  ⟨[1, 7, 11, 10], 17, [], 4, none⟩
]

def strip (j : Fin 18) : StripSpec :=
  strips.getD j.val ⟨[], 0, [], 0, none⟩

private theorem replicate_split (i j x : Nat) : List.replicate (i+j) x =
    List.replicate i x ++ List.replicate j x := by
  induction i with
  | zero => simp
  | succ i ih => simp only [Nat.succ_add, List.replicate_succ, ih, List.cons_append]

def familyWord (j : Fin 18) (n : Nat) : List Nat :=
  (strip j).front ++
    (List.replicate ((strip j).fixedRepeats + n) (strip j).letter ++ (strip j).back)

def familyStart (j : Fin 18) : Readout :=
  readout ((strip j).front ++ List.replicate (strip j).fixedRepeats (strip j).letter)

def familyReadout (j : Fin 18) (n : Nat) : Readout :=
  liftRun pairStep (familyStart j)
    (List.replicate n (strip j).letter ++ (strip j).back)

theorem literal_data_counts :
    forcedWords.length = 42 ∧ strips.length = 18 := by
  decide +kernel

theorem family_readout_eq (j : Fin 18) (n : Nat) :
    readout (familyWord j n) = familyReadout j n := by
  simp only [familyWord, familyReadout, familyStart, readout, liftRun,
    replicate_split, List.foldl_append]

/-- These18 complete coordinate states return after two copies of the
variable letter. The check covers filter36, phase6 and both new bits. -/
theorem all_family_double_steps :
    ∀ j : Fin 18,
      liftStep pairStep (liftStep pairStep (familyStart j) (strip j).letter)
        (strip j).letter = familyStart j := by
  decide +kernel

theorem family_period_two (j : Fin 18) (n : Nat) :
    familyReadout j (n + 2) = familyReadout j n := by
  unfold familyReadout
  rw [Nat.add_comm n 2, replicate_split]
  simp only [liftRun, List.foldl_append]
  change ((strip j).back).foldl (liftStep pairStep)
      ((List.replicate n (strip j).letter).foldl (liftStep pairStep)
        (liftStep pairStep
          (liftStep pairStep (familyStart j) (strip j).letter) (strip j).letter)) =
    ((strip j).back).foldl (liftStep pairStep)
      ((List.replicate n (strip j).letter).foldl (liftStep pairStep) (familyStart j))
  rw [all_family_double_steps j]

/-- All25 long published forced words, all18 strips, both parameter
parities, and exact matching centers are checked in this finite basis. -/
theorem screened_basis :
    ∀ (i : Fin 42) (j : Fin 18),
      5 ≤ (forcedWord i).pairs.length →
      (forcedWord i).center = (strip j).center →
      readout (forcedWord i).pairs ≠ familyReadout j 0 ∧
      readout (forcedWord i).pairs ≠ familyReadout j 1 := by
  decide +kernel

theorem screened_all_parameters (i : Fin 42) (j : Fin 18) (n : Nat)
    (hlen : 5 ≤ (forcedWord i).pairs.length)
    (hcenter : (forcedWord i).center = (strip j).center) :
    readout (forcedWord i).pairs ≠ readout (familyWord j n) := by
  have hb := screened_basis i j hlen hcenter
  have hp : ∀ k : Nat,
      (readout (forcedWord i).pairs ≠ familyReadout j k) ∧
      (readout (forcedWord i).pairs ≠ familyReadout j (k + 1)) := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih =>
        constructor
        · exact ih.2
        · change readout (forcedWord i).pairs ≠ familyReadout j (k + 2)
          rw [family_period_two]
          exact ih.1
  rw [family_readout_eq]
  exact (hp n).1

/-- This is the exact interface for a concrete candidate readout.
It does not assert that a particular numeric table satisfies the interface. -/
theorem any_reconstruction_separates {α : Type u}
    (run : List Nat → α) (observe : α → Readout)
    (hobserve : ∀ word : List Nat, observe (run word) = readout word)
    (i : Fin 42) (j : Fin 18) (n : Nat)
    (hlen : 5 ≤ (forcedWord i).pairs.length)
    (hcenter : (forcedWord i).center = (strip j).center) :
    run (forcedWord i).pairs ≠ run (familyWord j n) := by
  intro h
  have he := congrArg observe h
  rw [hobserve, hobserve] at he
  exact screened_all_parameters i j n hlen hcenter he

/-- Parity of an arbitrary single Boolean letter marker. -/
def markedParity (mark : Nat → Bool) (word : List Nat) : Bool :=
  word.foldl (fun bit letter => Bool.xor bit (mark letter)) false

private theorem bxAssoc (a b c : Bool) :
    Bool.xor (Bool.xor a b) c = Bool.xor a (Bool.xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bxComm (a b : Bool) : Bool.xor a b = Bool.xor b a := by
  cases a <;> cases b <;> rfl

private theorem bxLeftComm (a b c : Bool) :
    Bool.xor a (Bool.xor b c) = Bool.xor b (Bool.xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bxSelf (a : Bool) : Bool.xor a a = false := by
  cases a <;> rfl

private theorem bxCancel (a b : Bool) :
    Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem bxFalse (a : Bool) : Bool.xor a false = a := by
  cases a <;> rfl

private theorem falseBx (a : Bool) : Bool.xor false a = a := by
  cases a <;> rfl

private theorem xor_of_ne {a b : Bool} (h : a ≠ b) :
    Bool.xor a b = true := by
  cases a <;> cases b
  · exact False.elim (h rfl)
  · rfl
  · rfl
  · exact False.elim (h rfl)

/-- Published orbit step32, Letters.case6, parameter1. -/
private theorem linear_identity_0 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [16, 16, 4, 13, 6, 9, 2, 7])
      (markedParity mark [13, 7, 6, 6, 6, 6]) =
      markedParity mark [2, 4, 6, 9] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step21, Letters.case17, parameter1. -/
private theorem linear_identity_1 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [4, 4, 9, 17, 11, 11])
      (markedParity mark [1, 7, 11, 10, 17, 17, 17, 17, 17]) =
      markedParity mark [1, 7, 9, 10, 11] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step40, Letters.case17, parameter0. -/
private theorem linear_identity_2 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [4, 6, 12, 4, 8, 9, 6, 6, 9, 3])
      (markedParity mark [1, 7, 11, 10, 17, 17, 17, 17]) =
      markedParity mark [1, 3, 6, 7, 8, 10, 11, 12] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step27, Letters.case6, parameter1. -/
private theorem linear_identity_3 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [15, 8, 15, 4, 7, 9, 7])
      (markedParity mark [13, 7, 6, 6, 6, 6]) =
      markedParity mark [4, 7, 8, 9, 13] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step40, Letters.case6, parameter0. -/
private theorem linear_identity_4 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [4, 6, 12, 4, 8, 9, 6, 6, 9, 3])
      (markedParity mark [13, 7, 6, 6, 6]) =
      markedParity mark [3, 7, 8, 12, 13] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step22, Letters.case17, parameter0. -/
private theorem linear_identity_5 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [8, 9, 9, 15, 4, 4])
      (markedParity mark [1, 7, 11, 10, 17, 17, 17, 17]) =
      markedParity mark [1, 7, 8, 10, 11, 15] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Published orbit step18, Letters.case17, parameter0. -/
private theorem linear_identity_6 (mark : Nat → Bool) :
    Bool.xor (markedParity mark [15, 13, 9, 13, 2])
      (markedParity mark [1, 7, 11, 10, 17, 17, 17, 17]) =
      markedParity mark [1, 2, 7, 9, 10, 11, 15] := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Seven source-derived differences have odd cardinality and XOR to zero.
The proof is symbolic in the marker; it does not enumerate masks. -/
private theorem odd_linear_relation (mark : Nat → Bool) :
    Bool.xor (markedParity mark [2, 4, 6, 9]) (Bool.xor (markedParity mark [1, 7, 9, 10, 11]) (Bool.xor (markedParity mark [1, 3, 6, 7, 8, 10, 11, 12]) (Bool.xor (markedParity mark [4, 7, 8, 9, 13]) (Bool.xor (markedParity mark [3, 7, 8, 12, 13]) (Bool.xor (markedParity mark [1, 7, 8, 10, 11, 15]) (markedParity mark [1, 2, 7, 9, 10, 11, 15])))))) = false := by
  simp only [markedParity, List.foldl, bxAssoc, bxComm, bxLeftComm, bxSelf, bxCancel, bxFalse, falseBx]

/-- Seven explicit long-word pairs from the exact published orbit/strip data. -/
def lowerBoundPairs : List (List Nat × List Nat) := [
  ([16, 16, 4, 13, 6, 9, 2, 7], [13, 7, 6, 6, 6, 6]),
  ([4, 4, 9, 17, 11, 11], [1, 7, 11, 10, 17, 17, 17, 17, 17]),
  ([4, 6, 12, 4, 8, 9, 6, 6, 9, 3], [1, 7, 11, 10, 17, 17, 17, 17]),
  ([15, 8, 15, 4, 7, 9, 7], [13, 7, 6, 6, 6, 6]),
  ([4, 6, 12, 4, 8, 9, 6, 6, 9, 3], [13, 7, 6, 6, 6]),
  ([8, 9, 9, 15, 4, 4], [1, 7, 11, 10, 17, 17, 17, 17]),
  ([15, 13, 9, 13, 2], [1, 7, 11, 10, 17, 17, 17, 17])
]

def lowerBoundPair (i : Fin 7) : List Nat × List Nat :=
  lowerBoundPairs.getD i.val ([], [])

/-- The existing filter/phase coordinates coincide on all seven pairs.
A singleton marker at symbol5 also coincides on every pair. -/
theorem lower_bound_coordinates :
    ∀ i : Fin 7,
      5 ≤ (lowerBoundPair i).1.length ∧
      5 ≤ (lowerBoundPair i).2.length ∧
      (readout (lowerBoundPair i).1).1 = (readout (lowerBoundPair i).2).1 ∧
      markedParity (fun q => decide (q = 5)) (lowerBoundPair i).1 =
        markedParity (fun q => decide (q = 5)) (lowerBoundPair i).2 := by
  decide +kernel

def OneMarkerTailBasis (mark : Nat → Bool) : Prop :=
  (markedParity mark [16, 16, 4, 13, 6, 9, 2, 7] ≠
    markedParity mark [13, 7, 6, 6, 6, 6]) ∧
  (markedParity mark [4, 4, 9, 17, 11, 11] ≠
    markedParity mark [1, 7, 11, 10, 17, 17, 17, 17, 17]) ∧
  (markedParity mark [4, 6, 12, 4, 8, 9, 6, 6, 9, 3] ≠
    markedParity mark [1, 7, 11, 10, 17, 17, 17, 17]) ∧
  (markedParity mark [15, 8, 15, 4, 7, 9, 7] ≠
    markedParity mark [13, 7, 6, 6, 6, 6]) ∧
  (markedParity mark [4, 6, 12, 4, 8, 9, 6, 6, 9, 3] ≠
    markedParity mark [13, 7, 6, 6, 6]) ∧
  (markedParity mark [8, 9, 9, 15, 4, 4] ≠
    markedParity mark [1, 7, 11, 10, 17, 17, 17, 17]) ∧
  (markedParity mark [15, 13, 9, 13, 2] ≠
    markedParity mark [1, 7, 11, 10, 17, 17, 17, 17])

/-- No one Boolean parity coordinate can separate even this seven-member
subset of the screened tail families. This is a method-relative lower bound,
not an assertion that every finite DFA needs two parity coordinates. -/
theorem no_one_marker_tail_basis (mark : Nat → Bool) :
    ¬ OneMarkerTailBasis mark := by
  intro h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hd0 := xor_of_ne h0
  rw [linear_identity_0 mark] at hd0
  have hd1 := xor_of_ne h1
  rw [linear_identity_1 mark] at hd1
  have hd2 := xor_of_ne h2
  rw [linear_identity_2 mark] at hd2
  have hd3 := xor_of_ne h3
  rw [linear_identity_3 mark] at hd3
  have hd4 := xor_of_ne h4
  rw [linear_identity_4 mark] at hd4
  have hd5 := xor_of_ne h5
  rw [linear_identity_5 mark] at hd5
  have hd6 := xor_of_ne h6
  rw [linear_identity_6 mark] at hd6
  have hc := odd_linear_relation mark
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6] at hc
  change true = false at hc
  cases hc

/-- One parity added to the exact existing filter/phase readout cannot
separate all seven pairs, even though the pairs are all long and center-none. -/
theorem no_single_marker_for_screen (mark : Nat → Bool) :
    ¬ (∀ i : Fin 7,
      ((readout (lowerBoundPair i).1).1, markedParity mark (lowerBoundPair i).1) ≠
      ((readout (lowerBoundPair i).2).1, markedParity mark (lowerBoundPair i).2)) := by
  intro h
  have hm (i : Fin 7) :
      markedParity mark (lowerBoundPair i).1 ≠
        markedParity mark (lowerBoundPair i).2 := by
    intro he
    exact h i (Prod.ext (lower_bound_coordinates i).2.2.1 he)
  exact no_one_marker_tail_basis mark
    ⟨hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6⟩

/-- Preserving singleton{5} as one of two bits leaves the same obstruction,
for every possible choice of the other Boolean letter marker. -/
theorem no_fixed_five_plus_one_marker_for_screen (mark : Nat → Bool) :
    ¬ (∀ i : Fin 7,
      ((readout (lowerBoundPair i).1).1,
        (markedParity (fun q => decide (q = 5)) (lowerBoundPair i).1,
          markedParity mark (lowerBoundPair i).1)) ≠
      ((readout (lowerBoundPair i).2).1,
        (markedParity (fun q => decide (q = 5)) (lowerBoundPair i).2,
          markedParity mark (lowerBoundPair i).2))) := by
  intro h
  have hm (i : Fin 7) :
      markedParity mark (lowerBoundPair i).1 ≠
        markedParity mark (lowerBoundPair i).2 := by
    intro he
    exact h i (Prod.ext (lower_bound_coordinates i).2.2.1
      (Prod.ext (lower_bound_coordinates i).2.2.2 he))
  exact no_one_marker_tail_basis mark
    ⟨hm 0, hm 1, hm 2, hm 3, hm 4, hm 5, hm 6⟩

/-- One endpoint covers the arbitrary-base projection and six saved pairs,
the complete firstInput family, every parameter of all18 screened strips
against the25 long published forced words, and the one-marker lower bound.
No property of accepting labels, Horn saturation, or a concrete table is
inferred from these coordinate facts. -/
theorem aggregate_screen_facts {α : Type u} (step : α → Nat → α) (q : α) :
    ((∀ (x : α × (Bool × Bool)) (word : List Nat),
      (liftRun step x word).1 = word.foldl step x.1) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [7, 1, 13]) ∧
    (liftRun step (q, (false, false)) [14, 3, 7] ≠
      liftRun step (q, (false, false)) [5, 17, 5]) ∧
    (liftRun step (q, (false, false)) [11, 14, 11] ≠
      liftRun step (q, (false, false)) [11, 11, 0, 11]) ∧
    (liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) [8, 1, 12]) ∧
    (liftRun step (q, (false, false)) [16, 3, 5] ≠
      liftRun step (q, (false, false)) [5, 17, 9]) ∧
    (liftRun step (q, (false, false)) [11, 15, 0] ≠
      liftRun step (q, (false, false)) [11, 0, 0, 0]) ∧
    (∀ n : Nat, liftRun step (q, (false, false)) [5, 10, 7, 4] ≠
      liftRun step (q, (false, false)) (firstInput n))) ∧
    (∀ (i : Fin 42) (j : Fin 18) (n : Nat),
      5 ≤ (forcedWord i).pairs.length →
      (forcedWord i).center = (strip j).center →
      readout (forcedWord i).pairs ≠ readout (familyWord j n)) ∧
    (∀ i : Fin 7,
      5 ≤ (lowerBoundPair i).1.length ∧
      5 ≤ (lowerBoundPair i).2.length ∧
      (readout (lowerBoundPair i).1).1 = (readout (lowerBoundPair i).2).1 ∧
      markedParity (fun q => decide (q = 5)) (lowerBoundPair i).1 =
        markedParity (fun q => decide (q = 5)) (lowerBoundPair i).2) ∧
    (∀ mark : Nat → Bool, ¬ OneMarkerTailBasis mark) ∧
    (∀ mark : Nat → Bool, ¬ (∀ i : Fin 7,
      ((readout (lowerBoundPair i).1).1, markedParity mark (lowerBoundPair i).1) ≠
      ((readout (lowerBoundPair i).2).1, markedParity mark (lowerBoundPair i).2))) ∧
    (∀ mark : Nat → Bool, ¬ (∀ i : Fin 7,
      ((readout (lowerBoundPair i).1).1,
        (markedParity (fun q => decide (q = 5)) (lowerBoundPair i).1,
          markedParity mark (lowerBoundPair i).1)) ≠
      ((readout (lowerBoundPair i).2).1,
        (markedParity (fun q => decide (q = 5)) (lowerBoundPair i).2,
          markedParity mark (lowerBoundPair i).2)))) :=
  ⟨refinement_facts step q, screened_all_parameters, lower_bound_coordinates,
   no_one_marker_tail_basis, no_single_marker_for_screen,
   no_fixed_five_plus_one_marker_for_screen⟩

#print axioms aggregate_screen_facts
end Agent104.DFASafety.Original196UniformStripParityScreen0001
