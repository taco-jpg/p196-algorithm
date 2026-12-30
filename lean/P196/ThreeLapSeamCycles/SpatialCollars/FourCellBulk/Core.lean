import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

/-! An exact specialization of the existing period-four bulk mechanism to the
original N76 high alignment and crop schedule. The primitive mixed-clock
bulk is credited to PaperBulkExamples.cycle4A (reflected orientation here).
This file verifies the actual recursive normalizers and the complete cyclic
bulk windows at all76 phases, hence at every228 phase including227to0.
It does not supply either physical finite cap, a full First228 witness,
an exhaustive bulk classification, or a decimal Lychrel instance. -/
namespace N228SpatialFourBulk
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The phase-zero spatial row is [7,17,11,1]. The76 clock/crop phases below
are literal shifts of its eight emitted rows, rather than free carry data. -/
def phaseWords : List (List Nat) := [
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [11,1,7,17],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [10,3,8,15],
  [1,7,17,11],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [3,8,15,10],
  [7,17,11,1],
  [8,15,10,3],
  [17,11,1,7],
  [15,10,3,8],
  [11,1,7,17],
  [10,3,8,15]
]

def cell (t j : Nat) : Nat := (phaseWords.getD (t%76) []).getD (j%4) 0

def word (t s : Nat) : List Nat :=
  [cell t s,cell t (s+1),cell t (s+2),cell t (s+3)]

def lowIn (t s : Nat) : Nat := cell t (s+3)/10

def highIn (t s : Nat) : Nat := cell t s/10

def lowDigit (t s : Nat) : Nat := (cell t s+lowIn t s)%10

def highDigit (t s : Nat) : Nat := (cell t s+highIn t (s+1))%10

/-- Actual two-sided schoolbook window with periodic continuation at its
four-cell cut. The high alignment is read from the original tableFrame. -/
def bulkWindow (t s : Nat) : List Nat :=
  let f := tableFrame (t%76)
  window (word t s) (lowIn t s) (highIn t s)
    [lowDigit t s]
    (if f.highLeft0.length=0 then [] else [highDigit t (s+3)])
    (if f.highLeft0.length=0 then [highDigit t s] else [])

/-- The full five-column target, with the original crop direction retained. -/
def targetWindow (t s : Nat) : List Nat :=
  let f := tableFrame (t%76)
  (if f.move=0 then [] else [cell (t+1) (s+3)]) ++
    word (t+1) s ++ (if f.move=0 then [cell (t+1) s] else [])

def BulkFacts (t s : Nat) : Prop :=
  bounded (word t s) ∧ cell t s ≠ 9 ∧ lowIn t s ≤ 1 ∧ highIn t s ≤ 1 ∧
  exitCarry (word t s) (lowIn t s)=lowIn t s ∧
  exitCarry (word t s).reverse (highIn t s)=highIn t s ∧
  digits (word t s) (lowIn t s)=
    [lowDigit t s,lowDigit t (s+1),lowDigit t (s+2),lowDigit t (s+3)] ∧
  (digits (word t s).reverse (highIn t s)).reverse=
    [highDigit t s,highDigit t (s+1),highDigit t (s+2),highDigit t (s+3)] ∧
  bulkWindow t s=targetWindow t s

private theorem checked_phases : ∀ t : Fin 76, ∀ s : Fin 4,
    BulkFacts t.val s.val := by
  unfold BulkFacts bounded
  decide +kernel

/-- Every natural time, every spatial cut, actual recursive normalization,
closed cyclic carries, and the entire original-clock cropped bulk window. -/
theorem actual_bulk_facts (t s : Nat) : BulkFacts t s := by
  have h := checked_phases ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩
  simpa only [BulkFacts,bulkWindow,targetWindow,word,lowIn,highIn,lowDigit,
    highDigit,cell,Nat.add_mod,Nat.mod_mod] using h

theorem actual_clock_window (t s : Nat) :
    bulkWindow t s=targetWindow t s := (actual_bulk_facts t s).2.2.2.2.2.2.2.2

theorem actual_carry_closure (t s : Nat) :
    exitCarry (word t s) (lowIn t s)=lowIn t s ∧
    exitCarry (word t s).reverse (highIn t s)=highIn t s :=
  ⟨(actual_bulk_facts t s).2.2.2.2.1,(actual_bulk_facts t s).2.2.2.2.2.1⟩

theorem word_period76 (t s : Nat) : word (t+76) s=word t s := by
  simp [word,cell,Nat.add_mod]

theorem word_period228 (t s : Nat) : word (t+228) s=word t s := by
  simp [word,cell,Nat.add_mod]

theorem four_distinct_rotations :
    word 0 0=[7,17,11,1] ∧ word 0 1=[17,11,1,7] ∧
    word 0 2=[11,1,7,17] ∧ word 0 3=[1,7,17,11] := by
  decide +kernel

#print axioms actual_bulk_facts
#print axioms actual_clock_window
#print axioms actual_carry_closure
#print axioms word_period76
#print axioms word_period228
#print axioms four_distinct_rotations
end N228SpatialFourBulk
