import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter
/-! The previously catalogued clock-10 band V=[10,6,2], in phase/rotation
[6,8,4], specialized to the actual original N76 frame schedule.
No new primitive bulk, finite physical cap, accepted First228 instance,
decimal Lychrel number or seed196 verdict is supplied. -/
namespace N228SpatialThreeBulk
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def phaseWords : List (List Nat) := [
  [6,8,4],
  [10,14,12],
  [2,10,6],
  [8,3,7],
  [16,6,14],
  [12,13,11],
  [6,8,4],
  [10,14,12],
  [10,6,2],
  [3,7,8],
  [6,14,16],
  [13,11,12],
  [8,4,6],
  [14,12,10],
  [10,6,2],
  [3,7,8],
  [14,16,6],
  [11,12,13],
  [4,6,8],
  [12,10,14],
  [6,2,10],
  [7,8,3],
  [14,16,6],
  [12,13,11],
  [6,8,4],
  [10,14,12],
  [2,10,6],
  [8,3,7],
  [16,6,14],
  [12,13,11],
  [6,8,4],
  [14,12,10],
  [10,6,2],
  [3,7,8],
  [6,14,16],
  [13,11,12],
  [8,4,6],
  [14,12,10],
  [6,2,10],
  [7,8,3],
  [14,16,6],
  [11,12,13],
  [4,6,8],
  [12,10,14],
  [6,2,10],
  [7,8,3],
  [16,6,14],
  [12,13,11],
  [6,8,4],
  [10,14,12],
  [2,10,6],
  [8,3,7],
  [16,6,14],
  [12,13,11],
  [8,4,6],
  [14,12,10],
  [10,6,2],
  [3,7,8],
  [6,14,16],
  [13,11,12],
  [8,4,6],
  [12,10,14],
  [6,2,10],
  [7,8,3],
  [14,16,6],
  [11,12,13],
  [4,6,8],
  [12,10,14],
  [6,2,10],
  [8,3,7],
  [16,6,14],
  [12,13,11],
  [6,8,4],
  [10,14,12],
  [2,10,6],
  [8,3,7],
  [6,14,16],
  [13,11,12],
  [8,4,6],
  [14,12,10],
  [10,6,2],
  [3,7,8],
  [6,14,16],
  [13,11,12],
  [4,6,8],
  [12,10,14],
  [6,2,10],
  [7,8,3],
  [14,16,6],
  [11,12,13],
  [4,6,8],
  [12,10,14],
  [2,10,6],
  [8,3,7],
  [16,6,14],
  [12,13,11],
  [6,8,4],
  [10,14,12],
  [2,10,6],
  [3,7,8],
  [6,14,16],
  [13,11,12],
  [8,4,6],
  [14,12,10],
  [10,6,2],
  [3,7,8],
  [6,14,16],
  [11,12,13],
  [4,6,8],
  [12,10,14],
  [6,2,10],
  [7,8,3],
  [14,16,6],
  [11,12,13]
]

def cell (t j : Nat) : Nat :=
  (phaseWords.getD (t%114) []).getD (j%3) 0

def word (t s : Nat) : List Nat :=
  [cell t s,cell t (s+1),cell t (s+2)]

def lowIn (t s : Nat) : Nat := cell t (s+2)/10
def highIn (t s : Nat) : Nat := cell t s/10
def lowDigit (t s : Nat) : Nat := (cell t s+lowIn t s)%10
def highDigit (t s : Nat) : Nat := (cell t s+highIn t (s+1))%10

def bulkWindow (t s : Nat) : List Nat :=
  let f := tableFrame (t%76)
  window (word t s) (lowIn t s) (highIn t s)
    [lowDigit t s]
    (if f.highLeft0.length=0 then [] else [highDigit t (s+2)])
    (if f.highLeft0.length=0 then [highDigit t s] else [])

def targetWindow (t s : Nat) : List Nat :=
  let f := tableFrame (t%76)
  (if f.move=0 then [] else [cell (t+1) (s+2)]) ++
    word (t+1) s ++ (if f.move=0 then [cell (t+1) s] else [])

def BulkFacts (t s : Nat) : Prop :=
  bounded (word t s) ∧ cell t s ≠ 9 ∧ lowIn t s ≤ 1 ∧ highIn t s ≤ 1 ∧
  exitCarry (word t s) (lowIn t s)=lowIn t s ∧
  exitCarry (word t s).reverse (highIn t s)=highIn t s ∧
  digits (word t s) (lowIn t s)=
    [lowDigit t s,lowDigit t (s+1),lowDigit t (s+2)] ∧
  (digits (word t s).reverse (highIn t s)).reverse=
    [highDigit t s,highDigit t (s+1),highDigit t (s+2)] ∧
  bulkWindow t s=targetWindow t s

private theorem checked_phases : ∀ t : Fin 228, ∀ s : Fin 3,
    BulkFacts t.val s.val := by
  unfold BulkFacts bounded
  decide +kernel

private theorem mod228_mod114 (t : Nat) : (t%228)%114=t%114 := by omega
private theorem mod228_mod76 (t : Nat) : (t%228)%76=t%76 := by omega

theorem actual_bulk_facts (t s : Nat) : BulkFacts t s := by
  have h := checked_phases ⟨t%228,Nat.mod_lt _ (by decide)⟩
    ⟨s%3,Nat.mod_lt _ (by decide)⟩
  simpa only [BulkFacts,bulkWindow,targetWindow,word,lowIn,highIn,
    lowDigit,highDigit,cell,Nat.add_mod,Nat.mod_mod,mod228_mod76,mod228_mod114] using h

theorem actual_clock_window (t s : Nat) :
    bulkWindow t s=targetWindow t s := (actual_bulk_facts t s).2.2.2.2.2.2.2.2

theorem actual_carry_closure (t s : Nat) :
    exitCarry (word t s) (lowIn t s)=lowIn t s ∧
    exitCarry (word t s).reverse (highIn t s)=highIn t s :=
  ⟨(actual_bulk_facts t s).2.2.2.2.1,(actual_bulk_facts t s).2.2.2.2.2.1⟩

theorem word_period114 (t s : Nat) : word (t+114) s=word t s := by
  simp [word,cell,Nat.add_mod]

theorem word_period228 (t s : Nat) : word (t+228) s=word t s := by
  simp [word,cell,Nat.add_mod]

theorem three_distinct_rotations :
    word 0 0=[6,8,4] ∧ word 0 1=[8,4,6] ∧ word 0 2=[4,6,8] := by
  decide +kernel

#print axioms actual_bulk_facts
#print axioms actual_clock_window
#print axioms actual_carry_closure
#print axioms word_period114
#print axioms word_period228
#print axioms three_distinct_rotations
end N228SpatialThreeBulk

