from pathlib import Path
from micro import table
import json
states,rows=table()
expected=[(),'pass',(1,),(2,),(3,),(10,),(1,0),(1,1),(1,8),'reject',(2,16),(3,6),(10,9),(1,0,12),(1,0,16)]
assert states==expected
print("""import ShortGuard
namespace Fusion196.Forward
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 120000

def microRows : List (List Nat) := [""")
print(',\n'.join('  '+json.dumps(r,separators=(',',':')) for r in rows)+']')
print("""
def mCell (i : Fin 15) (x : Nat) := (microRows.getD i.val []).getD x 1
def mEnd (i : Fin 15) (c : Option Nat) :=
  decide (i ≠ 9 ∧ (i=7 → c ≠ some 6) ∧ (i=12 → c ≠ some 2) ∧
    (i=13 → c ≠ none) ∧ (i=14 → c ≠ some 16))

def micro : DFA 15 where
  positive := by decide
  step := fun i x => ⟨mCell i (x+1) % 15, Nat.mod_lt _ (by decide)⟩
  final := mEnd

def slot : Option Nat → Nat
  | none => 0
  | some x => x/2+1

theorem micro_masks : ∀ i : Fin 15, mCell i 0 < 2048 ∧
    ∀ c ∈ ends, (micro.final i c = true ↔ mCell i 0 / 2^(slot c) % 2 = 1) := by decide +kernel

theorem micro_range : ∀ i : Fin 15, ∀ x : Fin 19, mCell i (x.val+1)<15 := by decide +kernel

def firstState (x : Nat) : Fin 15 :=
  if x=1 then 2 else if x=2 then 3 else if x=3 then 4 else if x=10 then 5 else 1

def secondState (x y : Nat) : Fin 15 :=
  if x=1 ∧ 10<y then 9 else if x=1 ∧ y=0 then 6 else if x=1 ∧ y=1 then 7
  else if x=1 ∧ y=8 then 8 else if x=2 ∧ y=16 then 10 else if x=3 ∧ y=6 then 11
  else if x=10 ∧ y=9 then 12 else 1

def forbidden3 (x y z : Nat) : Prop :=
  (x=1 ∧ 10<y) ∨ (x=1 ∧ y=1 ∧ 10<z) ∨ (x=1 ∧ y=8 ∧ z=5) ∨
  (x=3 ∧ y=6 ∧ z=17) ∨ (x=2 ∧ y=16 ∧ z=10)

instance (x y z : Nat) : Decidable (forbidden3 x y z) := by unfold forbidden3; infer_instance

def thirdState (x y z : Nat) : Fin 15 :=
  if forbidden3 x y z then 9 else
  if x=1 ∧ y=0 ∧ z=12 then 13 else if x=1 ∧ y=0 ∧ z=16 then 14 else 1

theorem start1 : ∀ x : Fin 19, micro.step micro.start x.val = firstState x.val := by
  decide +kernel

theorem start2 : ∀ x y : Fin 19,
    micro.step (firstState x.val) y.val = secondState x.val y.val := by
  decide +kernel

private theorem third1 : ∀ y z : Fin 19,
    micro.step (secondState 1 y.val) z.val = thirdState 1 y.val z.val := by decide +kernel

private theorem third2 : ∀ y z : Fin 19,
    micro.step (secondState 2 y.val) z.val = thirdState 2 y.val z.val := by decide +kernel

private theorem third3 : ∀ y z : Fin 19,
    micro.step (secondState 3 y.val) z.val = thirdState 3 y.val z.val := by decide +kernel

private theorem third10 : ∀ y z : Fin 19,
    micro.step (secondState 10 y.val) z.val = thirdState 10 y.val z.val := by decide +kernel

theorem start3 (x y z : Fin 19) :
    micro.step (secondState x.val y.val) z.val = thirdState x.val y.val z.val := by
  by_cases a : x.val = 1
  · rw [a]; exact third1 y z
  by_cases b : x.val = 2
  · rw [b]; exact third2 y z
  by_cases c : x.val = 3
  · rw [c]; exact third3 y z
  by_cases d : x.val = 10
  · rw [d]; exact third10 y z
  simp only [secondState,thirdState,forbidden3,a,b,c,d,false_and,false_or,if_false]
  exact (show ∀ w : Fin 19, micro.step 1 w.val = 1 by decide +kernel) z

theorem tailCells : ∀ x : Fin 19, micro.step 1 x.val = 1 ∧ micro.step 9 x.val = 9 ∧
    micro.step 13 x.val = 1 ∧ micro.step 14 x.val = 1 := by decide +kernel

#print axioms micro_masks
#print axioms micro_range
#print axioms start1
#print axioms start2
#print axioms start3
#print axioms tailCells
end Fusion196.Forward""")
