"""Bind each integer of the plain DFA and each residual annotation into Lean."""
from pathlib import Path
import json
labels=json.loads(Path("filter528-labels.json").read_text())
n, *rows = Path("filter528.dfa").read_text().splitlines()
assert int(n)==len(rows)==len(labels)==30
rows=[list(map(int,r.split())) for r in rows]
assert all(len(r)==20 and r[0] in (0,2047) and all(0<=i<30 for i in r[1:]) for r in rows)
compact=lambda x:json.dumps(x,separators=(',',':'))
print("""import GuardRows
namespace Fusion196.Image
open Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

abbrev Rule := Nat × List Nat

def group (n : Nat) (ws : List (List Nat)) : List Rule := ws.map (fun w => (n,w))
def rules := group 3 deny3 ++ group 11 deny11 ++ group 10 deny10 ++ group 9 deny9

def reduceOne (x : Nat) : Rule → Option Rule
  | (n,[]) => some (n-1,[])
  | (n,a::xs) => if a=x then some (n-1,xs) else none

def derive (x : Nat) (rs : List Rule) := rs.filterMap (reduceOne x)
def labels : List (List Rule) := [""")
print(',\n'.join('  ['+','.join('('+str(n)+','+compact(p)+')' for n,p in rr)+']' for rr in labels)+']')
print('def rows : List (List Nat) := [')
print(',\n'.join('  '+compact(r) for r in rows)+']')
print("""
def obs (i : Fin 30) := labels.getD i.val []
def cell (i : Fin 30) (j : Nat) := (rows.getD i.val []).getD j 9
def filter528 : DFA 30 where
  positive := by decide
  step := fun i x => ⟨cell i (x+1) % 30, Nat.mod_lt _ (by decide)⟩
  final := fun i _ => decide (cell i 0 = 2047)

theorem origin : obs filter528.start = rules := by decide +kernel
theorem transitions : ∀ i : Fin 30, ∀ x : Fin 19,
    cell i (x.val+1) < 30 ∧
    obs (filter528.step i x.val) = derive x.val (obs i) := by
  decide +kernel

theorem masks : ∀ i : Fin 30, (cell i 0 = 2047 ∨ cell i 0 = 0) ∧
    (filter528.final i none = true ↔ (0,[]) ∉ obs i) := by decide +kernel

#print axioms origin
#print axioms transitions
#print axioms masks
end Fusion196.Image""")
