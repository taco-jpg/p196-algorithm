import P196.Boundaries.UniformCaps.UniformCapGluing.SixChecker

/-! Executable reference and fixed one-edge fixtures for a proposed
clamped228 seed heuristic. No cap, search completeness, or new obstruction
is claimed by these fixtures. -/
namespace N76RightDirect228Reference
open N76UniformCapGluing
open N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def expectedFrames : List CapFrame := [
  ⟨1,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨0,1,0,[0],[4],[],true,true,[1],[5],[],true,true,[],[2]⟩,
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩,
  ⟨0,0,0,[4],[1],[],true,true,[5],[2],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩,
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[17],[]⟩,
  ⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨0,1,0,[0],[6],[],true,true,[1],[7],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨0,1,0,[0],[2],[],true,true,[1],[3],[],true,true,[],[2]⟩,
  ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩,
  ⟨0,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩,
  ⟨0,0,1,[5],[],[5],false,true,[6],[],[5],true,true,[3],[]⟩,
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩,
  ⟨1,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩,
  ⟨0,0,0,[4],[3],[],true,true,[5],[4],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨0,1,0,[0],[0],[],true,true,[1],[1],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,1,[0],[4],[],true,true,[1],[5],[],true,true,[10],[]⟩,
  ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[9],[],false,true,[1],[0],[],true,true,[],[2]⟩,
  ⟨1,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩,
  ⟨0,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,1,[0],[5],[],true,true,[1],[6],[],true,true,[6],[]⟩,
  ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩,
  ⟨1,0,0,[4],[3],[],true,true,[5],[4],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩,
  ⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[17],[]⟩,
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[2]⟩,
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩,
  ⟨0,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨1,1,0,[0],[4],[],true,true,[1],[5],[],true,true,[],[5]⟩,
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[16],[]⟩,
  ⟨1,0,0,[4],[6],[],true,true,[5],[7],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[2]⟩,
  ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩,
  ⟨1,0,0,[4],[2],[],true,true,[5],[3],[],true,true,[],[5]⟩,
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[18],[]⟩,
  ⟨1,1,0,[0],[8],[],true,true,[1],[9],[],true,true,[],[2]⟩,
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩,
  ⟨1,0,0,[4],[4],[],true,true,[5],[5],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨1,1,0,[0],[5],[],true,true,[1],[6],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,1,[0],[5],[],true,true,[1],[6],[],true,true,[5],[]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,0,[0],[1],[],true,true,[1],[2],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],true,true,[6],[],[5],false,true,[],[10]⟩,
  ⟨0,1,0,[0],[3],[],true,true,[1],[4],[],true,true,[],[2]⟩,
  ⟨0,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩,
  ⟨1,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,1,[0],[9],[],true,true,[1],[0],[],false,true,[17],[]⟩,
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩,
  ⟨1,0,0,[4],[5],[],true,true,[5],[6],[],true,true,[],[5]⟩,
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨1,1,0,[0],[8],[],true,true,[1],[9],[],true,true,[],[5]⟩,
  ⟨1,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩,
  ⟨0,1,0,[0],[5],[],true,true,[1],[6],[],true,true,[],[2]⟩,
  ⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[13],[]⟩
]

/-- A source-bound implementation fixture for every actual literal phase. -/
theorem table_frame_fixture : ∀ i : Fin 76,
    tableFrame i.val = expectedFrames.getD i.val (tableFrame 0) := by
  decide +kernel

def projected (t : Nat) (R : List Nat) : List Nat :=
  let u := sixValue 0 t
  let v := sixValue 0 ((t+1)%228)
  let f := rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t) v
  ((frameWindow f ([u,u]++R)).drop (f.targetLeft.length+2)).take 17

def pointB (t : Nat) (R : List Nat) : Bool :=
  let u := sixValue 0 t
  let v := sixValue 0 ((t+1)%228)
  acceptB (rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t) v)
    ([u,u]++R) ([v,v]++projected t R)

def trajectory : Nat → Nat → List Nat → List (List Nat)
  | 0, _, R => [R]
  | n+1, t, R => R :: trajectory n (t+1) (projected t R)

def proposedRows (root : List Nat) : List (List Nat) :=
  (trajectory 228 0 root).take 228

def lexB : List Nat → List Nat → Bool
  | [], [] => false
  | [], _::_ => true
  | _::_, [] => false
  | a::A, b::B => if a=b then lexB A B else decide (a<b)

def candidateRowsB (rows : List (List Nat)) : Bool :=
  rightRowsB 0 rows &&
  rows.all (fun R => decide (R.length=17)) &&
  decide (rows.getD 0 [] ≠ rows.getD 114 []) &&
  (List.range 228).any
    (fun t => decide ((rows.getD t []).getD 0 0 ≠ sixValue 0 t)) &&
  lexB (rows.getD 0 []) (rows.getD 114 [])

def candidateSeedB (root : List Nat) : Bool :=
  candidateRowsB (proposedRows root)

theorem fixture0 :
    (projected 0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4], pointB 0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4]) =
      ([4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,6], true) := by
  decide +kernel

theorem fixture1 :
    (projected 0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13], pointB 0 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]) =
      ([4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,6], true) := by
  decide +kernel

theorem fixture2 :
    (projected 0 [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9], pointB 0 [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]) =
      ([12,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9], false) := by
  decide +kernel

theorem fixture3 :
    (projected 1 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4], pointB 1 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]) =
      ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8], true) := by
  decide +kernel

theorem fixture4 :
    (projected 5 [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9], pointB 5 [9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9]) =
      ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9], false) := by
  decide +kernel

theorem fixture5 :
    (projected 7 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4], pointB 7 [4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4]) =
      ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,10], true) := by
  decide +kernel

theorem fixture6 :
    (projected 22 [14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14], pointB 22 [14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]) =
      ([10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,6], true) := by
  decide +kernel

theorem fixture7 :
    (projected 227 [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10], pointB 227 [10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10]) =
      ([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,5], true) := by
  decide +kernel

#print axioms table_frame_fixture
#print axioms fixture0
#print axioms fixture1
#print axioms fixture2
#print axioms fixture3
#print axioms fixture4
#print axioms fixture5
#print axioms fixture6
#print axioms fixture7
end N76RightDirect228Reference
