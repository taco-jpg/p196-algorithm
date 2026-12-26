import P196.W20ScalarT240.Terminal31N12GoodLateTrees
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal36N12ZeroEighthTrees
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

/-- Explicit finite existential decision for the Std-only import environment. -/
local instance (p : Fin 6 → Prop) [DecidablePred p] : Decidable (∃ d : Fin 6, p d) := by
  if h0 : p 0 then exact isTrue ⟨0,h0⟩
  else if h1 : p 1 then exact isTrue ⟨1,h1⟩
  else if h2 : p 2 then exact isTrue ⟨2,h2⟩
  else if h3 : p 3 then exact isTrue ⟨3,h3⟩
  else if h4 : p 4 then exact isTrue ⟨4,h4⟩
  else if h5 : p 5 then exact isTrue ⟨5,h5⟩
  else
    exact isFalse (by
      rintro ⟨⟨d,hd⟩,hp⟩
      have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0 hp
      · exact h1 hp
      · exact h2 hp
      · exact h3 hp
      · exact h4 hp
      · exact h5 hp)

def label (d : Fin 6) : Nat := [7,8,9,10,17,18].getD d.val 0

def targetDepth (s : Nat) : Nat :=
  if s≤48 then 4 else if s≤52 then 3 else 2

def targetGuard (s : Nat) (q : List Nat) : Bool :=
  decide (headDigit q∈headDomain s) &&
  (if s<45 then true else decide (q.take (targetDepth s)∈Terminal53.terminalDomain s)) &&
  (if s=45 then decide (q.take 4=[4,5,12,14]) else true) &&
  (if s=53 then decide (q.getD 2 0≠6) else true)

def tree36 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node .empty [13,17,3,1,15,15,0,7] .empty)
  | 1 => (.node .empty [13,17,3,1,15,15,0,8] .empty)
  | 2 => (.node .empty [13,17,3,1,15,15,0,9] .empty)
  | 3 => (.node .empty [13,17,3,1,15,15,0,10] .empty)
  | 4 => (.node .empty [13,17,3,1,15,15,0,17] .empty)
  | 5 => (.node .empty [13,17,3,1,15,15,0,18] .empty)
  | _ => .empty
def at36 (d : Fin 6) : List (List Nat) := members (tree36 d)

def tree37 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node .empty [12,11,4,7,12,6,7] .empty)
  | 1 => (.node .empty [12,11,4,7,12,6,8] .empty)
  | 2 => (.node (.node .empty [12,11,4,7,12,6,9] .empty) [12,11,4,7,12,6,10] .empty)
  | 3 => (.node .empty [12,11,4,7,12,6,1] .empty)
  | 4 => (.node .empty [12,11,4,7,12,6,8] .empty)
  | 5 => (.node .empty [12,11,4,7,12,6,9] .empty)
  | _ => .empty
def at37 (d : Fin 6) : List (List Nat) := members (tree37 d)

def tree38 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node .empty [6,3,9,15,4,13,14] .empty) [6,3,9,15,4,13,15] .empty)
  | 1 => (.node (.node .empty [6,3,9,15,4,13,16] .empty) [6,3,9,15,4,13,17] .empty)
  | 2 => (.node (.node (.node .empty [6,3,9,15,4,13,18] .empty) [6,3,9,15,4,14,0] .empty) [6,3,9,15,4,14,1] (.node .empty [6,3,9,15,4,14,9] .empty))
  | 3 => (.node (.node .empty [6,3,9,15,4,13,2] .empty) [6,3,9,15,4,13,3] .empty)
  | 4 => (.node (.node .empty [6,3,9,15,4,13,16] .empty) [6,3,9,15,4,13,17] .empty)
  | 5 => (.node (.node .empty [6,3,9,15,4,13,18] .empty) [6,3,9,15,4,14,9] .empty)
  | _ => .empty
def at38 (d : Fin 6) : List (List Nat) := members (tree38 d)

def tree39 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node .empty [10,9,13,5,10,8,9] .empty) [10,9,13,5,10,8,10] .empty)
  | 1 => (.node (.node .empty [10,9,13,5,10,8,11] .empty) [10,9,13,5,10,8,12] .empty)
  | 2 => (.node (.node (.node .empty [10,9,13,5,10,8,13] .empty) [10,9,13,5,10,9,4] .empty) [10,9,13,5,10,9,5] (.node .empty [10,9,13,5,10,9,6] .empty))
  | 3 => (.node (.node .empty [10,9,13,5,10,8,6] .empty) [10,9,13,5,10,8,7] .empty)
  | 4 => (.node (.node .empty [10,9,13,5,10,8,11] .empty) [10,9,13,5,10,8,12] .empty)
  | 5 => (.node (.node .empty [10,9,13,5,10,8,13] .empty) [10,9,13,5,10,9,4] (.node .empty [10,9,13,5,10,9,5] .empty))
  | _ => .empty
def at39 (d : Fin 6) : List (List Nat) := members (tree39 d)

def tree40 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [2,0,7,12,0,17,18] .empty) [2,0,7,12,0,18,0] .empty) [2,0,7,12,0,18,1] (.node .empty [2,0,7,12,0,18,9] .empty))
  | 1 => (.node (.node (.node .empty [2,0,7,12,0,18,2] .empty) [2,0,7,12,0,18,3] .empty) [2,0,7,12,0,18,4] (.node .empty [2,0,7,12,0,18,5] .empty))
  | 2 => (.node (.node (.node (.node .empty [2,0,7,12,0,9,9] .empty) [2,0,7,12,0,9,10] .empty) [2,0,7,12,0,9,11] (.node .empty [2,0,7,12,0,9,12] .empty)) [2,0,7,12,0,9,13] (.node (.node .empty [2,0,7,12,0,9,14] .empty) [2,0,7,12,0,18,6] (.node .empty [2,0,7,12,0,18,7] .empty)))
  | 3 => (.node (.node (.node .empty [2,0,7,12,0,17,12] .empty) [2,0,7,12,0,17,13] .empty) [2,0,7,12,0,17,14] (.node .empty [2,0,7,12,0,17,15] .empty))
  | 4 => (.node (.node (.node .empty [2,0,7,12,0,18,2] .empty) [2,0,7,12,0,18,3] .empty) [2,0,7,12,0,18,4] (.node .empty [2,0,7,12,0,18,5] .empty))
  | 5 => (.node (.node (.node .empty [2,0,7,12,0,9,9] .empty) [2,0,7,12,0,9,10] (.node .empty [2,0,7,12,0,9,11] .empty)) [2,0,7,12,0,9,12] (.node (.node .empty [2,0,7,12,0,18,6] .empty) [2,0,7,12,0,18,7] .empty))
  | _ => .empty
def at40 (d : Fin 6) : List (List Nat) := members (tree40 d)

def tree41 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [2,7,10,3,8,17] .empty) [2,7,10,3,9,8] .empty) [2,7,10,3,9,9] (.node .empty [2,7,10,3,9,10] .empty))
  | 1 => (.node (.node (.node .empty [2,7,10,3,9,11] .empty) [2,7,10,3,9,12] .empty) [2,7,10,3,9,13] (.node .empty [2,7,10,3,9,14] .empty))
  | 2 => (.node (.node (.node (.node .empty [2,7,10,3,9,15] .empty) [2,7,10,3,9,16] .empty) [2,7,10,3,9,18] (.node .empty [2,7,10,3,10,0] .empty)) [2,7,10,3,10,1] (.node (.node (.node .empty [2,7,10,3,10,2] .empty) [2,7,10,3,10,3] .empty) [2,7,10,3,10,4] (.node .empty [2,7,10,3,10,9] .empty)))
  | 3 => (.node (.node (.node .empty [2,7,10,3,8,11] .empty) [2,7,10,3,8,12] .empty) [2,7,10,3,8,13] (.node .empty [2,7,10,3,8,14] .empty))
  | 4 => (.node (.node (.node .empty [2,7,10,3,9,11] .empty) [2,7,10,3,9,12] .empty) [2,7,10,3,9,13] (.node .empty [2,7,10,3,9,14] .empty))
  | 5 => (.node (.node (.node .empty [2,7,10,3,9,15] .empty) [2,7,10,3,9,16] (.node .empty [2,7,10,3,9,18] .empty)) [2,7,10,3,10,0] (.node (.node .empty [2,7,10,3,10,1] .empty) [2,7,10,3,10,2] (.node .empty [2,7,10,3,10,9] .empty)))
  | _ => .empty
def at41 (d : Fin 6) : List (List Nat) := members (tree41 d)

def tree42 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [4,15,0,7,17,14] .empty) [4,15,0,7,17,15] .empty) [4,15,0,7,18,16] (.node .empty [4,15,0,7,18,17] .empty)) [4,15,0,7,18,18] (.node (.node .empty [4,15,0,8,9,0] .empty) [4,15,0,8,9,1] (.node .empty [4,15,0,8,9,9] .empty)))
  | 1 => (.node (.node (.node (.node .empty [4,15,0,8,9,2] .empty) [4,15,0,8,9,3] .empty) [4,15,0,8,9,4] (.node .empty [4,15,0,8,9,5] .empty)) [4,15,0,8,9,6] (.node (.node .empty [4,15,0,8,9,7] .empty) [4,15,0,8,9,8] (.node .empty [4,15,0,8,9,9] .empty)))
  | 2 => (.node (.node (.node (.node (.node .empty [4,15,0,8,0,1] .empty) [4,15,0,8,0,2] .empty) [4,15,0,8,0,3] (.node .empty [4,15,0,8,0,4] .empty)) [4,15,0,8,0,5] (.node (.node .empty [4,15,0,8,0,6] .empty) [4,15,0,8,0,7] (.node .empty [4,15,0,8,0,8] .empty))) [4,15,0,8,0,9] (.node (.node (.node (.node .empty [4,15,0,8,0,10] .empty) [4,15,0,8,1,0] .empty) [4,15,0,8,9,10] (.node .empty [4,15,0,8,9,11] .empty)) [4,15,0,8,9,12] (.node (.node .empty [4,15,0,8,9,13] .empty) [4,15,0,8,9,16] (.node .empty [4,15,0,8,9,17] .empty))))
  | 3 => (.node (.node (.node (.node .empty [4,15,0,7,17,2] .empty) [4,15,0,7,17,3] .empty) [4,15,0,7,17,4] (.node .empty [4,15,0,7,17,5] .empty)) [4,15,0,7,17,6] (.node (.node .empty [4,15,0,7,17,7] .empty) [4,15,0,7,17,8] (.node .empty [4,15,0,7,17,9] .empty)))
  | 4 => (.node (.node (.node (.node .empty [4,15,0,8,9,2] .empty) [4,15,0,8,9,3] .empty) [4,15,0,8,9,4] (.node .empty [4,15,0,8,9,5] .empty)) [4,15,0,8,9,6] (.node (.node .empty [4,15,0,8,9,7] .empty) [4,15,0,8,9,8] (.node .empty [4,15,0,8,9,9] .empty)))
  | 5 => (.node (.node (.node (.node .empty [4,15,0,8,0,1] .empty) [4,15,0,8,0,2] (.node .empty [4,15,0,8,0,3] .empty)) [4,15,0,8,0,4] (.node (.node .empty [4,15,0,8,0,5] .empty) [4,15,0,8,0,6] (.node .empty [4,15,0,8,0,9] .empty))) [4,15,0,8,1,0] (.node (.node (.node .empty [4,15,0,8,9,10] .empty) [4,15,0,8,9,11] (.node .empty [4,15,0,8,9,12] .empty)) [4,15,0,8,9,13] (.node (.node .empty [4,15,0,8,9,16] .empty) [4,15,0,8,9,17] .empty)))
  | _ => .empty
def at42 (d : Fin 6) : List (List Nat) := members (tree42 d)

def tree43 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [11,10,6,7,15,13] .empty) [11,10,6,7,15,14] .empty) [11,10,6,7,16,16] (.node .empty [11,10,6,7,16,17] .empty)) [11,10,6,7,16,18] (.node (.node (.node .empty [11,10,6,8,17,9] .empty) [11,10,6,8,17,10] .empty) [11,10,6,8,17,18] (.node .empty [11,10,6,8,18,9] .empty)))
  | 1 => (.node (.node (.node (.node .empty [11,10,6,8,17,11] .empty) [11,10,6,8,17,12] .empty) [11,10,6,8,17,13] (.node .empty [11,10,6,8,17,14] .empty)) [11,10,6,8,17,15] (.node (.node (.node .empty [11,10,6,8,17,16] .empty) [11,10,6,8,17,17] .empty) [11,10,6,8,17,18] (.node .empty [11,10,6,8,18,9] .empty)))
  | 2 => (.node (.node (.node (.node (.node .empty [11,10,6,8,8,1] .empty) [11,10,6,8,8,2] .empty) [11,10,6,8,8,3] (.node .empty [11,10,6,8,8,4] .empty)) [11,10,6,8,8,5] (.node (.node .empty [11,10,6,8,8,6] .empty) [11,10,6,8,8,7] (.node .empty [11,10,6,8,8,8] .empty))) [11,10,6,8,8,9] (.node (.node (.node (.node .empty [11,10,6,8,8,10] .empty) [11,10,6,8,9,1] .empty) [11,10,6,8,18,0] (.node .empty [11,10,6,8,18,1] .empty)) [11,10,6,8,18,2] (.node (.node .empty [11,10,6,8,18,3] .empty) [11,10,6,8,18,6] (.node .empty [11,10,6,8,18,7] .empty))))
  | 3 => (.node (.node (.node (.node .empty [11,10,6,7,15,7] .empty) [11,10,6,7,15,8] .empty) [11,10,6,7,15,10] (.node .empty [11,10,6,7,15,11] .empty)) [11,10,6,7,15,12] (.node (.node (.node .empty [11,10,6,7,15,13] .empty) [11,10,6,7,15,14] .empty) [11,10,6,7,15,15] (.node .empty [11,10,6,7,15,16] .empty)))
  | 4 => (.node (.node (.node (.node .empty [11,10,6,8,17,11] .empty) [11,10,6,8,17,12] .empty) [11,10,6,8,17,13] (.node .empty [11,10,6,8,17,14] .empty)) [11,10,6,8,17,15] (.node (.node (.node .empty [11,10,6,8,17,16] .empty) [11,10,6,8,17,17] .empty) [11,10,6,8,17,18] (.node .empty [11,10,6,8,18,9] .empty)))
  | 5 => (.node (.node (.node (.node .empty [11,10,6,8,8,1] .empty) [11,10,6,8,8,2] (.node .empty [11,10,6,8,8,3] .empty)) [11,10,6,8,8,4] (.node (.node .empty [11,10,6,8,8,5] .empty) [11,10,6,8,8,6] (.node .empty [11,10,6,8,8,9] .empty))) [11,10,6,8,8,10] (.node (.node (.node .empty [11,10,6,8,9,1] .empty) [11,10,6,8,18,0] (.node .empty [11,10,6,8,18,1] .empty)) [11,10,6,8,18,2] (.node (.node .empty [11,10,6,8,18,3] .empty) [11,10,6,8,18,6] (.node .empty [11,10,6,8,18,7] .empty))))
  | _ => .empty
def at43 (d : Fin 6) : List (List Nat) := members (tree43 d)

def tree44 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node (.node .empty [3,1,13,15,11,7] .empty) [3,1,13,15,11,8] .empty) [3,1,13,15,11,9] (.node .empty [3,1,13,15,11,10] .empty)) [3,1,13,15,13,13] (.node (.node (.node .empty [3,1,13,15,13,14] .empty) [3,1,13,15,13,15] .empty) [3,1,13,15,13,16] (.node .empty [3,1,13,15,13,17] .empty))) [3,1,13,15,13,18] (.node (.node (.node (.node .empty [3,1,13,17,14,9] .empty) [3,1,13,17,15,0] .empty) [3,1,13,17,15,1] (.node .empty [3,1,13,17,15,2] .empty)) [3,1,13,17,15,17] (.node (.node .empty [3,1,13,17,15,18] .empty) [3,1,13,17,16,9] (.node .empty [3,1,13,17,17,0] .empty))))
  | 1 => (.node (.node (.node (.node (.node .empty [3,1,13,17,15,3] .empty) [3,1,13,17,15,4] .empty) [3,1,13,17,15,5] (.node .empty [3,1,13,17,15,6] .empty)) [3,1,13,17,15,7] (.node (.node (.node .empty [3,1,13,17,15,8] .empty) [3,1,13,17,15,9] .empty) [3,1,13,17,15,10] (.node .empty [3,1,13,17,15,11] .empty))) [3,1,13,17,15,12] (.node (.node (.node (.node .empty [3,1,13,17,15,13] .empty) [3,1,13,17,15,14] .empty) [3,1,13,17,15,15] (.node .empty [3,1,13,17,15,16] .empty)) [3,1,13,17,15,17] (.node (.node .empty [3,1,13,17,15,18] .empty) [3,1,13,17,16,9] (.node .empty [3,1,13,17,17,0] .empty))))
  | 2 => (.node (.node (.node (.node (.node (.node .empty [3,1,13,16,16,2] .empty) [3,1,13,16,16,3] .empty) [3,1,13,16,16,4] (.node .empty [3,1,13,16,16,5] .empty)) [3,1,13,16,16,6] (.node (.node .empty [3,1,13,16,16,7] .empty) [3,1,13,16,16,8] (.node .empty [3,1,13,16,16,9] .empty))) [3,1,13,16,16,10] (.node (.node (.node (.node .empty [3,1,13,16,16,11] .empty) [3,1,13,16,16,12] .empty) [3,1,13,16,16,13] (.node .empty [3,1,13,16,16,14] .empty)) [3,1,13,16,16,15] (.node (.node .empty [3,1,13,16,16,16] .empty) [3,1,13,16,16,17] (.node .empty [3,1,13,16,16,18] .empty)))) [3,1,13,16,17,0] (.node (.node (.node (.node (.node .empty [3,1,13,16,17,1] .empty) [3,1,13,16,17,9] .empty) [3,1,13,16,18,2] (.node .empty [3,1,13,16,18,3] .empty)) [3,1,13,17,16,1] (.node (.node .empty [3,1,13,17,16,2] .empty) [3,1,13,17,16,3] (.node .empty [3,1,13,17,16,4] .empty))) [3,1,13,17,16,5] (.node (.node (.node .empty [3,1,13,17,16,6] .empty) [3,1,13,17,16,7] (.node .empty [3,1,13,17,16,8] .empty)) [3,1,13,17,16,13] (.node (.node .empty [3,1,13,17,16,14] .empty) [3,1,13,17,16,15] (.node .empty [3,1,13,17,16,16] .empty)))))
  | 3 => (.node (.node (.node (.node (.node .empty [3,1,13,15,10,15] .empty) [3,1,13,15,10,16] .empty) [3,1,13,15,10,17] (.node .empty [3,1,13,15,10,18] .empty)) [3,1,13,15,11,1] (.node (.node (.node .empty [3,1,13,15,11,2] .empty) [3,1,13,15,11,3] .empty) [3,1,13,15,11,4] (.node .empty [3,1,13,15,11,5] .empty))) [3,1,13,15,11,6] (.node (.node (.node (.node .empty [3,1,13,15,11,7] .empty) [3,1,13,15,11,8] .empty) [3,1,13,15,11,9] (.node .empty [3,1,13,15,11,10] .empty)) [3,1,13,15,11,11] (.node (.node .empty [3,1,13,15,11,12] .empty) [3,1,13,15,11,13] (.node .empty [3,1,13,15,11,14] .empty))))
  | 4 => (.node (.node (.node (.node (.node .empty [3,1,13,17,15,3] .empty) [3,1,13,17,15,4] .empty) [3,1,13,17,15,5] (.node .empty [3,1,13,17,15,6] .empty)) [3,1,13,17,15,7] (.node (.node (.node .empty [3,1,13,17,15,8] .empty) [3,1,13,17,15,9] .empty) [3,1,13,17,15,10] (.node .empty [3,1,13,17,15,11] .empty))) [3,1,13,17,15,12] (.node (.node (.node (.node .empty [3,1,13,17,15,13] .empty) [3,1,13,17,15,14] .empty) [3,1,13,17,15,15] (.node .empty [3,1,13,17,15,16] .empty)) [3,1,13,17,15,17] (.node (.node .empty [3,1,13,17,15,18] .empty) [3,1,13,17,16,9] (.node .empty [3,1,13,17,17,0] .empty))))
  | 5 => (.node (.node (.node (.node (.node .empty [3,1,13,16,16,2] .empty) [3,1,13,16,16,3] (.node .empty [3,1,13,16,16,4] .empty)) [3,1,13,16,16,5] (.node (.node .empty [3,1,13,16,16,6] .empty) [3,1,13,16,16,7] (.node .empty [3,1,13,16,16,8] .empty))) [3,1,13,16,16,9] (.node (.node (.node .empty [3,1,13,16,16,10] .empty) [3,1,13,16,16,11] (.node .empty [3,1,13,16,16,12] .empty)) [3,1,13,16,16,13] (.node (.node .empty [3,1,13,16,16,18] .empty) [3,1,13,16,17,0] (.node .empty [3,1,13,16,17,1] .empty)))) [3,1,13,16,17,9] (.node (.node (.node (.node .empty [3,1,13,16,18,2] .empty) [3,1,13,16,18,3] (.node .empty [3,1,13,17,16,1] .empty)) [3,1,13,17,16,2] (.node (.node .empty [3,1,13,17,16,3] .empty) [3,1,13,17,16,4] (.node .empty [3,1,13,17,16,5] .empty))) [3,1,13,17,16,6] (.node (.node (.node .empty [3,1,13,17,16,7] .empty) [3,1,13,17,16,8] (.node .empty [3,1,13,17,16,13] .empty)) [3,1,13,17,16,14] (.node (.node .empty [3,1,13,17,16,15] .empty) [3,1,13,17,16,16] .empty))))
  | _ => .empty
def at44 (d : Fin 6) : List (List Nat) := members (tree44 d)

def tree45 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [4,5,12,14,6] .empty) [4,5,12,14,7] .empty) [4,5,12,14,8] (.node (.node .empty [4,5,12,14,14] .empty) [4,5,12,14,15] .empty))
  | 1 => (.node (.node (.node (.node .empty [4,5,12,14,5] .empty) [4,5,12,14,6] .empty) [4,5,12,14,7] (.node (.node .empty [4,5,12,14,8] .empty) [4,5,12,14,9] .empty)) [4,5,12,14,10] (.node (.node (.node .empty [4,5,12,14,11] .empty) [4,5,12,14,12] .empty) [4,5,12,14,13] (.node (.node .empty [4,5,12,14,14] .empty) [4,5,12,14,15] .empty)))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node .empty [4,5,12,14,5] .empty) [4,5,12,14,6] .empty) [4,5,12,14,7] (.node (.node .empty [4,5,12,14,8] .empty) [4,5,12,14,9] .empty)) [4,5,12,14,10] (.node (.node (.node .empty [4,5,12,14,11] .empty) [4,5,12,14,12] .empty) [4,5,12,14,13] (.node (.node .empty [4,5,12,14,14] .empty) [4,5,12,14,15] .empty)))
  | 5 => .empty
  | _ => .empty
def at45 (d : Fin 6) : List (List Nat) := members (tree45 d)

def tree46 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [9,11,5,10,9] .empty) [9,11,5,10,10] .empty) [9,11,5,10,11] (.node .empty [9,11,5,10,12] .empty))
  | 1 => (.node (.node (.node (.node .empty [9,11,5,10,0] .empty) [9,11,5,10,1] (.node .empty [9,11,5,10,2] .empty)) [9,11,5,10,3] (.node (.node .empty [9,11,5,10,4] .empty) [9,11,5,10,5] .empty)) [9,11,5,10,6] (.node (.node (.node .empty [9,11,5,10,7] .empty) [9,11,5,10,8] (.node .empty [9,11,5,10,9] .empty)) [9,11,5,10,10] (.node (.node .empty [9,11,5,10,11] .empty) [9,11,5,10,12] .empty)))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node .empty [9,11,5,10,0] .empty) [9,11,5,10,1] (.node .empty [9,11,5,10,2] .empty)) [9,11,5,10,3] (.node (.node .empty [9,11,5,10,4] .empty) [9,11,5,10,5] .empty)) [9,11,5,10,6] (.node (.node (.node .empty [9,11,5,10,7] .empty) [9,11,5,10,8] (.node .empty [9,11,5,10,9] .empty)) [9,11,5,10,10] (.node (.node .empty [9,11,5,10,11] .empty) [9,11,5,10,12] .empty)))
  | 5 => .empty
  | _ => .empty
def at46 (d : Fin 6) : List (List Nat) := members (tree46 d)

def tree47 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [13,1,7,6,0] .empty) [13,1,7,6,1] .empty) [13,1,7,6,2] (.node (.node .empty [13,1,7,6,3] .empty) [13,1,7,6,4] .empty))
  | 1 => (.node (.node (.node (.node .empty [13,1,7,6,0] .empty) [13,1,7,6,1] .empty) [13,1,7,6,2] (.node (.node .empty [13,1,7,6,3] .empty) [13,1,7,6,4] .empty)) [13,1,7,6,5] (.node (.node (.node .empty [13,1,7,6,6] .empty) [13,1,7,6,7] .empty) [13,1,7,6,8] (.node .empty [13,1,7,6,9] .empty)))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node .empty [13,1,7,6,0] .empty) [13,1,7,6,1] .empty) [13,1,7,6,2] (.node (.node .empty [13,1,7,6,3] .empty) [13,1,7,6,4] .empty)) [13,1,7,6,5] (.node (.node (.node .empty [13,1,7,6,6] .empty) [13,1,7,6,7] .empty) [13,1,7,6,8] (.node .empty [13,1,7,6,9] .empty)))
  | 5 => .empty
  | _ => .empty
def at47 (d : Fin 6) : List (List Nat) := members (tree47 d)

def tree48 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [7,3,14,12,0] .empty) [7,3,14,12,1] .empty) [7,3,14,12,2] (.node (.node .empty [7,3,14,12,3] .empty) [7,3,14,12,4] .empty)) [7,3,14,12,5] (.node (.node (.node .empty [7,3,14,12,6] .empty) [7,3,14,12,7] .empty) [7,3,14,12,8] (.node .empty [7,3,14,12,9] .empty)))
  | 1 => (.node (.node (.node (.node (.node .empty [7,3,14,12,0] .empty) [7,3,14,12,1] .empty) [7,3,14,12,2] (.node (.node .empty [7,3,14,12,3] .empty) [7,3,14,12,4] .empty)) [7,3,14,12,5] (.node (.node (.node .empty [7,3,14,12,6] .empty) [7,3,14,12,7] .empty) [7,3,14,12,8] (.node .empty [7,3,14,12,9] .empty))) [7,3,14,12,10] (.node (.node (.node (.node .empty [7,3,14,12,11] .empty) [7,3,14,12,12] .empty) [7,3,14,12,13] (.node .empty [7,3,14,12,14] .empty)) [7,3,14,12,15] (.node (.node (.node .empty [7,3,14,12,16] .empty) [7,3,14,12,17] .empty) [7,3,14,12,18] (.node .empty [7,3,14,13,9] .empty))))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node (.node .empty [7,3,14,12,0] .empty) [7,3,14,12,1] .empty) [7,3,14,12,2] (.node (.node .empty [7,3,14,12,3] .empty) [7,3,14,12,4] .empty)) [7,3,14,12,5] (.node (.node (.node .empty [7,3,14,12,6] .empty) [7,3,14,12,7] .empty) [7,3,14,12,8] (.node .empty [7,3,14,12,9] .empty))) [7,3,14,12,10] (.node (.node (.node (.node .empty [7,3,14,12,11] .empty) [7,3,14,12,12] .empty) [7,3,14,12,13] (.node .empty [7,3,14,12,14] .empty)) [7,3,14,12,15] (.node (.node (.node .empty [7,3,14,12,16] .empty) [7,3,14,12,17] .empty) [7,3,14,12,18] (.node .empty [7,3,14,13,9] .empty))))
  | 5 => .empty
  | _ => .empty
def at48 (d : Fin 6) : List (List Nat) := members (tree48 d)

def tree49 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [10,8,8,2] .empty) [10,8,8,3] .empty) [10,8,8,4] (.node (.node .empty [10,8,8,5] .empty) [10,8,8,6] .empty)) [10,8,8,7] (.node (.node (.node .empty [10,8,8,8] .empty) [10,8,8,9] .empty) [10,8,8,10] (.node .empty [10,8,8,11] .empty)))
  | 1 => (.node (.node (.node (.node .empty [10,8,8,2] .empty) [10,8,8,3] (.node .empty [10,8,8,4] .empty)) [10,8,8,5] (.node (.node .empty [10,8,8,6] .empty) [10,8,8,7] .empty)) [10,8,8,8] (.node (.node (.node .empty [10,8,8,9] .empty) [10,8,8,10] (.node .empty [10,8,8,11] .empty)) [10,8,8,12] (.node (.node .empty [10,8,9,3] .empty) [10,8,9,4] .empty)))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node .empty [10,8,8,2] .empty) [10,8,8,3] (.node .empty [10,8,8,4] .empty)) [10,8,8,5] (.node (.node .empty [10,8,8,6] .empty) [10,8,8,7] .empty)) [10,8,8,8] (.node (.node (.node .empty [10,8,8,9] .empty) [10,8,8,10] (.node .empty [10,8,8,11] .empty)) [10,8,8,12] (.node (.node .empty [10,8,9,3] .empty) [10,8,9,4] .empty)))
  | 5 => .empty
  | _ => .empty
def at49 (d : Fin 6) : List (List Nat) := members (tree49 d)

def tree50 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [0,17,16,4] .empty) [0,17,16,5] (.node .empty [0,17,16,6] .empty)) [0,17,16,7] (.node (.node .empty [0,17,16,8] .empty) [0,17,16,9] (.node .empty [0,17,16,10] .empty))) [0,17,16,11] (.node (.node (.node .empty [0,17,16,12] .empty) [0,17,16,13] (.node .empty [0,17,16,14] .empty)) [0,17,16,15] (.node (.node .empty [0,17,16,16] .empty) [0,17,16,17] (.node .empty [0,17,16,18] .empty))))
  | 1 => (.node (.node (.node (.node (.node .empty [0,17,16,4] .empty) [0,17,16,5] .empty) [0,17,16,6] (.node .empty [0,17,16,7] .empty)) [0,17,16,8] (.node (.node (.node .empty [0,17,16,9] .empty) [0,17,16,10] .empty) [0,17,16,11] (.node .empty [0,17,16,12] .empty))) [0,17,16,13] (.node (.node (.node (.node .empty [0,17,16,14] .empty) [0,17,16,15] .empty) [0,17,16,16] (.node .empty [0,17,16,17] .empty)) [0,17,16,18] (.node (.node (.node .empty [0,17,18,6] .empty) [0,17,18,7] .empty) [0,17,18,8] (.node .empty [0,17,18,9] .empty))))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node (.node .empty [0,17,16,4] .empty) [0,17,16,5] .empty) [0,17,16,6] (.node .empty [0,17,16,7] .empty)) [0,17,16,8] (.node (.node (.node .empty [0,17,16,9] .empty) [0,17,16,10] .empty) [0,17,16,11] (.node .empty [0,17,16,12] .empty))) [0,17,16,13] (.node (.node (.node (.node .empty [0,17,16,14] .empty) [0,17,16,15] .empty) [0,17,16,16] (.node .empty [0,17,16,17] .empty)) [0,17,16,18] (.node (.node (.node .empty [0,17,18,6] .empty) [0,17,18,7] .empty) [0,17,18,8] (.node .empty [0,17,18,9] .empty))))
  | 5 => .empty
  | _ => .empty
def at50 (d : Fin 6) : List (List Nat) := members (tree50 d)

def tree51 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node (.node .empty [6,8,15,9] .empty) [6,8,15,10] .empty)) [6,8,15,11] (.node (.node (.node .empty [6,8,15,12] .empty) [6,8,15,13] .empty) [6,8,15,14] (.node (.node .empty [6,8,15,15] .empty) [6,8,15,16] .empty)))
  | 1 => (.node (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node .empty [6,8,15,9] .empty)) [6,8,15,10] (.node (.node .empty [6,8,15,11] .empty) [6,8,15,12] (.node .empty [6,8,15,13] .empty))) [6,8,15,14] (.node (.node (.node .empty [6,8,15,15] .empty) [6,8,15,16] (.node .empty [6,8,17,8] .empty)) [6,8,17,9] (.node (.node .empty [6,8,17,15] .empty) [6,8,17,16] (.node .empty [6,8,17,17] .empty))))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node .empty [6,8,15,9] .empty)) [6,8,15,10] (.node (.node .empty [6,8,15,11] .empty) [6,8,15,12] (.node .empty [6,8,15,13] .empty))) [6,8,15,14] (.node (.node (.node .empty [6,8,15,15] .empty) [6,8,15,16] (.node .empty [6,8,17,8] .empty)) [6,8,17,9] (.node (.node .empty [6,8,17,15] .empty) [6,8,17,16] (.node .empty [6,8,17,17] .empty))))
  | 5 => .empty
  | _ => .empty
def at51 (d : Fin 6) : List (List Nat) := members (tree51 d)

def tree52 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] (.node .empty [13,17,11,2] .empty)) [13,17,11,3] (.node (.node .empty [13,17,11,4] .empty) [13,17,11,5] (.node .empty [13,17,11,6] .empty))) [13,17,11,7] (.node (.node (.node .empty [13,17,11,8] .empty) [13,17,11,9] (.node .empty [13,17,11,10] .empty)) [13,17,11,11] (.node (.node .empty [13,17,11,12] .empty) [13,17,11,13] (.node .empty [13,17,11,14] .empty))))
  | 1 => (.node (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] .empty) [13,17,11,2] (.node (.node .empty [13,17,11,3] .empty) [13,17,11,4] .empty)) [13,17,11,5] (.node (.node (.node .empty [13,17,11,6] .empty) [13,17,11,7] .empty) [13,17,11,8] (.node (.node .empty [13,17,11,9] .empty) [13,17,11,10] .empty))) [13,17,11,11] (.node (.node (.node (.node .empty [13,17,11,12] .empty) [13,17,11,13] .empty) [13,17,11,14] (.node (.node .empty [13,17,15,0] .empty) [13,17,15,11] .empty)) [13,17,15,12] (.node (.node (.node .empty [13,17,15,13] .empty) [13,17,15,14] .empty) [13,17,15,15] (.node .empty [13,17,15,16] .empty))))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] .empty) [13,17,11,2] (.node (.node .empty [13,17,11,3] .empty) [13,17,11,4] .empty)) [13,17,11,5] (.node (.node (.node .empty [13,17,11,6] .empty) [13,17,11,7] .empty) [13,17,11,8] (.node (.node .empty [13,17,11,9] .empty) [13,17,11,10] .empty))) [13,17,11,11] (.node (.node (.node (.node .empty [13,17,11,12] .empty) [13,17,11,13] .empty) [13,17,11,14] (.node (.node .empty [13,17,15,0] .empty) [13,17,15,11] .empty)) [13,17,15,12] (.node (.node (.node .empty [13,17,15,13] .empty) [13,17,15,14] .empty) [13,17,15,15] (.node .empty [13,17,15,16] .empty))))
  | 5 => .empty
  | _ => .empty
def at52 (d : Fin 6) : List (List Nat) := members (tree52 d)

def tree53 (d : Fin 6) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [12,10,1] .empty) [12,10,2] .empty) [12,10,3] (.node .empty [12,10,4] .empty)) [12,10,5] (.node (.node (.node .empty [12,10,7] .empty) [12,10,8] .empty) [12,10,9] (.node .empty [12,10,10] .empty)))
  | 1 => (.node (.node (.node (.node .empty [12,10,1] .empty) [12,10,2] (.node .empty [12,10,3] .empty)) [12,10,4] (.node (.node .empty [12,10,5] .empty) [12,10,7] (.node .empty [12,10,8] .empty))) [12,10,9] (.node (.node (.node .empty [12,10,10] .empty) [12,14,8] (.node .empty [12,14,9] .empty)) [12,14,10] (.node (.node .empty [12,14,11] .empty) [12,14,12] (.node .empty [12,14,13] .empty))))
  | 2 => .empty
  | 3 => .empty
  | 4 => (.node (.node (.node (.node .empty [12,10,1] .empty) [12,10,2] (.node .empty [12,10,3] .empty)) [12,10,4] (.node (.node .empty [12,10,5] .empty) [12,10,7] (.node .empty [12,10,8] .empty))) [12,10,9] (.node (.node (.node .empty [12,10,10] .empty) [12,14,8] (.node .empty [12,14,9] .empty)) [12,14,10] (.node (.node .empty [12,14,11] .empty) [12,14,12] (.node .empty [12,14,13] .empty))))
  | 5 => .empty
  | _ => .empty
def at53 (d : Fin 6) : List (List Nat) := members (tree53 d)

theorem savedSourceCover :
    Terminal31N12GoodLateTrees.at36.all (fun q => decide (
      q.getD 5 0=15 → q.getD 6 0=0 →
      ∃ d : Fin 6, q=[13,17,3,1,15,15,0,label d]))=true := by
  decide +kernel

theorem seedCover : ∀ d : Fin 6,
    contains [13,17,3,1,15,15,0,label d] (tree36 d)=true := by
  decide +kernel

theorem step36 : ∀ d : Fin 6,
    treeStepClaim 36 (at36 d) (tree37 d) (targetGuard 37) := by
  unfold treeStepClaim
  decide +kernel

theorem step37 : ∀ d : Fin 6,
    treeStepClaim 37 (at37 d) (tree38 d) (targetGuard 38) := by
  unfold treeStepClaim
  decide +kernel

theorem step38 : ∀ d : Fin 6,
    treeStepClaim 38 (at38 d) (tree39 d) (targetGuard 39) := by
  unfold treeStepClaim
  decide +kernel

theorem step39 : ∀ d : Fin 6,
    treeStepClaim 39 (at39 d) (tree40 d) (targetGuard 40) := by
  unfold treeStepClaim
  decide +kernel

theorem step40 : ∀ d : Fin 6,
    treeStepClaim 40 (at40 d) (tree41 d) (targetGuard 41) := by
  unfold treeStepClaim
  decide +kernel

theorem step41 : ∀ d : Fin 6,
    treeStepClaim 41 (at41 d) (tree42 d) (targetGuard 42) := by
  unfold treeStepClaim
  decide +kernel

theorem step42 : ∀ d : Fin 6,
    treeStepClaim 42 (at42 d) (tree43 d) (targetGuard 43) := by
  unfold treeStepClaim
  decide +kernel

theorem step43 : ∀ d : Fin 6,
    treeStepClaim 43 (at43 d) (tree44 d) (targetGuard 44) := by
  unfold treeStepClaim
  decide +kernel

theorem step44 : ∀ d : Fin 6,
    treeStepClaim 44 (at44 d) (tree45 d) (targetGuard 45) := by
  unfold treeStepClaim
  decide +kernel

theorem step45 : ∀ d : Fin 6,
    treeStepClaim 45 (at45 d) (tree46 d) (targetGuard 46) := by
  unfold treeStepClaim
  decide +kernel

theorem step46 : ∀ d : Fin 6,
    treeStepClaim 46 (at46 d) (tree47 d) (targetGuard 47) := by
  unfold treeStepClaim
  decide +kernel

theorem step47 : ∀ d : Fin 6,
    treeStepClaim 47 (at47 d) (tree48 d) (targetGuard 48) := by
  unfold treeStepClaim
  decide +kernel

theorem step48 : ∀ d : Fin 6,
    treeStepClaim 48 (at48 d) (tree49 d) (targetGuard 49) := by
  unfold treeStepClaim
  decide +kernel

theorem step49 : ∀ d : Fin 6,
    treeStepClaim 49 (at49 d) (tree50 d) (targetGuard 50) := by
  unfold treeStepClaim
  decide +kernel

theorem step50 : ∀ d : Fin 6,
    treeStepClaim 50 (at50 d) (tree51 d) (targetGuard 51) := by
  unfold treeStepClaim
  decide +kernel

theorem step51 : ∀ d : Fin 6,
    treeStepClaim 51 (at51 d) (tree52 d) (targetGuard 52) := by
  unfold treeStepClaim
  decide +kernel

theorem step52 : ∀ d : Fin 6,
    treeStepClaim 52 (at52 d) (tree53 d) (targetGuard 53) := by
  unfold treeStepClaim
  decide +kernel

theorem finalProfile : ∀ d : Fin 6,
    (at53 d).all (fun q => decide (
      label d∈[7,8,17] ∧
      (label d=7 → q.getD 1 0=10) ∧
      ((q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain →
        (q.getD 1 0,q.getD 2 0)∈
          [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)])))=true := by
  decide +kernel

#print axioms savedSourceCover
#print axioms seedCover
#print axioms step36
#print axioms step37
#print axioms step38
#print axioms step39
#print axioms step40
#print axioms step41
#print axioms step42
#print axioms step43
#print axioms step44
#print axioms step45
#print axioms step46
#print axioms step47
#print axioms step48
#print axioms step49
#print axioms step50
#print axioms step51
#print axioms step52
#print axioms finalProfile
end W20ScalarT240.Terminal36N12ZeroEighthTrees
