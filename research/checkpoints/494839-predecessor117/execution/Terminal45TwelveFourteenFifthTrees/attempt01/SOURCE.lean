import P196.W20ScalarT240.PrefixTreeMembership
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal45TwelveFourteenFifthTrees
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def targetDepth (s : Nat) : Nat := if s≤48 then 4 else if s≤52 then 3 else 2

def targetGuard (s : Nat) (q : List Nat) : Bool :=
  decide (headDigit q∈headDomain s) &&
  decide (q.take (targetDepth s)∈Terminal53.terminalDomain s) &&
  (if s=53 then decide (q.getD 2 0≠6 ∧
    (q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain) else true)

def tree45 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => (.node .empty [4,5,12,14,0] .empty)
  | 1 => (.node .empty [4,5,12,14,1] .empty)
  | 2 => (.node .empty [4,5,12,14,2] .empty)
  | 3 => (.node .empty [4,5,12,14,3] .empty)
  | 4 => (.node .empty [4,5,12,14,4] .empty)
  | 5 => (.node .empty [4,5,12,14,5] .empty)
  | 6 => (.node .empty [4,5,12,14,6] .empty)
  | 7 => (.node .empty [4,5,12,14,7] .empty)
  | 8 => (.node .empty [4,5,12,14,8] .empty)
  | 9 => (.node .empty [4,5,12,14,9] .empty)
  | 10 => (.node .empty [4,5,12,14,10] .empty)
  | 11 => (.node .empty [4,5,12,14,11] .empty)
  | 12 => (.node .empty [4,5,12,14,12] .empty)
  | 13 => (.node .empty [4,5,12,14,13] .empty)
  | 14 => (.node .empty [4,5,12,14,14] .empty)
  | 15 => (.node .empty [4,5,12,14,15] .empty)
  | 16 => (.node .empty [4,5,12,14,16] .empty)
  | 17 => (.node .empty [4,5,12,14,17] .empty)
  | 18 => (.node .empty [4,5,12,14,18] .empty)
  | _ => .empty
def at45 (d : Fin 19) : List (List Nat) := members (tree45 d)

def tree46 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node .empty [9,11,5,10,0] .empty)
  | 10 => (.node (.node .empty [9,11,5,10,1] .empty) [9,11,5,10,2] .empty)
  | 11 => (.node (.node .empty [9,11,5,10,3] .empty) [9,11,5,10,4] .empty)
  | 12 => (.node (.node .empty [9,11,5,10,5] .empty) [9,11,5,10,6] .empty)
  | 13 => (.node (.node .empty [9,11,5,10,7] .empty) [9,11,5,10,8] .empty)
  | 14 => (.node (.node .empty [9,11,5,10,9] .empty) [9,11,5,10,10] .empty)
  | 15 => (.node (.node .empty [9,11,5,10,11] .empty) [9,11,5,10,12] .empty)
  | 16 => (.node (.node .empty [9,11,5,10,13] .empty) [9,11,5,10,14] .empty)
  | 17 => (.node (.node .empty [9,11,5,10,15] .empty) [9,11,5,10,16] .empty)
  | 18 => (.node (.node .empty [9,11,5,10,17] .empty) [9,11,5,10,18] .empty)
  | _ => .empty
def at46 (d : Fin 19) : List (List Nat) := members (tree46 d)

def tree47 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node .empty [13,1,7,6,1] .empty)
  | 10 => (.node (.node .empty [13,1,7,6,2] .empty) [13,1,7,6,3] .empty)
  | 11 => (.node (.node .empty [13,1,7,6,4] .empty) [13,1,7,6,5] .empty)
  | 12 => (.node (.node .empty [13,1,7,6,6] .empty) [13,1,7,6,7] .empty)
  | 13 => (.node (.node .empty [13,1,7,6,8] .empty) [13,1,7,6,9] .empty)
  | 14 => (.node (.node .empty [13,1,7,6,0] .empty) [13,1,7,6,1] (.node .empty [13,1,7,6,2] .empty))
  | 15 => (.node (.node .empty [13,1,7,6,3] .empty) [13,1,7,6,4] .empty)
  | 16 => (.node (.node .empty [13,1,7,6,5] .empty) [13,1,7,6,6] .empty)
  | 17 => (.node (.node .empty [13,1,7,6,7] .empty) [13,1,7,6,8] .empty)
  | 18 => (.node (.node .empty [13,1,7,6,9] .empty) [13,1,7,6,10] .empty)
  | _ => .empty
def at47 (d : Fin 19) : List (List Nat) := members (tree47 d)

def tree48 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node .empty [7,3,14,12,2] .empty) [7,3,14,12,3] .empty)
  | 10 => (.node (.node (.node .empty [7,3,14,12,4] .empty) [7,3,14,12,5] .empty) [7,3,14,12,6] (.node .empty [7,3,14,12,7] .empty))
  | 11 => (.node (.node (.node .empty [7,3,14,12,8] .empty) [7,3,14,12,9] .empty) [7,3,14,12,10] (.node .empty [7,3,14,12,11] .empty))
  | 12 => (.node (.node (.node .empty [7,3,14,12,12] .empty) [7,3,14,12,13] .empty) [7,3,14,12,14] (.node .empty [7,3,14,12,15] .empty))
  | 13 => (.node (.node (.node .empty [7,3,14,12,16] .empty) [7,3,14,12,17] .empty) [7,3,14,12,18] (.node .empty [7,3,14,13,9] .empty))
  | 14 => (.node (.node (.node .empty [7,3,14,12,0] .empty) [7,3,14,12,1] (.node .empty [7,3,14,12,2] .empty)) [7,3,14,12,3] (.node (.node .empty [7,3,14,12,4] .empty) [7,3,14,12,5] .empty))
  | 15 => (.node (.node (.node .empty [7,3,14,12,6] .empty) [7,3,14,12,7] .empty) [7,3,14,12,8] (.node .empty [7,3,14,12,9] .empty))
  | 16 => (.node (.node (.node .empty [7,3,14,12,10] .empty) [7,3,14,12,11] .empty) [7,3,14,12,12] (.node .empty [7,3,14,12,13] .empty))
  | 17 => (.node (.node (.node .empty [7,3,14,12,14] .empty) [7,3,14,12,15] .empty) [7,3,14,12,16] (.node .empty [7,3,14,12,17] .empty))
  | 18 => (.node (.node (.node .empty [7,3,14,12,18] .empty) [7,3,14,13,0] .empty) [7,3,14,13,1] (.node .empty [7,3,14,13,9] .empty))
  | _ => .empty
def at48 (d : Fin 19) : List (List Nat) := members (tree48 d)

def tree49 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node .empty [10,8,8,5] .empty) [10,8,8,6] .empty)
  | 10 => (.node (.node (.node .empty [10,8,8,7] .empty) [10,8,8,8] .empty) [10,8,8,9] (.node .empty [10,8,8,10] .empty))
  | 11 => (.node (.node (.node .empty [10,8,8,2] .empty) [10,8,8,3] .empty) [10,8,8,4] (.node (.node .empty [10,8,8,5] .empty) [10,8,8,11] .empty))
  | 12 => (.node (.node (.node .empty [10,8,8,6] .empty) [10,8,8,7] .empty) [10,8,8,8] (.node .empty [10,8,8,9] .empty))
  | 13 => (.node (.node (.node .empty [10,8,8,10] .empty) [10,8,8,11] .empty) [10,8,8,12] (.node (.node .empty [10,8,9,3] .empty) [10,8,9,4] .empty))
  | 14 => (.node (.node (.node .empty [10,8,8,3] .empty) [10,8,8,4] (.node .empty [10,8,8,5] .empty)) [10,8,8,6] (.node (.node .empty [10,8,8,7] .empty) [10,8,8,8] .empty))
  | 15 => (.node (.node (.node .empty [10,8,8,2] .empty) [10,8,8,3] .empty) [10,8,8,9] (.node (.node .empty [10,8,8,10] .empty) [10,8,8,11] .empty))
  | 16 => (.node (.node (.node .empty [10,8,8,4] .empty) [10,8,8,5] .empty) [10,8,8,6] (.node .empty [10,8,8,7] .empty))
  | 17 => (.node (.node (.node .empty [10,8,8,8] .empty) [10,8,8,9] .empty) [10,8,8,10] (.node .empty [10,8,8,11] .empty))
  | 18 => (.node (.node (.node .empty [10,8,8,12] .empty) [10,8,9,3] .empty) [10,8,9,4] (.node .empty [10,8,9,5] .empty))
  | _ => .empty
def at49 (d : Fin 19) : List (List Nat) := members (tree49 d)

def tree50 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node (.node .empty [0,17,16,10] .empty) [0,17,16,11] .empty) [0,17,16,12] (.node .empty [0,17,16,13] .empty))
  | 10 => (.node (.node (.node .empty [0,17,16,14] .empty) [0,17,16,15] .empty) [0,17,16,16] (.node (.node .empty [0,17,16,17] .empty) [0,17,16,18] .empty))
  | 11 => (.node (.node (.node (.node .empty [0,17,16,4] .empty) [0,17,16,5] .empty) [0,17,16,6] (.node .empty [0,17,16,7] .empty)) [0,17,16,8] (.node (.node .empty [0,17,16,9] .empty) [0,17,16,10] (.node .empty [0,17,16,11] .empty)))
  | 12 => (.node (.node (.node .empty [0,17,16,12] .empty) [0,17,16,13] (.node .empty [0,17,16,14] .empty)) [0,17,16,15] (.node (.node .empty [0,17,16,16] .empty) [0,17,16,17] (.node .empty [0,17,16,18] .empty)))
  | 13 => (.node (.node (.node .empty [0,17,18,6] .empty) [0,17,18,7] .empty) [0,17,18,8] (.node .empty [0,17,18,9] .empty))
  | 14 => (.node (.node (.node (.node .empty [0,17,16,6] .empty) [0,17,16,7] (.node .empty [0,17,16,8] .empty)) [0,17,16,9] (.node (.node .empty [0,17,16,10] .empty) [0,17,16,11] .empty)) [0,17,16,12] (.node (.node (.node .empty [0,17,16,13] .empty) [0,17,16,14] .empty) [0,17,16,15] (.node (.node .empty [0,17,16,16] .empty) [0,17,16,17] .empty)))
  | 15 => (.node (.node (.node .empty [0,17,16,4] .empty) [0,17,16,5] .empty) [0,17,16,6] (.node (.node .empty [0,17,16,7] .empty) [0,17,16,18] .empty))
  | 16 => (.node (.node (.node (.node .empty [0,17,16,8] .empty) [0,17,16,9] .empty) [0,17,16,10] (.node .empty [0,17,16,11] .empty)) [0,17,16,12] (.node (.node .empty [0,17,16,13] .empty) [0,17,16,14] (.node .empty [0,17,16,15] .empty)))
  | 17 => (.node (.node .empty [0,17,16,16] .empty) [0,17,16,17] (.node .empty [0,17,16,18] .empty))
  | 18 => (.node (.node (.node .empty [0,17,18,6] .empty) [0,17,18,7] (.node .empty [0,17,18,8] .empty)) [0,17,18,9] (.node (.node .empty [0,17,18,10] .empty) [0,17,18,11] .empty))
  | _ => .empty
def at50 (d : Fin 19) : List (List Nat) := members (tree50 d)

def tree51 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node (.node .empty [6,8,15,8] .empty) [6,8,15,9] .empty) [6,8,15,10] (.node .empty [6,8,15,11] .empty))
  | 10 => (.node (.node (.node .empty [6,8,15,12] .empty) [6,8,15,13] .empty) [6,8,15,14] (.node (.node .empty [6,8,15,15] .empty) [6,8,15,16] .empty))
  | 11 => (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node .empty [6,8,15,9] .empty)) [6,8,15,11] (.node (.node (.node .empty [6,8,15,12] .empty) [6,8,15,13] .empty) [6,8,15,14] (.node .empty [6,8,15,15] .empty)))
  | 12 => (.node (.node (.node .empty [6,8,15,10] .empty) [6,8,15,11] (.node .empty [6,8,15,12] .empty)) [6,8,15,13] (.node (.node .empty [6,8,15,14] .empty) [6,8,15,15] (.node .empty [6,8,15,16] .empty)))
  | 13 => (.node (.node (.node .empty [6,8,17,8] .empty) [6,8,17,9] .empty) [6,8,17,15] (.node (.node .empty [6,8,17,16] .empty) [6,8,17,17] .empty))
  | 14 => (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node (.node .empty [6,8,15,9] .empty) [6,8,15,10] .empty)) [6,8,15,11] (.node (.node (.node .empty [6,8,15,12] .empty) [6,8,15,13] .empty) [6,8,15,14] (.node .empty [6,8,15,15] .empty)))
  | 15 => (.node (.node (.node .empty [6,8,15,11] .empty) [6,8,15,12] .empty) [6,8,15,13] (.node (.node .empty [6,8,15,14] .empty) [6,8,15,16] .empty))
  | 16 => (.node (.node (.node (.node .empty [6,8,15,6] .empty) [6,8,15,7] .empty) [6,8,15,8] (.node .empty [6,8,15,9] .empty)) [6,8,15,10] (.node (.node (.node .empty [6,8,15,11] .empty) [6,8,15,12] .empty) [6,8,15,13] (.node .empty [6,8,15,15] .empty)))
  | 17 => (.node (.node .empty [6,8,15,14] .empty) [6,8,15,15] (.node .empty [6,8,15,16] .empty))
  | 18 => (.node (.node (.node .empty [6,8,17,8] .empty) [6,8,17,9] (.node .empty [6,8,17,10] .empty)) [6,8,17,11] (.node (.node .empty [6,8,17,15] .empty) [6,8,17,16] (.node .empty [6,8,17,17] .empty)))
  | _ => .empty
def at51 (d : Fin 19) : List (List Nat) := members (tree51 d)

def tree52 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] .empty) [13,17,11,2] (.node (.node .empty [13,17,11,3] .empty) [13,17,11,4] .empty))
  | 10 => (.node (.node (.node (.node .empty [13,17,11,5] .empty) [13,17,11,6] .empty) [13,17,11,7] (.node (.node .empty [13,17,11,8] .empty) [13,17,11,9] .empty)) [13,17,11,10] (.node (.node (.node .empty [13,17,11,11] .empty) [13,17,11,12] .empty) [13,17,11,13] (.node .empty [13,17,11,14] .empty)))
  | 11 => (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,3] .empty) [13,17,11,4] (.node (.node .empty [13,17,11,5] .empty) [13,17,11,6] .empty)) [13,17,11,7] (.node (.node (.node .empty [13,17,11,8] .empty) [13,17,11,9] .empty) [13,17,11,10] (.node (.node .empty [13,17,11,11] .empty) [13,17,11,12] .empty)))
  | 12 => (.node (.node (.node (.node .empty [13,17,11,1] .empty) [13,17,11,2] (.node .empty [13,17,11,3] .empty)) [13,17,11,4] (.node (.node .empty [13,17,11,5] .empty) [13,17,11,6] (.node .empty [13,17,11,7] .empty))) [13,17,11,8] (.node (.node (.node .empty [13,17,11,9] .empty) [13,17,11,10] (.node .empty [13,17,11,11] .empty)) [13,17,11,12] (.node (.node .empty [13,17,11,13] .empty) [13,17,11,14] .empty)))
  | 13 => (.node (.node (.node .empty [13,17,15,0] .empty) [13,17,15,11] (.node .empty [13,17,15,12] .empty)) [13,17,15,13] (.node (.node .empty [13,17,15,14] .empty) [13,17,15,15] (.node .empty [13,17,15,16] .empty)))
  | 14 => (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] (.node .empty [13,17,11,2] .empty)) [13,17,11,3] (.node (.node .empty [13,17,11,4] .empty) [13,17,11,5] .empty)) [13,17,11,6] (.node (.node (.node .empty [13,17,11,7] .empty) [13,17,11,8] (.node .empty [13,17,11,9] .empty)) [13,17,11,10] (.node (.node .empty [13,17,11,11] .empty) [13,17,11,12] .empty)))
  | 15 => (.node (.node (.node (.node .empty [13,17,11,3] .empty) [13,17,11,4] .empty) [13,17,11,5] (.node (.node .empty [13,17,11,6] .empty) [13,17,11,7] .empty)) [13,17,11,8] (.node (.node (.node .empty [13,17,11,9] .empty) [13,17,11,10] .empty) [13,17,11,13] (.node .empty [13,17,11,14] .empty)))
  | 16 => (.node (.node (.node (.node .empty [13,17,11,0] .empty) [13,17,11,1] .empty) [13,17,11,2] (.node (.node .empty [13,17,11,3] .empty) [13,17,11,4] .empty)) [13,17,11,5] (.node (.node (.node .empty [13,17,11,6] .empty) [13,17,11,7] .empty) [13,17,11,8] (.node (.node .empty [13,17,11,11] .empty) [13,17,11,12] .empty)))
  | 17 => (.node (.node (.node .empty [13,17,11,9] .empty) [13,17,11,10] (.node .empty [13,17,11,11] .empty)) [13,17,11,12] (.node (.node .empty [13,17,11,13] .empty) [13,17,11,14] .empty))
  | 18 => (.node (.node (.node (.node .empty [13,17,15,0] .empty) [13,17,15,1] .empty) [13,17,15,2] (.node (.node .empty [13,17,15,3] .empty) [13,17,15,4] .empty)) [13,17,15,11] (.node (.node (.node .empty [13,17,15,12] .empty) [13,17,15,13] .empty) [13,17,15,14] (.node (.node .empty [13,17,15,15] .empty) [13,17,15,16] .empty)))
  | _ => .empty
def at52 (d : Fin 19) : List (List Nat) := members (tree52 d)

def tree53 (d : Fin 19) : PrefixTree :=
  match d.val with
  | 0 => .empty
  | 1 => .empty
  | 2 => .empty
  | 3 => .empty
  | 4 => .empty
  | 5 => .empty
  | 6 => .empty
  | 7 => .empty
  | 8 => .empty
  | 9 => (.node (.node .empty [12,10,2] .empty) [12,10,4] (.node .empty [12,10,5] .empty))
  | 10 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 11 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 12 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 13 => (.node (.node .empty [12,14,10] .empty) [12,14,11] (.node .empty [12,14,12] .empty))
  | 14 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 15 => (.node (.node .empty [12,10,2] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 16 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 17 => (.node (.node (.node .empty [12,10,2] .empty) [12,10,4] .empty) [12,10,5] (.node .empty [12,10,7] .empty))
  | 18 => (.node (.node .empty [12,14,10] .empty) [12,14,11] (.node .empty [12,14,12] .empty))
  | _ => .empty
def at53 (d : Fin 19) : List (List Nat) := members (tree53 d)

theorem seedCover : ∀ d : Fin 19,
    contains [4,5,12,14,d.val] (tree45 d)=true := by
  decide +kernel

theorem step45 : ∀ d : Fin 19,
    treeStepClaim 45 (at45 d) (tree46 d) (targetGuard 46) := by
  unfold treeStepClaim
  decide +kernel

theorem step46 : ∀ d : Fin 19,
    treeStepClaim 46 (at46 d) (tree47 d) (targetGuard 47) := by
  unfold treeStepClaim
  decide +kernel

theorem step47 : ∀ d : Fin 19,
    treeStepClaim 47 (at47 d) (tree48 d) (targetGuard 48) := by
  unfold treeStepClaim
  decide +kernel

theorem step48 : ∀ d : Fin 19,
    treeStepClaim 48 (at48 d) (tree49 d) (targetGuard 49) := by
  unfold treeStepClaim
  decide +kernel

theorem step49 : ∀ d : Fin 19,
    treeStepClaim 49 (at49 d) (tree50 d) (targetGuard 50) := by
  unfold treeStepClaim
  decide +kernel

theorem step50 : ∀ d : Fin 19,
    treeStepClaim 50 (at50 d) (tree51 d) (targetGuard 51) := by
  unfold treeStepClaim
  decide +kernel

theorem step51 : ∀ d : Fin 19,
    treeStepClaim 51 (at51 d) (tree52 d) (targetGuard 52) := by
  unfold treeStepClaim
  decide +kernel

theorem step52 : ∀ d : Fin 19,
    treeStepClaim 52 (at52 d) (tree53 d) (targetGuard 53) := by
  unfold treeStepClaim
  decide +kernel

theorem finalProfile : ∀ d : Fin 19,
    (at53 d).all (fun q => decide (
      9≤d.val ∧ d.val≤18 ∧
      (q.getD 1 0=14 ↔ d.val=13 ∨ d.val=18) ∧
      (q.getD 1 0,q.getD 2 0)∈
        [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)] ∧
      (d.val=9 → q.getD 2 0∈[2,4,5]) ∧
      (d.val=15 → q.getD 2 0∈[2,5,7])))=true := by
  decide +kernel

#print axioms seedCover
#print axioms step45
#print axioms step46
#print axioms step47
#print axioms step48
#print axioms step49
#print axioms step50
#print axioms step51
#print axioms step52
#print axioms finalProfile
end W20ScalarT240.Terminal45TwelveFourteenFifthTrees
