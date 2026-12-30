import P196.ThreeLapSeamCycles.OpeningRootSuffix.Obstruction.Bridge

namespace N76RootSuffixCarry.Root114Finite
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76RootSuffixObstruction

set_option Elab.async false
set_option maxHeartbeats 4000000

def goodHeads : List Nat := [0,4,5,13,14]
def rejectedHeads : List Nat := [1,2,3,6,7,8,9,10,11,12,15,16,17,18]
def tails0 : List (List Nat) := [[1,1,1,4],[2,1,1,4],[3,1,1,4],[6,1,1,4],[7,1,1,4],[8,1,1,4],[9,1,1,4],[10,1,1,4],[11,1,1,4],[12,1,1,4],[15,1,1,4],[16,1,1,4],[17,1,1,4],[18,1,1,4]]
def tails1 : List (List Nat) := [[2,2,5],[3,2,5],[4,2,5],[7,2,5],[8,2,5],[9,2,5],[10,2,5],[11,2,5]]
def tails2 : List (List Nat) := [[0,5,10],[1,5,10],[2,5,10],[3,5,10],[4,4,10],[5,4,10],[6,4,10],[7,4,10],[8,4,10],[9,4,10],[9,5,10],[14,4,10],[15,4,10],[16,4,10],[17,4,10],[18,4,10]]
def tails3 : List (List Nat) := [[5,6],[6,6],[7,6],[8,5],[8,6],[9,5],[10,5],[11,5],[12,5],[13,5],[14,5],[14,6],[15,6]]
def tails4 : List (List Nat) := [[0,11],[1,11],[2,11],[3,11],[4,11],[5,11],[6,11],[7,11],[8,11],[8,13],[9,11],[9,13],[10,12],[10,13],[11,12],[11,13],[12,12],[13,12],[14,12],[15,12],[16,10],[16,12],[17,10],[17,12],[18,10]]
def tails5 : List (List Nat) := [[8],[9],[10]]
def tails6 : List (List Nat) := [[16],[17],[18]]
def tails7 : List (List Nat) := []

theorem check0 : ∀ d : Fin 19, ∀ c : Fin 2,
    ¬ (d.val ∈ goodHeads) →
    Good tails1 5 (evenTail [d.val,1,1,4] c.val 1 0) := by decide +kernel

theorem check1 : ∀ S ∈ tails1, S≠[] ∧
    ∀ c : Fin 2, Good tails2 10 (oddTail S c.val 5) := by decide +kernel

theorem check2 : ∀ S ∈ tails2, S≠[] ∧
    ∀ c : Fin 2, Good tails3 2 (evenTail S c.val 1 0) := by decide +kernel

theorem check3 : ∀ S ∈ tails3, S≠[] ∧
    ∀ c : Fin 2, Good tails4 4 (oddTail S c.val 2) := by decide +kernel

theorem check4 : ∀ S ∈ tails4, S≠[] ∧
    ∀ c : Fin 2, Good tails5 5 (evenTail S c.val 0 4) := by decide +kernel

theorem check5 : ∀ S ∈ tails5, S≠[] ∧
    ∀ c : Fin 2, Good tails6 10 (oddTail S c.val 5) := by decide +kernel

theorem check6 : ∀ S ∈ tails6, S≠[] ∧
    ∀ c : Fin 2, Good tails7 5 (evenTail S c.val 1 0) := by decide +kernel

#print axioms check0
#print axioms check1
#print axioms check2
#print axioms check3
#print axioms check4
#print axioms check5
#print axioms check6
end N76RootSuffixCarry.Root114Finite
