import P196.Foundations.LychrelDigitSums

/-!
Finite certificates in a necessary four-column PORT MODEL.
These are not canonical numbers or ordinary-orbit witnesses. The model keeps
both carry directions on every local edge, but omits whole-word interior,
center, and across-row tail realizability. Its actual-source reading requires
width at least four. A reachable model cycle obstructs a pure four-column
predecessor-DAG exclusion; it does not settle any196 claim.
Status: complete excluded source; native verification pending.
-/
namespace P196.Direct196Nongrowth.Prefix1715PortModel
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure PortEdge where
  target : List Nat
  source : List Nat
  low : List Nat
  back : List Nat
  growth : Nat
deriving Repr, DecidableEq

def edgeValid (e : PortEdge) : Bool :=
  decide (e.target.length = 4) && decide (e.source.length = 4) &&
  decide (e.low.length = 5) && decide (e.back.length = 5) &&
  decide (0 < e.source[0]!) && decide (e.growth ≤ 1) &&
  e.target.all (fun x => decide (x ≤ 18)) &&
  e.source.all (fun x => decide (x ≤ 18)) &&
  e.low.all (fun x => decide (x ≤ 1)) &&
  e.back.all (fun x => decide (x ≤ 1)) &&
  (e.low[0]! == 0) && (e.back[0]! == e.growth) &&
  (List.range 4).all (fun i =>
    let x := e.source[i]!
    let lo := e.low[i]!
    let nextBack := e.back[i+1]!
    let emitted :=
      if e.growth = 0 then (x+lo)%10 + (x+nextBack)%10
      else if i = 0 then x%10 + 1
      else (x+lo)%10 + (e.source[i-1]! + e.back[i]!)%10
    (e.low[i+1]! == (x+lo)/10) &&
    (e.back[i]! == (x+nextBack)/10) &&
    (e.target[i]! == emitted))

def chainValid (start : List Nat) : List PortEdge → Bool
  | [] => true
  | e :: es => decide (e.target = start) && edgeValid e && chainValid e.source es

def chainEnd (start : List Nat) : List PortEdge → List Nat
  | [] => start
  | e :: es => chainEnd e.source es

def cycle21 : List PortEdge := [
  { target := [1, 7, 15, 10], source := [10, 6, 9, 1], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [10, 6, 9, 1], source := [9, 16, 11, 9], low := [0, 0, 1, 1, 1], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [9, 16, 11, 9], source := [18, 7, 4, 14], low := [0, 1, 0, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [18, 7, 4, 14], source := [9, 3, 12, 6], low := [0, 0, 0, 1, 0], back := [0, 0, 1, 0, 1], growth := 0 },
  { target := [9, 3, 12, 6], source := [4, 11, 15, 12], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 1], growth := 0 },
  { target := [4, 11, 15, 12], source := [13, 7, 8, 13], low := [0, 1, 0, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [13, 7, 8, 13], source := [6, 13, 13, 16], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [6, 13, 13, 16], source := [15, 7, 6, 9], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 1, 1], growth := 1 },
  { target := [15, 7, 6, 9], source := [7, 13, 12, 14], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [7, 13, 12, 14], source := [16, 15, 15, 8], low := [0, 1, 1, 1, 0], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [16, 15, 15, 8], source := [8, 7, 17, 13], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 },
  { target := [8, 7, 17, 13], source := [17, 9, 7, 15], low := [0, 1, 1, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [17, 9, 7, 15], source := [8, 14, 13, 7], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 0], growth := 0 },
  { target := [8, 14, 13, 7], source := [17, 15, 16, 9], low := [0, 1, 1, 1, 1], back := [1, 1, 1, 1, 1], growth := 1 },
  { target := [17, 15, 16, 9], source := [8, 17, 17, 14], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [8, 17, 17, 14], source := [4, 8, 18, 16], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 },
  { target := [4, 8, 18, 16], source := [2, 4, 9, 8], low := [0, 0, 0, 0, 0], back := [0, 0, 0, 0, 0], growth := 0 },
  { target := [2, 4, 9, 8], source := [11, 2, 7, 10], low := [0, 1, 0, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [11, 2, 7, 10], source := [5, 11, 3, 5], low := [0, 0, 1, 0, 0], back := [0, 1, 0, 0, 0], growth := 0 },
  { target := [5, 11, 3, 5], source := [2, 15, 11, 2], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 0], growth := 0 },
  { target := [2, 15, 11, 2], source := [1, 7, 15, 10], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 }
]

def access11 : List PortEdge := [
  { target := [1, 7, 15, 11], source := [10, 6, 9, 2], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [10, 6, 9, 2], source := [9, 16, 11, 9], low := [0, 0, 1, 1, 1], back := [1, 1, 1, 1, 1], growth := 1 },
  { target := [9, 16, 11, 9], source := [18, 7, 4, 5], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [18, 7, 4, 5], source := [9, 3, 12, 2], low := [0, 0, 0, 1, 0], back := [0, 0, 1, 0, 0], growth := 0 },
  { target := [9, 3, 12, 2], source := [4, 11, 15, 10], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 1], growth := 0 },
  { target := [4, 11, 15, 10], source := [13, 7, 8, 2], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [13, 7, 8, 2], source := [6, 13, 13, 10], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 1], growth := 0 },
  { target := [6, 13, 13, 10], source := [15, 7, 6, 4], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [15, 7, 6, 4], source := [7, 13, 12, 11], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 1], growth := 0 },
  { target := [7, 13, 12, 11], source := [16, 15, 15, 5], low := [0, 1, 1, 1, 0], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [16, 15, 15, 5], source := [8, 7, 17, 12], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 0], growth := 0 },
  { target := [8, 7, 17, 12], source := [17, 9, 7, 14], low := [0, 1, 1, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [17, 9, 7, 14], source := [8, 14, 13, 6], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 1], growth := 0 },
  { target := [8, 14, 13, 6], source := [17, 15, 16, 9], low := [0, 1, 1, 1, 1], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [17, 15, 16, 9], source := [8, 17, 17, 14], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [8, 17, 17, 14], source := [4, 8, 18, 16], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 },
  { target := [4, 8, 18, 16], source := [2, 4, 9, 8], low := [0, 0, 0, 0, 0], back := [0, 0, 0, 0, 0], growth := 0 },
  { target := [2, 4, 9, 8], source := [11, 2, 7, 10], low := [0, 1, 0, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [11, 2, 7, 10], source := [5, 11, 3, 5], low := [0, 0, 1, 0, 0], back := [0, 1, 0, 0, 0], growth := 0 },
  { target := [5, 11, 3, 5], source := [2, 15, 11, 2], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 0], growth := 0 },
  { target := [2, 15, 11, 2], source := [1, 7, 15, 10], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 }
]

def access14 : List PortEdge := [
  { target := [1, 7, 15, 14], source := [10, 6, 9, 5], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [10, 6, 9, 5], source := [9, 16, 11, 12], low := [0, 0, 1, 1, 1], back := [1, 1, 1, 1, 0], growth := 1 },
  { target := [9, 16, 11, 12], source := [18, 7, 4, 8], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [18, 7, 4, 8], source := [9, 3, 12, 3], low := [0, 0, 0, 1, 0], back := [0, 0, 1, 0, 1], growth := 0 },
  { target := [9, 3, 12, 3], source := [4, 11, 15, 11], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [4, 11, 15, 11], source := [13, 7, 8, 3], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [13, 7, 8, 3], source := [6, 13, 13, 11], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [6, 13, 13, 11], source := [15, 7, 6, 5], low := [0, 1, 0, 0, 0], back := [1, 0, 0, 0, 0], growth := 1 },
  { target := [15, 7, 6, 5], source := [7, 13, 12, 12], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [7, 13, 12, 12], source := [16, 15, 15, 6], low := [0, 1, 1, 1, 0], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [16, 15, 15, 6], source := [8, 7, 17, 12], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 },
  { target := [8, 7, 17, 12], source := [17, 9, 7, 14], low := [0, 1, 1, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [17, 9, 7, 14], source := [8, 14, 13, 6], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 1], growth := 0 },
  { target := [8, 14, 13, 6], source := [17, 15, 16, 9], low := [0, 1, 1, 1, 1], back := [1, 1, 1, 0, 0], growth := 1 },
  { target := [17, 15, 16, 9], source := [8, 17, 17, 14], low := [0, 0, 1, 1, 1], back := [0, 1, 1, 1, 0], growth := 0 },
  { target := [8, 17, 17, 14], source := [4, 8, 18, 16], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 },
  { target := [4, 8, 18, 16], source := [2, 4, 9, 8], low := [0, 0, 0, 0, 0], back := [0, 0, 0, 0, 0], growth := 0 },
  { target := [2, 4, 9, 8], source := [11, 2, 7, 10], low := [0, 1, 0, 0, 1], back := [1, 0, 0, 1, 0], growth := 1 },
  { target := [11, 2, 7, 10], source := [5, 11, 3, 5], low := [0, 0, 1, 0, 0], back := [0, 1, 0, 0, 0], growth := 0 },
  { target := [5, 11, 3, 5], source := [2, 15, 11, 2], low := [0, 0, 1, 1, 0], back := [0, 1, 1, 0, 0], growth := 0 },
  { target := [2, 15, 11, 2], source := [1, 7, 15, 10], low := [0, 0, 0, 1, 1], back := [0, 0, 1, 1, 1], growth := 0 }
]

theorem model_fourth10_cycle :
    ∃ c : List PortEdge, c ≠ [] ∧
      chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := by
  exact ⟨cycle21, by decide, by decide, by decide⟩

theorem model_fourth11_reaches_cycle :
    ∃ p c : List PortEdge,
      chainValid [1,7,15,11] p = true ∧
      chainEnd [1,7,15,11] p = [1,7,15,10] ∧
      c ≠ [] ∧ chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := by
  exact ⟨access11, cycle21, by decide, by decide, by decide, by decide, by decide⟩

theorem model_fourth14_reaches_cycle :
    ∃ p c : List PortEdge,
      chainValid [1,7,15,14] p = true ∧
      chainEnd [1,7,15,14] p = [1,7,15,10] ∧
      c ≠ [] ∧ chainValid [1,7,15,10] c = true ∧
      chainEnd [1,7,15,10] c = [1,7,15,10] := by
  exact ⟨access14, cycle21, by decide, by decide, by decide, by decide, by decide⟩

#print axioms model_fourth10_cycle
#print axioms model_fourth11_reaches_cycle
#print axioms model_fourth14_reaches_cycle
end P196.Direct196Nongrowth.Prefix1715PortModel
