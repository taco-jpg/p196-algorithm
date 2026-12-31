import P196.Agent104P620Witness.FastInverse
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
SOURCE_ONLY_UNCOMPILED.
A finite predecessor restriction for the SAME saved G parent
[10,15,1,16,16,7,11]. All raw rows already exist in the retained cache.
The original Boolean4194 lookup filters each predecessor; no actual-orbit
claim, clock bound, width bound or realizability converse is asserted here.
The27 non-live H parents have saved filtered rank at most2, so three
further predecessor edges are needed to exclude them.
-/
namespace Direct196Overflow.COneAOneLiveParentFinite
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def LiveParentHeads : List (List Nat) :=
  [[14,2,8,9,8,5,0],
   [14,11,17,18,8,14,0],
   [14,11,17,18,17,5,0]]

def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem growing_parent_checked :
    fastPrefixPredecessors [10,15,1,16,16,7,11] =
      [[5,7,10,17,17,13,5]] := by
  decide +kernel

/-- The literal existing raw row has exactly one predecessor. -/
theorem raw_growing_parent (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [10,15,1,16,16,7,11]) :
    w = [5,7,10,17,17,13,5] := by
  rw [growing_parent_checked] at member
  exact List.mem_singleton.mp member

set_option maxHeartbeats 0 in
private theorem dead_three_checked :
    (filteredPredecessors [5,7,10,17,17,13,5]).all (fun a =>
      if a ∈ LiveParentHeads then true else
        (filteredPredecessors a).all (fun b =>
          (filteredPredecessors b).all (fun c =>
            (filteredPredecessors c).all (fun _ => false)))) = true := by
  decide +kernel

/-- After H -> a -> b -> c -> d, the SAME first row a is one of the
three retained heads. The three live cases are short-circuited before
their predecessor lists are evaluated by the finite certificate. -/
theorem live_of_three_back (a b c d : List Nat)
    (ha : a ∈ filteredPredecessors [5,7,10,17,17,13,5])
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    a ∈ LiveParentHeads := by
  by_cases live : a ∈ LiveParentHeads
  · exact live
  · have first := (List.all_eq_true.mp dead_three_checked) a ha
    rw [if_neg live] at first
    have second := (List.all_eq_true.mp first) b hb
    have third := (List.all_eq_true.mp second) c hc
    have impossible : false = true := (List.all_eq_true.mp third) d hd
    exact False.elim (Bool.false_ne_true impossible)

#print axioms LiveParentHeads
#print axioms filteredPredecessors
#print axioms raw_growing_parent
#print axioms live_of_three_back
end Direct196Overflow.COneAOneLiveParentFinite
