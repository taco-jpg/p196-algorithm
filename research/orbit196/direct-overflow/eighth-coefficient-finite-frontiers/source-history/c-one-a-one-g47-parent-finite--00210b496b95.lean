import P196.Agent104P620Witness.FastInverse
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
SOURCE_ONLY_UNCOMPILED.
Complete finite four-J-parent restriction below the actual G47 H head.
The existing27 raw alternatives contain one original4194 rejection.
The remaining26 comprise22 saved dead roots and the four heads below.
Their closed58-row saved dependency certificate has maximum rank2,
so three further edges after J suffice. Live heads short-circuit.
No original inverse values or pruning labels are generated here;
the ordinary Lean finite obligation is new and still awaits compilation.
No actual-orbit, clock, width, or eighth-coordinate theorem is asserted.
-/
namespace Direct196Overflow.COneAOneG47ParentFinite
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FourParentHeads : List (List Nat) :=
  [[14,2,8,9,8,9,6],
   [14,2,8,18,8,18,6],
   [14,2,8,18,8,18,15],
   [14,11,17,18,8,9,6]]

def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem three_back_checked :
    (filteredPredecessors [5,7,10,17,17,17,15]).all (fun j =>
      if j ∈ FourParentHeads then true else
        (filteredPredecessors j).all (fun a =>
          (filteredPredecessors a).all (fun b =>
            (filteredPredecessors b).all (fun _ => false)))) = true := by
  decide +kernel

theorem four_of_three_back
    (j a b c : List Nat)
    (hj : j ∈ filteredPredecessors [5,7,10,17,17,17,15])
    (ha : a ∈ filteredPredecessors j)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b) :
    j ∈ FourParentHeads := by
  by_cases live : j ∈ FourParentHeads
  · exact live
  · have first := (List.all_eq_true.mp three_back_checked) j hj
    rw [if_neg live] at first
    have second := (List.all_eq_true.mp first) a ha
    have third := (List.all_eq_true.mp second) b hb
    have impossible : false = true := (List.all_eq_true.mp third) c hc
    exact False.elim (Bool.false_ne_true impossible)

#print axioms FourParentHeads
#print axioms filteredPredecessors
#print axioms four_of_three_back
end Direct196Overflow.COneAOneG47ParentFinite
