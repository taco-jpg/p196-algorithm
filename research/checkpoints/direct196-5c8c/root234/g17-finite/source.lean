import P196.Agent104P620Witness.FastInverse
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
SOURCE_ONLY_UNCOMPILED.
Complete finite eight-parent restriction for the saved G17 raw33 row.
The original Boolean4194 lookup removes one raw alternative. Among the
remaining32, the24 non-live H parents have a closed94-row saved
dependency set of maximum rank3; four further edges beyond H exclude
them. The eight retained H alternatives are short-circuited before
their predecessor lists are evaluated. One of these eight has the
separately accepted actual D-cap; this finite theorem does not use it.
No actual-orbit occurrence, clock bound or width bound is asserted.
-/
namespace Direct196Overflow.COneAOneG17ParentFinite
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def EightParentHeads : List (List Nat) :=
  [[9,16,12,4,3,4,7],
   [9,16,12,4,3,4,16],
   [9,16,12,4,3,13,7],
   [9,16,12,4,3,13,16],
   [9,16,12,4,12,4,7],
   [9,16,12,4,12,4,16],
   [9,16,12,13,12,4,7],
   [9,16,12,13,12,13,16]]

def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem four_back_checked :
    (filteredPredecessors [10,6,10,7,7,7,11]).all (fun g =>
      if g ∈ EightParentHeads then true else
        (filteredPredecessors g).all (fun a =>
          (filteredPredecessors a).all (fun b =>
            (filteredPredecessors b).all (fun c =>
              (filteredPredecessors c).all (fun _ => false))))) = true := by
  decide +kernel

/-- Along G17 -> g -> a -> b -> c -> d, the SAME first predecessor g
belongs to the retained eight-head list. All edges use the original
raw predecessor function followed by its original4194 Boolean filter. -/
theorem eight_of_four_back
    (g a b c d : List Nat)
    (hg : g ∈ filteredPredecessors [10,6,10,7,7,7,11])
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    g ∈ EightParentHeads := by
  by_cases live : g ∈ EightParentHeads
  · exact live
  · have first := (List.all_eq_true.mp four_back_checked) g hg
    rw [if_neg live] at first
    have second := (List.all_eq_true.mp first) a ha
    have third := (List.all_eq_true.mp second) b hb
    have fourth := (List.all_eq_true.mp third) c hc
    have impossible : false = true := (List.all_eq_true.mp fourth) d hd
    exact False.elim (Bool.false_ne_true impossible)

#print axioms EightParentHeads
#print axioms filteredPredecessors
#print axioms eight_of_four_back
end Direct196Overflow.COneAOneG17ParentFinite
