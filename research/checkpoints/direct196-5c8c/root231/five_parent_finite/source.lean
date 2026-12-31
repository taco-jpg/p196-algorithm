import P196.Agent104P620Witness.FastInverse
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
SOURCE_ONLY_UNCOMPILED.
Complete finite five-parent restriction for the saved C1a1 raw64 row.
The original Boolean4194 lookup removes16 raw alternatives. Among the
remaining48, the43 non-live G parents have a closed111-row saved
dependency set of maximum rank3; four further edges beyond G exclude
them. The five retained G alternatives are short-circuited before
their predecessor lists are evaluated by this finite certificate.
No actual-orbit occurrence, clock bound or width bound is asserted.
-/
namespace Direct196Overflow.COneAOneFiveParentFinite
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FiveParentHeads : List (List Nat) :=
  [[10,6,10,7,7,7,11],
   [10,15,1,16,7,16,2],
   [10,15,1,16,16,7,11],
   [10,15,1,16,16,16,2],
   [10,15,1,16,16,16,11]]

def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem four_back_checked :
    (filteredPredecessors [1,7,7,8,14,14,9]).all (fun g =>
      if g ∈ FiveParentHeads then true else
        (filteredPredecessors g).all (fun a =>
          (filteredPredecessors a).all (fun b =>
            (filteredPredecessors b).all (fun c =>
              (filteredPredecessors c).all (fun _ => false))))) = true := by
  decide +kernel

/-- Along R -> g -> a -> b -> c -> d, the SAME first predecessor g
belongs to the retained five-head list. All edges use the original
raw predecessor function followed by its original4194 Boolean filter. -/
theorem five_of_four_back
    (g a b c d : List Nat)
    (hg : g ∈ filteredPredecessors [1,7,7,8,14,14,9])
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    g ∈ FiveParentHeads := by
  by_cases live : g ∈ FiveParentHeads
  · exact live
  · have first := (List.all_eq_true.mp four_back_checked) g hg
    rw [if_neg live] at first
    have second := (List.all_eq_true.mp first) a ha
    have third := (List.all_eq_true.mp second) b hb
    have fourth := (List.all_eq_true.mp third) c hc
    have impossible : false = true := (List.all_eq_true.mp fourth) d hd
    exact False.elim (Bool.false_ne_true impossible)

#print axioms FiveParentHeads
#print axioms filteredPredecessors
#print axioms five_of_four_back
end Direct196Overflow.COneAOneFiveParentFinite
