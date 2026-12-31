import P196.Agent104P620Witness.FastInverse
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
SOURCE_ONLY_UNCOMPILED.
Among the complete filtered G42-H parents with coefficient6=17,
twelve saved dead roots have132 unchanged dependency rows of maximum
rank4. Five further predecessor links remove exactly those roots.
The eight retained alternatives are short-circuited before their
predecessor lists are evaluated. No actual time/width or occurrence
is claimed by this finite theorem; no inverse or pruning is rerun.
-/
namespace Direct196Overflow.COneAOneG42EightGrandparentsFinite
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def EightJHeads : List (List Nat) :=
  [[14,2,8,9,4,3,17],
   [14,2,8,9,4,12,17],
   [14,2,8,18,4,3,17],
   [14,11,8,9,4,3,17],
   [14,11,8,18,4,12,17],
   [14,11,17,18,4,12,17],
   [14,11,17,18,13,3,17],
   [14,11,17,18,13,12,17]]

def filteredPredecessors (w : List Nat) : List (List Nat) :=
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome

set_option maxHeartbeats 0 in
private theorem five_back_checked :
    (filteredPredecessors [5,7,10,17,13,7,11]).all (fun g =>
      if g.getD 6 0=17 then
        if g ∈ EightJHeads then true else
          (filteredPredecessors g).all (fun a =>
            (filteredPredecessors a).all (fun b =>
              (filteredPredecessors b).all (fun c =>
                (filteredPredecessors c).all (fun d =>
                  (filteredPredecessors d).all (fun _ => false)))))
      else true) = true := by
  decide +kernel

theorem eight_of_five_back
    (g a b c d e : List Nat)
    (hg : g ∈ filteredPredecessors [5,7,10,17,13,7,11])
    (tail : g.getD 6 0=17)
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c)
    (he : e ∈ filteredPredecessors d) :
    g ∈ EightJHeads := by
  by_cases live : g ∈ EightJHeads
  · exact live
  · have first := (List.all_eq_true.mp five_back_checked) g hg
    rw [if_pos tail,if_neg live] at first
    have second := (List.all_eq_true.mp first) a ha
    have third := (List.all_eq_true.mp second) b hb
    have fourth := (List.all_eq_true.mp third) c hc
    have fifth := (List.all_eq_true.mp fourth) d hd
    have impossible : false = true := (List.all_eq_true.mp fifth) e he
    exact False.elim (Bool.false_ne_true impossible)

#print axioms EightJHeads
#print axioms filteredPredecessors
#print axioms eight_of_five_back
end Direct196Overflow.COneAOneG42EightGrandparentsFinite
