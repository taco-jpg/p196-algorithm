import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
SOURCE_ONLY_UNCOMPILED executable experiment model.
This finite search uses the ORIGINAL Transition, Terminal, carry and
nextColumns definitions. No theorem of search completeness is asserted.
Its output is diagnostic and does not establish orbit196 membership.
-/
namespace Direct196Overflow.AZeroFoldedPredecessorExperiment
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

def stepChoices (s : State) (y : Nat) : List (Nat × State) :=
  (List.range 19).flatMap fun x =>
    (List.range 2).filterMap fun b =>
      let t := nextState s x b
      if Transition s x t ∧ emit s x b=y then some (x,t) else none

def pairPaths (target : List Nat) :
    Nat → Nat → State → List Nat → List (List Nat × State)
  | 0,_,s,left => [(left,s)]
  | fuel+1,j,s,left =>
      (stepChoices s (target.getD j 0)).flatMap fun z =>
        pairPaths target fuel (j+1) z.2 (left ++ [z.1])

def completeWords (n g : Nat) (target : List Nat)
    (path : List Nat × State) : List (List Nat) :=
  let centers : List (Option Nat) :=
    if n%2=0 then [none] else (List.range 10).map (fun d => some (2*d))
  centers.filterMap fun center =>
    let word := path.1 ++ center.toList ++ path.1.reverse
    let q := fun i => word.getD i 0
    if Terminal path.2 center then
      if carry q n=g ∧
          (List.range target.length).all
            (fun j => decide (nextColumns q n j=target.getD j 0))=true
      then some word else none
    else none

def predecessorWords (target : List Nat) (g : Nat) : List (List Nat) :=
  let n := target.length-g
  if n=0 then [] else
    ((pairPaths target (n/2) 0 (initial g) []).flatMap
      (completeWords n g target)).eraseDups

def hFamily (m : Nat) : List Nat :=
  let left := [16] ++ List.replicate (m+2) 9 ++ [16,9,13,14]
  left ++ [18] ++ left.reverse

def parentLayer (words : List (List Nat)) (g : Nat) : List (List Nat) :=
  (words.flatMap (fun w => predecessorWords w g)).eraseDups

def nongrowingLayers : Nat → List (List Nat) → List (List Nat)
  | 0,words => words
  | n+1,words => nongrowingLayers n (parentLayer words 0)

def pCandidates (m : Nat) : List (List Nat) :=
  parentLayer (nongrowingLayers 4 [hFamily m]) 1

#print axioms predecessorWords
#print axioms pCandidates
end Direct196Overflow.AZeroFoldedPredecessorExperiment
