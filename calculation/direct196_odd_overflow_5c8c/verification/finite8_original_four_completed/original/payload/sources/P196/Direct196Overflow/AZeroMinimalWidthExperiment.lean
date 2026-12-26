import P196.Direct196Overflow.AZeroFoldedPredecessorExperiment

/-!
SOURCE_ONLY_UNCOMPILED diagnostic continuation.
Six explicit lower templates, original-prefix predecessor filtering,
and one finite lower-word certificate. No completeness theorem for the
search or the template list is asserted. No orbit196 membership is asserted.
-/
namespace Direct196Overflow.AZeroMinimalWidthExperiment
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
set_option autoImplicit false
set_option Elab.async false

def parameters : List (List Nat) :=
  [[16,0,4,5],[16,0,4,14],[16,0,13,5],
   [16,0,13,14],[16,9,13,5],[16,9,13,14]]

def hWord (m : Nat) (p : List Nat) : List Nat :=
  let left := [16] ++ List.replicate (m+2) 9 ++ p
  left ++ [18] ++ left.reverse

def growth (w : List Nat) : Nat :=
  carry (fun i => w.getD i 0) w.length

def normalizedWord (w : List Nat) : List Nat :=
  (List.range (w.length+growth w)).map
    (fun i => nextColumns (fun j => w.getD j 0) w.length i)

def lowerCheck (m : Nat) (w : List Nat) : Bool :=
  let g := normalizedWord w
  let f := normalizedWord g
  let e := normalizedWord f
  let d := normalizedWord e
  growth w == 1 && growth g == 0 && growth f == 1 && growth e == 0 &&
  g.getD 0 0 == 7 && g.getD 1 0 == 7 && f.getD 0 0 == 14 &&
  g.getD (m+7) 0 == 14 &&
  (List.range (m+7)).all (fun i => decide (g.getD i 0 < 10)) &&
  (List.range (m+1)).all (fun i => g.getD (i+2) 0 == 0) &&
  d.all (fun x => x == 0 || x == 11)

def parameterGrid : List (List Nat) :=
  (List.range 19).flatMap fun a =>
    (List.range 19).flatMap fun b =>
      (List.range 19).flatMap fun c =>
        (List.range 19).map fun d => [a,b,c,d]

def enumeratedParameters (m : Nat) : List (List Nat) :=
  parameterGrid.filter (fun p => lowerCheck m (hWord m p))

def pCandidatesFor (m : Nat) (p : List Nat) : List (List Nat) :=
  parentLayer (nongrowingLayers 4 [hWord m p]) 1

def hasPrefix (w p : List Nat) : Bool :=
  (List.range p.length).all (fun i => w.getD i 0 == p.getD i 0)

def coefficient (w : List Nat) (i : Nat) : Nat := w.getD i 0

def originalPrefixGate
    (totalL depth : Nat) (chain : List (List Nat)) (w : List Nat) : Bool :=
  let q := coefficient w
  let c := carry q
  let d := fun i => extended q w.length i
  match depth with
  | 1 => hasPrefix w [8,4,9] && (q 3 == 9 || q 3 == 14)
  | 2 => hasPrefix w [4,2,4] || hasPrefix w [4,2,7]
  | 3 => hasPrefix w [2,1,2] || hasPrefix w [2,1,3]
  | 4 =>
      let i3 := (chain.getD 1 []).getD 3 0
      hasPrefix w [1,0,11,3] &&
        ((i3 == 9 && c (totalL-6) == 0) ||
         (i3 == 14 && c (totalL-6) == 1))
  | 5 => hasPrefix w [10,9,1] && (q 3 == 2 || q 3 == 11) &&
      c 3 == 0 && d (totalL-6) == 1+c (totalL-6)
  | 6 => hasPrefix w [9,9,11] &&
      c 3 == 1 && d (totalL-7) == 1+c (totalL-7)
  | _ => false

def prefixLayers (totalL : Nat) :
    Nat → Nat → List (List (List Nat)) → List (List (List Nat))
  | 0,_,chains => chains
  | fuel+1,depth,chains =>
      let next := chains.flatMap fun chain =>
        let current := chain.getD (depth-1) []
        let g := if depth≤4 then 0 else 1
        (predecessorWords current g).filterMap fun w =>
          if originalPrefixGate totalL depth chain w
          then some (chain ++ [w]) else none
      prefixLayers totalL fuel (depth+1) next

def originalPrefixCandidates (m : Nat) (p : List Nat) :
    List (List (List Nat)) :=
  let h := hWord m p
  prefixLayers (h.length+2) 6 1 [[h]]

/-- Only these six finite lower words at m=4 are certified.
This does not claim that they exhaust a physical case. -/
theorem six_m4_templates_pass_lower_check :
    parameters.all (fun p => lowerCheck 4 (hWord 4 p)) = true := by
  decide

#print axioms six_m4_templates_pass_lower_check
#print axioms originalPrefixCandidates
end Direct196Overflow.AZeroMinimalWidthExperiment
