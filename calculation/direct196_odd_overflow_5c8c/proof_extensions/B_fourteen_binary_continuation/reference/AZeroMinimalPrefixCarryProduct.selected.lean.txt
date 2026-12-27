import P196.Direct196Overflow.AZeroMinimalWidthExperiment

/-!
SOURCE_ONLY_UNCOMPILED.
A finite five-row inverse product and one explicit m=17 witness.
The witness refutes the proposed prefix-only P exclusion; it is not
an original orbit196 history. No completeness theorem for the product
or the predecessor search is asserted. The earlier R row remains needed.
-/
namespace Direct196Overflow.AZeroMinimalPrefixCarryProduct
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroMinimalWidthExperiment
set_option autoImplicit false
set_option Elab.async false

/-- States and inputs are ordered I,J,K,L,P, bottom to top.
Every local choice reuses the original Transition and emit definitions. -/
def productStep : List State → Nat → List (List Nat × List State)
  | [],_ => [([],[])]
  | s::rest,y =>
      (stepChoices s y).flatMap fun z =>
        (productStep rest z.1).map fun w =>
          (z.1::w.1,z.2::w.2)

def initialProduct : List State :=
  [initial 0,initial 0,initial 0,initial 0,initial 1]

def originalProductGate
    (column : Nat) (old : List State) (z : List Nat × List State) : Bool :=
  let a := fun i => z.1.getD i 0
  let currentP := old.getD 4 (initial 1)
  let nextL := z.2.getD 3 (initial 0)
  match column with
  | 0 => z.1 == [8,4,2,1,10]
  | 1 => z.1 == [4,2,1,0,9]
  | 2 => a 0 == 9 && (a 1 == 4 || a 1 == 7) &&
      (a 2 == 2 || a 2 == 3) && a 3 == 11 && a 4 == 1
  | 3 => a 3 == 3 && (a 4 == 2 || a 4 == 11) &&
      currentP.low == 0 && currentP.delay.toNat == 1+currentP.high &&
      ((a 0 == 9 && nextL.high == 0) ||
       (a 0 == 14 && nextL.high == 1))
  | _ => true

def gatedProductStep (column : Nat) (old : List State) (y : Nat) :
    List (List Nat × List State) :=
  (productStep old y).filter (originalProductGate column old)

def centreCascade : List State → Nat → Option Nat
  | [],q => some q
  | s::rest,q =>
      if q≤18 ∧ q%2=0 ∧ (q+s.low)/10=s.high
      then centreCascade rest (2*((q+s.low)%10)) else none

def acceptsFiveRowCentre (states : List State) : Bool :=
  let p := states.getD 4 (initial 1)
  states.length == 5 && p.low == p.high &&
    centreCascade (states.take 4).reverse (2*p.delay.toNat) == some 18

def p17 : List Nat :=
  [10,9,1,2,2,2,1,9,10,9,1,0,9,5,18,9,6,0,18,12,9,8,3,1,1,3,8,9,12,18,0,6,9,18,5,9,0,1,9,10,9,1,2,2,2,1,9,10]

def l17 : List Nat :=
  [1,0,11,3,4,4,3,11,0,0,11,1,9,14,14,8,16,6,9,12,2,18,11,4,2,4,11,18,2,12,9,6,16,8,14,14,9,1,11,0,0,11,3,4,4,3,11,0,1]

def k17 : List Nat :=
  [2,1,2,7,8,8,7,2,1,1,2,4,9,9,9,18,12,14,9,4,6,17,3,9,4,9,3,17,6,4,9,14,12,18,9,9,9,4,2,1,1,2,7,8,8,7,2,1,2]

def j17 : List Nat :=
  [4,2,4,14,16,16,14,4,2,2,4,9,9,9,9,17,6,9,9,9,13,14,7,18,8,18,7,14,13,9,9,9,6,17,9,9,9,9,4,2,2,4,14,16,16,14,4,2,4]

def i17 : List Nat :=
  [8,4,9,9,14,14,9,9,4,4,9,9,9,9,9,14,14,9,9,9,7,9,16,16,18,16,16,9,7,9,9,9,14,14,9,9,9,9,9,4,4,9,9,14,14,9,9,4,8]

def h17 : List Nat :=
  [16,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,16,9,13,14,18,14,13,9,16,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,16]

def finiteFoldedWord (w : List Nat) : Bool :=
  !w.isEmpty && decide (0<w.getD 0 0) &&
  w.all (fun q => decide (q≤18)) && w.reverse == w &&
  (w.length%2 == 0 || w.getD (w.length/2) 0 % 2 == 0)

/-- Exact five consecutive normalization maps for the concrete witness.
This is not a search-completeness assertion. -/
theorem seventeen_five_normalization_maps
    :
    normalizedWord p17=l17 ∧ normalizedWord l17=k17 ∧
    normalizedWord k17=j17 ∧ normalizedWord j17=i17 ∧
    normalizedWord i17=h17 := by
  decide

/-- The full concrete words have the expected sizes, carries, and
folded-word constraints; the lower binary-D check also passes. -/
theorem seventeen_word_and_lower_checks
    :
    [p17,l17,k17,j17,i17,h17].map List.length = [48,49,49,49,49,49] ∧
    [p17,l17,k17,j17,i17,h17].map growth = [1,0,0,0,0,1] ∧
    [p17,l17,k17,j17,i17,h17].all finiteFoldedWord = true ∧
    h17 = hWord 17 [16,9,13,14] ∧ lowerCheck 17 h17 = true := by
  decide

/-- All original prefix gates through P hold simultaneously.
The original R gate and original orbit-membership are not included. -/
theorem seventeen_original_prefix_gates_through_P
    :
    originalPrefixGate 51 1 [h17] i17 = true ∧
    originalPrefixGate 51 2 [h17,i17] j17 = true ∧
    originalPrefixGate 51 3 [h17,i17,j17] k17 = true ∧
    originalPrefixGate 51 4 [h17,i17,j17,k17] l17 = true ∧
    originalPrefixGate 51 5 [h17,i17,j17,k17,l17] p17 = true := by
  decide

/-- The existing bounded-by-width predecessor algorithm returns no R
for this particular P. Its general completeness remains unproved. -/
theorem seventeen_first_P_has_empty_R_search
    :
    predecessorWords p17 1 = [] := by
  decide

#print axioms seventeen_five_normalization_maps
#print axioms seventeen_word_and_lower_checks
#print axioms seventeen_original_prefix_gates_through_P
#print axioms seventeen_first_P_has_empty_R_search
end Direct196Overflow.AZeroMinimalPrefixCarryProduct
