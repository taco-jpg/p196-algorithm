import P196.Agent104P620Witness.ActualPrefix
/-! SOURCE_ONLY_UNCOMPILED executable companion for the preserved exploratory
four-step and seven-step original-forward tables. These #eval commands have
not been invoked. The main exclusion module uses the stronger 76-case
two-step lemma and the eight-case three-image identity instead. -/
namespace P196.Actual196NongrowthAdjacency.OneZeroFifthPreparation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
set_option autoImplicit false
structure Trace where
  sourceFifth : Nat
  words : List (List Nat)
  bits : List Nat
  deriving Repr, Inhabited

def advance (target : List Nat) (rows : List Trace) : List Trace :=
  rows.flatMap fun row =>
    [0,1].filterMap fun bit =>
      let next := forwardPrefix (row.words.getLastD []) bit
      if next.take 4 == target then
        some { sourceFifth := row.sourceFifth,
          words := row.words ++ [next], bits := row.bits ++ [bit] }
      else none

def explore (source : List Nat) (targets : List (List Nat)) : List Trace :=
  targets.foldl (fun rows target => advance target rows)
    ((List.range 19).map fun x => { sourceFifth := x,
      words := [source ++ [x]], bits := [] })

def fourStep (q r : Nat) : List Trace :=
  explore [16,13,5+9*q,9+9*r]
    [[7,11,9,14],[15,3,0,9],[6,9,3,10],[12,18,7,1]]

def sevenStep (q r u : Nat) : List Trace :=
  explore [2,1,13+q,u]
    [[4,3,6+2*q,7+2*r+5*q],[8,6,12+5*q,14+4*r-10*q],
      [16,13,5+9*q,9+9*r],[7,11,9,14],[15,3,0,9],
      [6,9,3,10],[12,18,7,1]]

def fourSurvivors : List Trace :=
  fourStep 0 0 ++ fourStep 0 1 ++ fourStep 1 1

def sevenSurvivors : List Trace :=
  sevenStep 0 0 3 ++ sevenStep 0 1 4 ++ sevenStep 0 1 9 ++ sevenStep 1 1 6

#eval fourSurvivors.length
#eval sevenSurvivors.length
#eval fourSurvivors
#eval sevenSurvivors
end P196.Actual196NongrowthAdjacency.OneZeroFifthPreparation
