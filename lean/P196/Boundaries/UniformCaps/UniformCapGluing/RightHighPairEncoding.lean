import P196.Boundaries.UniformCaps.UniformCapGluing.RightHighPairProjection
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication

/-! Short necessary Boolean clauses from the already checked complete
high-frame pair support. The finite certificate below is checked in Lean;
the source enumeration is not a proof oracle. Only clauses involving a
source cell and the target are retained. No completeness or minimality of
this selected CNF, full-cap realizability, or P196 resolution is claimed.
Literal identifiers1..5 are the low-to-high bits of a,6..10 those of q,
and11..15 those of the actual target. Positive means the bit itself.
Every coefficient and exterior carry hypothesis is inherited unchanged
from the accepted Right228 projection. -/
namespace N76RightHighPairEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightZeroTripleCoherence N76RightHighPairProjection
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def pairBit (a q y p : Nat) : Bool :=
  if p<5 then a.testBit p
  else if p<10 then q.testBit (p-5)
  else y.testBit (p-10)

def pairLiteral (a q y : Nat) (l : Int) : Bool :=
  let b := pairBit a q y (l.natAbs-1)
  if 0<l then b else Bool.not b

def pairClause (a q y : Nat) (c : List Int) : Bool :=
  c.any (pairLiteral a q y)

def shortClauses : List (List Int) :=
[
  [2,-3,-15],
  [-2,-4,-15],
  [-3,-4,-15],
  [-3,-8,-15],
  [-3,-12,-15],
  [7,-8,-15],
  [-7,-9,-15],
  [-8,-9,-15],
  [-8,-12,-15],
  [-1,-2,3,-15],
  [1,2,-8,-15],
  [-1,-2,-8,-15],
  [-1,-2,-12,-15],
  [1,-3,6,-15],
  [1,-3,-7,-15],
  [1,-3,9,-15],
  [1,-3,-10,14],
  [1,-3,-10,-15],
  [1,-3,-11,-15],
  [1,-4,-8,-15],
  [-1,4,-8,-15],
  [-1,-4,-10,-15],
  [-1,4,-12,-15],
  [-1,-5,-8,14],
  [1,5,-8,-15],
  [-1,-5,-8,-15],
  [-1,-5,-12,-15],
  [1,6,-8,-15],
  [-1,-7,-12,-15],
  [1,-8,-11,-15],
  [-1,9,-12,-15],
  [-1,-10,-12,-15],
  [-2,3,5,-15],
  [-2,-3,-8,14],
  [2,-3,-10,14],
  [2,4,5,-15],
  [2,4,-8,-15],
  [-2,-4,-10,14],
  [2,4,-12,-15],
  [2,-5,-8,14],
  [2,-5,-8,-15],
  [-2,5,-8,-15],
  [-2,-5,-10,-13],
  [-2,-5,-10,-14],
  [-2,-5,-10,15],
  [2,-5,-12,-15],
  [-2,5,-12,-15],
  [-2,-5,-13,14],
  [-2,-5,14,15],
  [-2,6,-8,-15],
  [-2,-6,-12,-15],
  [-2,-7,-11,-15],
  [2,-7,-12,-15],
  [-2,7,-12,-15],
  [-2,-8,-11,-15],
  [2,9,-12,-15],
  [-2,-9,-12,-15],
  [2,-10,-12,-15],
  [-2,10,-12,-15],
  [-2,-10,-13,14],
  [-2,-10,14,15],
  [3,4,5,-15],
  [-3,-4,-10,14],
  [-3,6,7,-15],
  [-3,-6,-7,-15],
  [-3,6,-9,-15],
  [-3,-6,9,-15],
  [-3,-6,-10,14],
  [-3,6,10,-15],
  [-3,-6,-10,-15],
  [-3,6,-11,-15],
  [-3,-7,-8,14],
  [-3,7,9,-15],
  [-3,7,-10,14],
  [-3,7,-10,-15],
  [-3,-7,10,-15],
  [-3,-7,-11,-15],
  [-3,-8,12,14],
  [-3,-8,13,14],
  [-3,9,10,-15],
  [-3,9,-11,-15],
  [-3,-10,-11,14],
  [-3,-10,-11,-15],
  [-3,-10,-12,14],
  [-3,-10,-13,14],
  [-3,-10,14,15],
  [4,5,-8,-15],
  [4,5,-12,-15],
  [4,6,-8,-15],
  [4,-6,-12,-15],
  [4,7,-12,-15],
  [-4,-7,-12,-15],
  [4,-8,-11,-15],
  [4,-9,-12,-15],
  [-4,9,-12,-15],
  [4,10,-12,-15],
  [-4,-10,-12,-15],
  [-5,6,-8,14],
  [-5,6,-8,-15],
  [-5,-6,-9,-15],
  [-5,-6,-12,-15],
  [-5,7,-8,14],
  [-5,-7,-9,14],
  [-5,-7,-10,-13],
  [-5,-7,-10,-14],
  [-5,-7,-10,15],
  [5,-7,-12,-15],
  [-5,7,-12,-15],
  [-5,-7,-13,14],
  [-5,-7,14,15],
  [-5,-8,-9,14],
  [-5,-8,-11,14],
  [-5,-8,-11,-15],
  [-5,-8,-12,14],
  [-5,-8,-13,14],
  [-5,-8,14,15],
  [5,9,-12,-15],
  [-5,-9,-12,-15],
  [-5,-10,12,-13],
  [-5,-10,12,-14],
  [5,-10,-12,-15],
  [-5,10,-12,-15],
  [-5,-10,12,15],
  [-5,-10,13,-14],
  [-5,-10,-13,14],
  [-5,-10,13,15],
  [-5,-10,14,15],
  [-5,12,-13,14],
  [-5,12,14,15],
  [-5,13,14,15],
  [-6,-7,8,-15],
  [-6,-7,-12,-15],
  [6,-8,-11,-15],
  [-6,9,-12,-15],
  [-6,-10,-12,-15],
  [-7,8,10,-15],
  [7,9,10,-15],
  [7,9,-12,-15],
  [7,-10,-12,-15],
  [-7,10,-12,-15],
  [-7,-10,-13,14],
  [-7,-10,14,15],
  [8,9,10,-15],
  [9,10,-12,-15],
  [-10,12,-13,14],
  [-10,12,14,15],
  [-10,13,14,15]
]

theorem shortClauses_length : shortClauses.length=147 := by
  decide +kernel

theorem shortClauses_shape :
    shortClauses.all (fun c =>
      decide (c.length=3 ∨ c.length=4) &&
      c.all (fun l => decide (1≤l.natAbs ∧ l.natAbs≤15)))=true := by
  decide +kernel

private def rowTriples (a : Nat) : List (Nat × Nat × Nat) :=
  (List.range 19).flatMap fun q =>
    ((List.range 19).filter fun y => decide (HighPairAllowed a q y)).map fun y => (a,q,y)

private theorem row_check_00 :
    (rowTriples 0).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_01 :
    (rowTriples 1).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_02 :
    (rowTriples 2).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_03 :
    (rowTriples 3).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_04 :
    (rowTriples 4).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_05 :
    (rowTriples 5).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_06 :
    (rowTriples 6).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_07 :
    (rowTriples 7).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_08 :
    (rowTriples 8).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_09 :
    (rowTriples 9).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_10 :
    (rowTriples 10).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_11 :
    (rowTriples 11).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_12 :
    (rowTriples 12).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_13 :
    (rowTriples 13).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_14 :
    (rowTriples 14).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_15 :
    (rowTriples 15).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_16 :
    (rowTriples 16).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_17 :
    (rowTriples 17).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check_18 :
    (rowTriples 18).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  decide +kernel

private theorem row_check (a : Nat) (ha : a<19) :
    (rowTriples a).all (fun x =>
      shortClauses.all (pairClause x.1 x.2.1 x.2.2))=true := by
  match a with
  | 0 => exact row_check_00
  | 1 => exact row_check_01
  | 2 => exact row_check_02
  | 3 => exact row_check_03
  | 4 => exact row_check_04
  | 5 => exact row_check_05
  | 6 => exact row_check_06
  | 7 => exact row_check_07
  | 8 => exact row_check_08
  | 9 => exact row_check_09
  | 10 => exact row_check_10
  | 11 => exact row_check_11
  | 12 => exact row_check_12
  | 13 => exact row_check_13
  | 14 => exact row_check_14
  | 15 => exact row_check_15
  | 16 => exact row_check_16
  | 17 => exact row_check_17
  | 18 => exact row_check_18
  | n+19 => omega

/-- Each selected literal clause holds throughout the already checked
399-element bounded high-pair support, including either or both nines. -/
theorem pairClause_of_allowed (a q y : Nat)
    (ha : a<19) (hq : q<19) (hy : y<19)
    (h : HighPairAllowed a q y)
    (c : List Int) (hc : c∈shortClauses) : pairClause a q y c=true := by
  have hm : (a,q,y)∈rowTriples a := by
    apply List.mem_flatMap.mpr
    refine ⟨q,List.mem_range.mpr hq,?_⟩
    apply List.mem_map.mpr
    refine ⟨y,?_,rfl⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hy,by simpa only [decide_eq_true_eq] using h⟩
  have hr := (List.all_eq_true.mp (row_check a ha)) (a,q,y) hm
  exact (List.all_eq_true.mp hr) c hc

/-- Actual original228 high-frame consequence, arbitrary scalar rotation
and all real edges retained. Moving frames use target j; stationary frames
use j+1. No assumption about nine, low/high carry choices or constant width
is added. -/
theorem right228_high_pair_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=true)
    (hw : ∀ p : Fin 228, j+2≤(R p).length)
    (c : List Int) (hc : c∈shortClauses) :
    pairClause (coeff (R t) j) (coeff (R t) (j+1))
      (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) c=true := by
  have ha := right228_coefficient_le18 R rotation h t j
  have hq := right228_coefficient_le18 R rotation h t (j+1)
  have hy := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact pairClause_of_allowed _ _ _ (by omega) (by omega) (by omega)
    (right228_high_pair_projection R rotation h t j hH hw) c hc

#print axioms shortClauses_length
#print axioms shortClauses_shape
#print axioms pairClause_of_allowed
#print axioms right228_high_pair_clause
end N76RightHighPairEncoding
