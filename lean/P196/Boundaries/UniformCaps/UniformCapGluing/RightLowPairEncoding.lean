import P196.Boundaries.UniformCaps.UniformCapGluing.RightLowPairProjection
import P196.Boundaries.UniformCaps.UniformCapGluing.RightHighPairEncoding
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication

/-! Short necessary Boolean clauses for the complete low-frame pair support.
The existing high-pair encoding supplies the shared three-coefficient bit and
literal interpretation. The new finite certificate checks only these low-frame
clauses; it claims no CNF completeness or realizability of a cap. -/
namespace N76RightLowPairEncoding
open N76UniformCapGluing N76UniformCapPrefixGraph N76RightInteriorCoherence
open N76RightZeroTripleCoherence N76RightLowPairProjection N76RightHighPairEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def shortClauses : List (List Int) :=
[
  [6,-8,-15],
  [6,-11,-12],
  [-6,-11,-15],
  [7,-8,-15],
  [-7,-9,-15],
  [-7,-10,-13],
  [-7,-10,-14],
  [-7,-10,15],
  [-8,-9,-15],
  [-8,-11,-15],
  [-8,-12,-15],
  [-10,13,-14],
  [-10,-13,14],
  [-10,13,15],
  [-10,14,15],
  [-3,4,6,-12],
  [-3,4,-8,-15],
  [4,5,6,-12],
  [4,5,-8,-15],
  [-5,-6,-9,-15],
  [-5,-6,11,-12],
  [-5,6,11,12],
  [-5,-6,-12,-15],
  [6,-7,8,-14],
  [6,-7,-8,14],
  [-6,-7,8,-15],
  [6,-7,-9,-13],
  [6,7,-9,-14],
  [6,7,9,-15],
  [6,7,-10,13],
  [6,7,-10,14],
  [6,7,-10,-15],
  [6,-7,10,-15],
  [-6,-7,-11,12],
  [-6,-7,-12,-15],
  [6,8,-9,-13],
  [6,8,-9,-14],
  [6,-8,9,14],
  [6,8,10,-14],
  [-6,-8,-11,12],
  [6,8,13,-14],
  [6,-8,13,14],
  [6,9,10,-15],
  [-6,9,-11,12],
  [-6,9,-12,-15],
  [-6,-9,12,-15],
  [6,-9,-13,-14],
  [-6,-10,-11,12],
  [-6,-10,-11,13],
  [-6,-10,-11,14],
  [-6,-10,12,-13],
  [-6,-10,-12,13],
  [-6,-10,12,-14],
  [-6,-10,-12,14],
  [-6,-10,-12,-15],
  [-6,-10,12,15],
  [-6,-11,12,-13],
  [-6,-11,12,14],
  [7,8,-9,-13],
  [-7,8,-9,-14],
  [-7,-8,-9,14],
  [7,-8,9,14],
  [-7,8,10,-15],
  [-7,8,-11,-14],
  [-7,-8,-11,14],
  [-7,8,-12,-14],
  [-7,-8,-12,14],
  [-7,8,-13,-14],
  [-7,-8,-13,14],
  [7,-8,13,14],
  [-7,-8,14,15],
  [7,9,10,-15],
  [-7,-9,-11,-13],
  [7,9,-11,-15],
  [-7,-9,-12,-13],
  [7,-9,-12,-14],
  [7,9,-12,-15],
  [7,-9,-13,-14],
  [-7,-10,-11,-12],
  [7,-10,-11,13],
  [7,-10,-11,14],
  [7,-10,-11,-15],
  [-7,10,-11,-15],
  [7,-10,-12,13],
  [7,-10,-12,14],
  [7,-10,-12,-15],
  [-7,10,-12,-15],
  [8,9,10,-15],
  [8,-9,-11,-13],
  [8,-9,11,-14],
  [-8,9,-11,14],
  [8,-9,-12,-13],
  [8,-9,-12,-14],
  [-8,9,-12,14],
  [8,-9,-13,-14],
  [-8,9,-13,14],
  [-8,-9,13,14],
  [-8,9,14,15],
  [8,10,-12,-14],
  [8,10,-13,-14],
  [-8,-11,13,14],
  [8,-12,13,-14],
  [-8,-12,13,14],
  [-8,13,14,15],
  [9,10,-11,-15],
  [9,10,-12,-15],
  [-9,-11,-13,-14],
  [-9,-12,-13,-14],
  [-10,-11,-12,13],
  [-10,-11,-12,14]
]

theorem shortClauses_length : shortClauses.length=110 := by
  decide +kernel

theorem shortClauses_shape :
    shortClauses.all (fun c =>
      decide (c.length=3 ∨ c.length=4) &&
      c.all (fun l => decide (1≤l.natAbs ∧ l.natAbs≤15)))=true := by
  decide +kernel

private def rowTriples (a : Nat) : List (Nat × Nat × Nat) :=
  (List.range 19).flatMap fun q =>
    (lowPairCases a q).map fun y => (a,q,y)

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
741-entry bounded low-pair support, including either or both nines. -/
theorem pairClause_of_allowed (a q y : Nat)
    (ha : a<19) (hq : q<19) (hy : y<19)
    (h : LowPairAllowed a q y)
    (c : List Int) (hc : c∈shortClauses) : pairClause a q y c=true := by
  have hh : (a,q,y)∈lowPairTriples :=
    (low_pair_table_membership a q y).mpr ⟨ha,hq,hy,h⟩
  simp only [lowPairTriples,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq] at hh
  obtain ⟨a',_,q',hq',y',hy',rfl,rfl,rfl⟩ := hh
  have hm : (a',q',y')∈rowTriples a' := by
    apply List.mem_flatMap.mpr
    refine ⟨q',List.mem_range.mpr hq',?_⟩
    exact List.mem_map.mpr ⟨y',hy',rfl⟩
  have hr := (List.all_eq_true.mp (row_check a' ha)) (a',q',y') hm
  exact (List.all_eq_true.mp hr) c hc

/-- Actual original228 low-frame consequence, arbitrary scalar rotation
and all real edges retained. Moving frames use target j; stationary frames
use j+1. No assumption about nine, low/high carry choices or constant width
is added. -/
theorem right228_low_pair_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length)
    (c : List Int) (hc : c∈shortClauses) :
    pairClause (coeff (R t) j) (coeff (R t) (j+1))
      (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) c=true := by
  have ha := right228_coefficient_le18 R rotation h t j
  have hq := right228_coefficient_le18 R rotation h t (j+1)
  have hy := right228_coefficient_le18 R rotation h (nextPhase t)
    (if Six.moving t then j else j+1)
  exact pairClause_of_allowed _ _ _ (by omega) (by omega) (by omega)
    (right228_low_pair_projection R rotation h t j hH hw) c hc

#print axioms shortClauses_length
#print axioms shortClauses_shape
#print axioms pairClause_of_allowed
#print axioms right228_low_pair_clause
end N76RightLowPairEncoding
