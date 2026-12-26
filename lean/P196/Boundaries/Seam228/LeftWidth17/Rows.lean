import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftRotation0
import P196.Boundaries.UniformCaps.UniformCapAccounting.ScalarShift

/-! Exact constraint binding for the separately claimed left-width17 search.
This specializes the existing certified base table and odd-width/rotation
transport; it does not repeat a numerical table decision or charge proof. -/
namespace N76Left17CapSearch
open Agent2Exterior N76UniformCapGluing N76UniformCapAccounting
set_option Elab.async false

def residue (r t : Nat) : Int :=
  (left13Row 0 t + uniformHalf r t - uniformHalf 0 t) % 11

theorem returning_rows (r : Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningLeftCap r Q)
    (hw : (Q 0).length = 17) (t : Fin 228) :
    alternatingSum (Q t) % 11 = residue r t := by
  exact returning_left_from_base r 0 (left13Row 0) left13_rotation0_table
    Q hW h (by rw [hw]) t

theorem checked_rows (r : Nat) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : leftRowsB r rows = true)
    (hw : (rowFn rows 0).length = 17) (t : Fin 228) :
    alternatingSum (rowFn rows t) % 11 = residue r t := by
  exact checked_left_from_base r 0 (left13Row 0) left13_rotation0_table
    rows hW h (by rw [hw]) t

#print axioms returning_rows
#print axioms checked_rows
end N76Left17CapSearch
