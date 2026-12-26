import P196.Boundaries.UniformCaps.UniformLeftTemporal.Returning
import P196.Boundaries.UniformCaps.UniformLeftTailDomains.Certificate

/-! Root-domain pruning for physical returning left caps. The five
necessary transitions retain the same physical rows and prefix carries. -/
namespace N76UniformLeftTemporal
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTailTemporal N76UniformLeftTailDomains
set_option Elab.async false
set_option maxRecDepth 10000

/-- The finite five-edge certificate constrains the actual last two
coefficients of every returning left cap of width at least three. -/
theorem returning_left_root_domain (r : Fin 6) (Q : Nat → List Nat)
    (h : ReturningLeftCap r.val Q) (hw : 3≤(Q 0).length) :
    RootDomain r.val (tail1 (Q 0)) (tail0 (Q 0)) := by
  apply five_edge_root_domain r
    (tail1 (Q 226)) (tail0 (Q 226))
    (tail1 (Q 227)) (tail0 (Q 227))
    (tail1 (Q 0)) (tail0 (Q 0))
    (tail1 (Q 1)) (tail0 (Q 1))
    (tail1 (Q 2)) (tail0 (Q 2))
    (tail1 (Q 3)) (tail0 (Q 3))
    (tail2 (Q 226)) (exitCarry (prefix3 (Q 226)) (tableFrame (226%76)).lowIn)
    (tail2 (Q 227)) (exitCarry (prefix3 (Q 227)) (tableFrame (227%76)).lowIn)
    (tail2 (Q 0)) (exitCarry (prefix3 (Q 0)) (tableFrame (0%76)).lowIn)
    (tail2 (Q 1)) (exitCarry (prefix3 (Q 1)) (tableFrame (1%76)).lowIn)
    (tail2 (Q 2)) (exitCarry (prefix3 (Q 2)) (tableFrame (2%76)).lowIn)
  · exact returning_left_two_tail r.val Q h hw 226 (by decide)
  · exact returning_left_two_tail r.val Q h hw 227 (by decide)
  · exact returning_left_two_tail r.val Q h hw 0 (by decide)
  · exact returning_left_two_tail r.val Q h hw 1 (by decide)
  · exact returning_left_two_tail r.val Q h hw 2 (by decide)

/-- A successful canonical left-cap checker has the same root-domain bound. -/
theorem checked_left_root_domain (r : Fin 6) (rows : List (List Nat))
    (h : leftRowsB r.val rows=true) (hw : 3≤(rowFn rows 0).length) :
    RootDomain r.val (tail1 (rowFn rows 0)) (tail0 (rowFn rows 0)) := by
  exact returning_left_root_domain r (rowFn rows)
    (returning_left_of_checked r.val rows h) hw

#print axioms returning_left_root_domain
#print axioms checked_left_root_domain
end N76UniformLeftTemporal
