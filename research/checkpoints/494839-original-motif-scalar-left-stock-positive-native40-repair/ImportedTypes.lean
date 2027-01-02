import P196.OriginalMotifScalarLeftStockPositive
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifScalarLeftStockPositive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (q : Nat) (xs : List Nat),
    Nat :=
  @P196.OriginalMotifScalarLeftStockPositive.leftStock

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hg : e.overflow = 1),
    0 < leftStock q a.left :=
  @P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∀ j, j ≤ p →
      0 < leftStock ((f j).motif.getD 0 0) (f j).left :=
  @P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∀ j, j ≤ p →
      (f j).left = (f j).left.dropLast ++ (f j).motif :=
  @P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last

#print axioms P196.OriginalMotifScalarLeftStockPositive.leftStock
#print axioms P196.OriginalMotifScalarLeftStockPositive.scalar_growth_left_stock_pos
#print axioms P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_stock_pos
#print axioms P196.OriginalMotifScalarLeftStockPositive.returned_scalar_left_last
