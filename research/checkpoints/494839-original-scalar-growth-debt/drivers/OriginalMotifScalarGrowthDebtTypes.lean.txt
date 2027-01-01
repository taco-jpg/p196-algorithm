import P196.OriginalMotifScalarGrowthDebt

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hg : e.overflow = 1),
    let K := (a.left.reverse.takeWhile (fun x => decide (x = q))).length
    let C := (a.left.reverse.takeWhile
      (fun x => decide (x % 9 = q % 9))).length
    let Kout := (e.outLeft.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    let z := C-K
    K ≤ C ∧ Kout + 1 = K + z ∧
      (e.outLeft.length - Kout) + z = (a.left.length - K) + 1 :=
  @P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (j : Nat) (hj : j < p)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : (f j).motif = [q]) (hg : (e j hj).overflow = 1),
    let K := ((f j).left.reverse.takeWhile (fun x => decide (x = q))).length
    let C := ((f j).left.reverse.takeWhile
      (fun x => decide (x % 9 = q % 9))).length
    let Knext := ((f (j+1)).left.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    let z := C-K
    K ≤ C ∧ Knext + 1 = K + z ∧
      ((f (j+1)).left.length - Knext) + z =
        ((f j).left.length - K) + 1 :=
  @P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt

#print axioms P196.OriginalMotifScalarGrowthDebt.scalar_growth_suffix_debt
#print axioms P196.OriginalMotifScalarGrowthDebt.returned_scalar_growth_debt

