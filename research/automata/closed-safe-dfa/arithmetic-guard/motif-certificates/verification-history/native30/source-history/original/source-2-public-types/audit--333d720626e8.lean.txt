import P196.OriginalMotifScalarFlatDebt

namespace OriginalMotifScalarFlatDebtImportedPublicTypes

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifScalarFlatDebt

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hf : e.overflow = 0),
    let K := (a.left.reverse.takeWhile (fun x => decide (x = q))).length
    let Kout := (e.outLeft.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    Kout ≤ K ∧ K ≤ Kout + 1 :=
  @P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0) (j : Nat) (hj : j < p)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : (f j).motif = [q]) (hf : (e j hj).overflow = 0),
    let K := ((f j).left.reverse.takeWhile (fun x => decide (x = q))).length
    let Knext := ((f (j+1)).left.reverse.takeWhile
      (fun x => decide (x = 18-q))).length
    Knext ≤ K ∧ K ≤ Knext + 1 :=
  @P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    let q : Nat → Nat := fun j => (f j).motif.getD 0 0
    let K : Nat → Nat := fun j =>
      ((f j).left.reverse.takeWhile (fun x => decide (x = q j))).length
    let z : Nat → Nat := fun j =>
      ((f j).left.reverse.takeWhile
        (fun x => decide (x % 9 = q j % 9))).length - K j
    let o : Nat → Nat := fun j => if hj : j < p then (e j hj).overflow else 0
    let losses : Nat → Nat := fun j => if o j = 0 then K j - K (j+1) else 0
    budgetSum (fun j => if o j = 1 then z j else 0) p =
      budgetSum o p + budgetSum losses p ∧
      ∀ j, j < p → losses j ≤ 1 :=
  @P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt

#print axioms P196.OriginalMotifScalarFlatDebt.scalar_flat_suffix_loss
#print axioms P196.OriginalMotifScalarFlatDebt.returned_scalar_flat_loss
#print axioms P196.OriginalMotifScalarFlatDebt.returned_scalar_alias_debt

end OriginalMotifScalarFlatDebtImportedPublicTypes
