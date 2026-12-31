import P196.OriginalArithmeticGuard.GrowingOddWitnesses

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.CollaredNine
open P196.OriginalArithmeticGuard.GrowingOddWitnesses

set_option autoImplicit false
set_option Elab.async false
noncomputable section

example (i : Fin 7) : Nat := P196.OriginalArithmeticGuard.GrowingOddWitnesses.capHead i

example (i : Fin 7) : Nat := P196.OriginalArithmeticGuard.GrowingOddWitnesses.capCenter i

example (i : Fin 7) : Nat := P196.OriginalArithmeticGuard.GrowingOddWitnesses.capInner i

example (t : Fin 3) : Nat := P196.OriginalArithmeticGuard.GrowingOddWitnesses.stockLength t

example (i : Fin 7) (t : Fin 3) : Agent107.FoldedTransducer.Word := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor i t

example (i : Fin 7) (t : Fin 3) : Agent107.FoldedTransducer.Word := P196.OriginalArithmeticGuard.GrowingOddWitnesses.collar i t

example :
    ∀ (i : Fin 7) (t : Fin 3), Ready (predecessor i t) := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_ready

example :
    ∀ (i : Fin 7) (t : Fin 3),
      carry (columns (predecessor i t)) (width (predecessor i t)) = 1 := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_growth

example :
    ∀ (i : Fin 7) (t : Fin 3),
      stepWord (predecessor i t) = collar i t := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_image

example :
    ∀ (i : Fin 7) (t : Fin 3),
      stepWord (collar i t) =
        (⟨[2 * capHead i] ++ List.replicate (stockLength t) 18 ++
          [2 * capInner i + 1], some (2 * (capCenter i - 10))⟩ : Agent107.FoldedTransducer.Word) := P196.OriginalArithmeticGuard.GrowingOddWitnesses.collar_image

example :
    ∀ (i : Fin 7) (t : Fin 3),
      foldedResidue33 (predecessor i t) = 11 ∨
        foldedResidue33 (predecessor i t) = 22 := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_residue

example (i : Fin 7) (t : Fin 3) :
    G (predecessor i t) := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_guard i t

example (i : Fin 7) (t : Fin 3) :
    ¬ (∀ j, j < width (predecessor i t) →
      columns (predecessor i t) j ≤ 9) ∧
    ¬ (∀ j, j < width (predecessor i t) →
      10 ≤ columns (predecessor i t) j) := P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_mixed i t

example (i : Fin 7) (t : Fin 3) :
    Ready (predecessor i t) ∧ G (predecessor i t) ∧
    carry (columns (predecessor i t)) (width (predecessor i t)) = 1 ∧
    stepWord (predecessor i t) = collar i t ∧
    stepWord (stepWord (predecessor i t)) =
      (⟨[2 * capHead i] ++ List.replicate (stockLength t) 18 ++
        [2 * capInner i + 1], some (2 * (capCenter i - 10))⟩ : Agent107.FoldedTransducer.Word) := P196.OriginalArithmeticGuard.GrowingOddWitnesses.two_step_realizations i t

#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_ready
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_growth
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_image
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.collar_image
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_residue
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_guard
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.predecessor_mixed
#print axioms P196.OriginalArithmeticGuard.GrowingOddWitnesses.two_step_realizations

end
