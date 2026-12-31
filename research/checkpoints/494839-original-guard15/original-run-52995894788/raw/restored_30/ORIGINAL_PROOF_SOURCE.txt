import P196.OriginalArithmeticGuard.CollaredNine

/-!
Exact original growing predecessors for every remaining upper-cap triple.
The finite diagnostic covers stock lengths 1, 3 and 5. It does not claim
arbitrary lengths, an actual196 occurrence, or a Closed/Safe invariant.
-/
namespace P196.OriginalArithmeticGuard.GrowingOddWitnesses

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.CollaredNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def capHead (i : Fin 7) : Nat :=
  match i.val with
  | 0 => 6
  | 1 => 7
  | 2 => 8
  | 3 => 9
  | 4 => 8
  | 5 => 9
  | _ => 9

def capCenter (i : Fin 7) : Nat :=
  match i.val with
  | 0 | 1 | 2 | 3 => 10
  | 4 | 5 => 14
  | _ => 16

def capInner (i : Fin 7) : Nat := 9 - capHead i + capCenter i / 2

def stockLength (t : Fin 3) : Nat := 2 * t.val + 1

def predecessor (i : Fin 7) (t : Fin 3) : Word :=
  ⟨[capHead i + 9] ++
    (List.range (stockLength t)).map
      (fun j => if j % 2 = 0 then 9 - capHead i else capHead i) ++
    [capCenter i / 2], none⟩

def collar (i : Fin 7) (t : Fin 3) : Word :=
  collarWord (capHead i) (capInner i) (capCenter i) (stockLength t)

theorem predecessor_ready :
    ∀ (i : Fin 7) (t : Fin 3), Ready (predecessor i t) := by
  decide

theorem predecessor_growth :
    ∀ (i : Fin 7) (t : Fin 3),
      carry (columns (predecessor i t)) (width (predecessor i t)) = 1 := by
  decide

theorem predecessor_image :
    ∀ (i : Fin 7) (t : Fin 3),
      stepWord (predecessor i t) = collar i t := by
  decide

theorem collar_image :
    ∀ (i : Fin 7) (t : Fin 3),
      stepWord (collar i t) =
        (⟨[2 * capHead i] ++ List.replicate (stockLength t) 18 ++
          [2 * capInner i + 1], some (2 * (capCenter i - 10))⟩ : Word) := by
  decide

theorem predecessor_residue :
    ∀ (i : Fin 7) (t : Fin 3),
      foldedResidue33 (predecessor i t) = 11 ∨
        foldedResidue33 (predecessor i t) = 22 := by
  decide

theorem predecessor_guard (i : Fin 7) (t : Fin 3) :
    G (predecessor i t) := by
  apply (G_iff_foldedResidue33 _).mpr
  exact Or.inr (Or.inr (predecessor_residue i t))

private theorem predecessor_cut_bounds :
    ∀ (i : Fin 7) (t : Fin 3),
      1 < width (predecessor i t) ∧
      10 ≤ columns (predecessor i t) 0 ∧
      columns (predecessor i t) 1 ≤ 9 := by
  decide

theorem predecessor_mixed (i : Fin 7) (t : Fin 3) :
    ¬ (∀ j, j < width (predecessor i t) →
      columns (predecessor i t) j ≤ 9) ∧
    ¬ (∀ j, j < width (predecessor i t) →
      10 ≤ columns (predecessor i t) j) := by
  have h := predecessor_cut_bounds i t
  constructor
  · intro low
    have h0 := low 0 (by omega)
    omega
  · intro high
    have h1 := high 1 (by omega)
    omega

/-- The exact source and both original edges share one coefficient witness. -/
theorem two_step_realizations (i : Fin 7) (t : Fin 3) :
    Ready (predecessor i t) ∧ G (predecessor i t) ∧
    carry (columns (predecessor i t)) (width (predecessor i t)) = 1 ∧
    stepWord (predecessor i t) = collar i t ∧
    stepWord (stepWord (predecessor i t)) =
      (⟨[2 * capHead i] ++ List.replicate (stockLength t) 18 ++
        [2 * capInner i + 1], some (2 * (capCenter i - 10))⟩ : Word) := by
  refine ⟨predecessor_ready i t, predecessor_guard i t,
    predecessor_growth i t, predecessor_image i t, ?_⟩
  rw [predecessor_image]
  exact collar_image i t

#print axioms predecessor_ready
#print axioms predecessor_growth
#print axioms predecessor_image
#print axioms collar_image
#print axioms predecessor_residue
#print axioms predecessor_guard
#print axioms predecessor_mixed
#print axioms two_step_realizations

end P196.OriginalArithmeticGuard.GrowingOddWitnesses
