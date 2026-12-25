import P196.Foundations.LychrelDigitSums

/-!
A fixed complete folded-word control for the original-source-centre boundary.
This is an excluded certificate draft. Canonical compilation is still required.
The five finite transition checks cover every position of each successor.
No ordinary-196 reachability or new incoming-ancestor assertion is made.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def controlRow (k i : Nat) : Nat :=
  let rows : Array (Array Nat) := #[
    #[9, 9, 10, 9, 9, 9, 4, 14, 4, 12, 4, 14, 4, 9, 9, 9, 10, 9, 9],
    #[10, 9, 0, 0, 9, 9, 14, 9, 9, 7, 7, 9, 9, 14, 9, 9, 0, 0, 9, 10],
    #[1, 0, 10, 0, 10, 9, 4, 4, 9, 17, 14, 17, 9, 4, 4, 9, 10, 0, 10, 0, 1],
    #[2, 1, 0, 2, 0, 9, 9, 9, 9, 15, 10, 15, 9, 9, 9, 9, 0, 2, 0, 1, 2],
    #[4, 2, 0, 4, 1, 9, 9, 9, 9, 11, 2, 11, 9, 9, 9, 9, 1, 4, 0, 2, 4],
    #[8, 4, 0, 8, 3, 9, 9, 9, 9, 2, 6, 2, 9, 9, 9, 9, 3, 8, 0, 4, 8]
  ]
  (rows.getD k #[]).getD i 0

def controlWidth (k : Nat) : Nat :=
  (#[19, 20, 21, 21, 21, 21] : Array Nat).getD k 0

def controlCarry (k : Nat) : Nat :=
  (#[1, 1, 0, 0, 0] : Array Nat).getD k 0

private theorem initial_finite :
    ∀ i : Fin 19,
      controlRow 0 i ≤ 18 ∧
      controlRow 0 i = controlRow 0 (19-1-i.val) ∧
      (i.val = 19-1-i.val → controlRow 0 i % 2 = 0) := by
  decide

private theorem initial_admissible : Admissible 19 (controlRow 0) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (initial_finite ⟨i, hi⟩).1
  · intro i hi
    exact (initial_finite ⟨i, hi⟩).2.1
  · intro i hi hcentre
    exact (initial_finite ⟨i, hi⟩).2.2 hcentre

/-- The first non-nine e coefficient is at v=9, the odd centre of q
of width19. The stronger strict bound 2*v<L nevertheless holds.
The complete rows obey the same five physical transitions. -/
set_option synthInstance.maxSize 4096 in
theorem original_source_centre_control :
    Admissible 19 (controlRow 0) ∧
    (∀ i : Fin 6,
      controlRow 0 i = (#[9, 9, 10, 9, 9, 9] : Array Nat).getD i 0) ∧
    controlRow 0 6 = 4 ∧ controlRow 0 7 = 14 ∧
    (∀ k : Fin 5,
      nextWidth (controlRow k) (controlWidth k) = controlWidth (k.val+1) ∧
      carry (controlRow k) (controlWidth k) = controlCarry k ∧
      ∀ i : Fin 21, i.val < controlWidth (k.val+1) →
        nextColumns (controlRow k) (controlWidth k) i =
          controlRow (k.val+1) i) ∧
    controlRow 2 7 = 4 ∧ controlRow 2 8 = 9 ∧ controlRow 2 9 = 17 ∧
    (∀ k : Fin 3,
      carry (controlRow (k.val+2)) 8 = 0 ∧
      carry (controlRow (k.val+2)) (21-8) = 1) ∧
    (∀ i : Fin 21, controlRow 5 i ≤ 9) ∧
    (2*9 : Nat) < 19 ∧ 19 = 2*9+1 := by
  refine ⟨initial_admissible, ?_⟩
  decide

#print axioms original_source_centre_control

end P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl
