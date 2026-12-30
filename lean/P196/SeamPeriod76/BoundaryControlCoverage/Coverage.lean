import P196.SeamPeriod76.PhysicalNormalizationBridge.Physical

/-!
The saved homogeneous LEFT6 / RIGHT5 controls are separate boundary paths.
This module does not construct a common seam or certify a historical solver
verdict. It proves the narrow coverage fact needed before considering their
combined coefficient specialization: LEFT6 already forces the extra high
port frozen by the historical N76/D10/W18 k6 query.

The control words are read directly from the public N76 fixture. The archived
BoundaryPathControls certificate is prior work; its path checks are not
repeated here. The accompanying audit matches every archived word and port.
-/
namespace N76CoupledControls

open Agent120.Neutral MovingWall N76AssemblyMod11 N76PhysicalBridge

/-- The saved left control, in increasing junction order. -/
def leftSix (t : Nat) : List Nat :=
  ((pieces t).U.drop (displacement t)).take 6

/-- The saved right control reversed into increasing junction order. -/
def rightFive (t : Nat) : List Nat :=
  (List.range 5).map (fun j =>
    (pieces t).V.getD ((displacement t + 13 + j) % 3) 0)

/-- The proposed combined specialization. The middle seven coefficients stay
free, and no carry value is included as a premise. -/
def Shape (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 76 → (Q t).length = 18 ∧
    (Q t).take 6 = leftSix t ∧ (Q t).drop 13 = rightFive t

/-- The immediately preceding neutral run has length at most one in this
fixture. `neutral_run_exact` verifies the stopping condition at all 76 phases. -/
def neutralRun (t : Nat) : Nat :=
  if (pieces t).U.getD ((displacement t + 19) % 20) 0 = 9 then 1 else 0

/-- Junction index of the old query's extra fixed cut. Its historical column
label is `22 + extraCut t`, not a full-integer decimal position. -/
def extraCut (t : Nat) : Nat := displacement t - neutralRun t

/-- The periodic U high carry at a cut, computed from one full public period. -/
def bulkHigh (t i : Nat) : Nat :=
  (norm 10 (rotL (pieces t).U (i % 20)).reverse 0).2

def knownHead (t : Nat) : List Nat := (pieces t).left ++ leftSix t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_lengths : ∀ t : Fin 76,
    (leftSix t.val).length = 6 ∧ (rightFive t.val).length = 5 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_neutral_runs : ∀ t : Fin 76,
    neutralRun t.val = (if t.val = 19 ∨ t.val = 26 ∨ t.val = 68 then 1 else 0) ∧
    neutralRun t.val ≤ displacement t.val ∧
    (∀ j : Fin 20, j.val < neutralRun t.val →
      (pieces t.val).U.getD ((displacement t.val + 19 - j.val) % 20) 0 = 9) ∧
    (pieces t.val).U.getD
      ((displacement t.val + 19 - neutralRun t.val) % 20) 0 ≠ 9 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_resets : ∀ t : Fin 76, ∀ e : Fin 2,
    (norm 10 ((knownHead t.val).drop (displacement t.val)).reverse e.val).2 =
      bulkHigh t.val (displacement t.val) ∧
    (norm 10 ((knownHead t.val).drop (extraCut t.val)).reverse e.val).2 =
      bulkHigh t.val (extraCut t.val) := by decide

theorem control_lengths (t : Nat) (ht : t < 76) :
    (leftSix t).length = 6 ∧ (rightFive t).length = 5 :=
  finite_lengths ⟨t, ht⟩

theorem neutral_run_exact (t : Nat) (ht : t < 76) :
    neutralRun t = (if t = 19 ∨ t = 26 ∨ t = 68 then 1 else 0) ∧
    neutralRun t ≤ displacement t ∧
    (∀ j : Fin 20, j.val < neutralRun t →
      (pieces t).U.getD ((displacement t + 19 - j.val) % 20) 0 = 9) ∧
    (pieces t).U.getD ((displacement t + 19 - neutralRun t) % 20) 0 ≠ 9 :=
  finite_neutral_runs ⟨t, ht⟩

/-- Reverse normalization factors at an actual junction cut. -/
private theorem highCarry_of_split (E : MWEdge) (L R : List Nat)
    (hJ : E.J = L ++ R) (i : Nat) (hi : i ≤ L.length) :
    highCarry E i = (norm 10 (L.drop i).reverse (highCarry E L.length)).2 := by
  simp only [highCarry, hJ, List.drop_append_of_le_length hi,
    List.drop_left, List.reverse_append, norm_append]

private theorem source_knownHead (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hpin : (Q t).take 6 = leftSix t) :
    (edge Q t).J = knownHead t ++ ((Q t).drop 6 ++ (pieces t).right) := by
  have hQ : Q t = leftSix t ++ (Q t).drop 6 := by
    rw [← hpin, List.take_append_drop]
  change (pieces t).left ++ Q (t % 76) ++ (pieces t).right = _
  rw [Nat.mod_eq_of_lt ht]
  calc
    (pieces t).left ++ Q t ++ (pieces t).right =
        (pieces t).left ++ (leftSix t ++ (Q t).drop 6) ++ (pieces t).right :=
      congrArg (fun w => (pieces t).left ++ w ++ (pieces t).right) hQ
    _ = _ := by simp only [knownHead, List.append_assoc]

private theorem knownHead_length (t : Nat) (ht : t < 76) :
    (knownHead t).length = displacement t + 6 := by
  simp only [knownHead, List.length_append, source_left_length t ht,
    (control_lengths t ht).1]

/-- LEFT6 forces the actual high carry at the moving left seam cut. No low
carry, right control, or independent model-domain premise is assumed. -/
theorem actual_left_six_high (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hpin : (Q t).take 6 = leftSix t)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    highCarry (edge Q t) (displacement t) = bulkHigh t (displacement t) := by
  have hlen := knownHead_length t ht
  rw [highCarry_of_split (edge Q t) (knownHead t)
    ((Q t).drop 6 ++ (pieces t).right) (source_knownHead Q t ht hpin)
    (displacement t) (by omega)]
  exact (finite_resets ⟨t, ht⟩
    ⟨highCarry (edge Q t) (knownHead t).length,
      by have h := highCarry_le hE (knownHead t).length; omega⟩).1

/-- This is the precise extra high-carry endpoint frozen by old k6. The three
preceding one-coefficient runs of 9 are included, and subtraction is in range. -/
theorem actual_old_extra_high (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hpin : (Q t).take 6 = leftSix t)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    highCarry (edge Q t) (extraCut t) = bulkHigh t (extraCut t) := by
  have hlen := knownHead_length t ht
  have hi : extraCut t ≤ (knownHead t).length := by
    unfold extraCut
    omega
  rw [highCarry_of_split (edge Q t) (knownHead t)
    ((Q t).drop 6 ++ (pieces t).right) (source_knownHead Q t ht hpin)
    (extraCut t) hi]
  exact (finite_resets ⟨t, ht⟩
    ⟨highCarry (edge Q t) (knownHead t).length,
      by have h := highCarry_le hE (knownHead t).length; omega⟩).2

/-- The combined coefficient predicate lies in the old extra-port subclass.
This is not an implication to the old CNF and not an UNSAT theorem. -/
theorem shape_forces_old_extra_high (Q : Nat → List Nat) (hshape : Shape Q)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t, t < 76 → highCarry (edge Q t) (extraCut t) = bulkHigh t (extraCut t) := by
  intro t ht
  exact actual_old_extra_high Q t ht (hshape t ht).2.1 (hE t ht)

end N76CoupledControls

#print axioms N76CoupledControls.control_lengths
#print axioms N76CoupledControls.neutral_run_exact
#print axioms N76CoupledControls.actual_left_six_high
#print axioms N76CoupledControls.actual_old_extra_high
#print axioms N76CoupledControls.shape_forces_old_extra_high
