import P196.Boundaries.Scalar240.Charges.JointChargeSupport

/-!
Condition the established clock-zero physical/source-charge support on two
complete blocks of the SAME actual source row. All original eight-field masks
remain explicit. One actual prefix/suffix pair works for every projected field.

This module introduces no finite table, census, constructor, or new path proof.
It imports no pending outer-profile or inner-fourth certificate.
-/
namespace W20ScalarT240.JointChargeSupport
open Agent2Exterior N228OddRowSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Test the two complete coefficient blocks at their original row positions.
Overlapping blocks are intersected; no disjointness assumption is needed. -/
def endMatchB (width : Nat) (P S : List Nat) (j value : Nat) : Bool :=
  (if j < P.length then decide (value = P.getD j 0) else true) &&
  (if width - S.length ≤ j then
    decide (value = S.getD (j - (width - S.length)) 0)
   else true)

/-- Keep every old mask. Only field zero, the SAME source coefficient used by
the physical relation and source charge, receives the two block constraints. -/
def pinEnds (width : Nat) (P S : List Nat)
    (allowed : Nat → Nat → Nat → Bool) (j field value : Nat) : Bool :=
  allowed j field value &&
    (if field = 0 then endMatchB width P S j value else true)

/-- Union only after the full existing support calculation for each complete
pair. Projecting the two input tables coordinate by coordinate is different. -/
def pairedSupportedValues (width residue : Nat)
    (prefixes suffixes : List (List Nat))
    (allowed : Nat → Nat → Nat → Bool) (starts ends : List Nat)
    (j : Nat) (field : Fin 8) : List Nat :=
  prefixes.flatMap fun P =>
    suffixes.flatMap fun S =>
      supportedValues width residue (pinEnds width P S allowed)
        starts ends j field

private theorem endMatchB_actual (width : Nat) (Q : List Nat)
    (hQ : Q.length = width) (a b : Nat) (ha : a ≤ width) (hb : b ≤ width)
    (j : Nat) (hj : j < width) :
    endMatchB width (Q.take a) (Q.drop (width - b)) j (Q.getD j 0) = true := by
  have hP : (Q.take a).length = a := by
    simp only [List.length_take, hQ, Nat.min_eq_left ha]
  have hS : (Q.drop (width - b)).length = b := by
    rw [List.length_drop, hQ]
    omega
  unfold endMatchB
  rw [hP, hS]
  rw [Bool.and_eq_true]
  constructor
  · by_cases hp : j < a
    · simp only [hp, ↓reduceIte, decide_eq_true_eq]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hp, ↓reduceIte]
    · simp only [hp, ↓reduceIte]
  · by_cases hs : width - b ≤ j
    · simp only [hs, ↓reduceIte, decide_eq_true_eq]
      have hi : width - b + (j - (width - b)) = j := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, hi]
    · simp only [hs, ↓reduceIte]

/-- Fix the actual complete prefix and suffix once. Every actual field survives
the established support algorithm in this SAME conditioned branch. -/
theorem edge_pinned_values_survive (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ k, k < 8 →
      allowed i k ((physicalRow t src dst i).getD k 0) = true)
    (starts ends : List Nat)
    (hs : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ starts)
    (ht : stateCode (scalarCarry t) (scalarCarry t) ∈ ends)
    (a b : Nat) (ha : a ≤ width) (hb : b ≤ width) :
    ∀ j, j < width → ∀ field : Fin 8,
      (physicalRow t src dst j).getD field.val 0 ∈
        supportedValues width residue
          (pinEnds width (src.take a) (src.drop (width - b)) allowed)
          starts ends j field := by
  have hsrc : src.length = width := (edge_physical_data width t src dst h).1
  intro j hj field
  apply edge_joint_value_survives width t src dst h hg residue hcharge
    (pinEnds width (src.take a) (src.drop (width - b)) allowed) ?_
    starts ends hs ht j hj field
  intro i hi k hk
  unfold pinEnds
  rw [Bool.and_eq_true]
  refine ⟨hm i hi k hk, ?_⟩
  by_cases hk0 : k = 0
  · subst k
    simp only [↓reduceIte]
    change endMatchB width (src.take a) (src.drop (width - b))
      i (src.getD i 0) = true
    exact endMatchB_actual width src hsrc a b ha hb i hi
  · simp only [hk0, ↓reduceIte]

/-- Select ONE complete prefix/suffix pair from the supplied tables. Its
identity is shared by ALL columns and ALL eight fields, not selected afresh
for each projection. Candidate-table membership stays an explicit premise. -/
theorem edge_paired_branch_survives (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ k, k < 8 →
      allowed i k ((physicalRow t src dst i).getD k 0) = true)
    (starts ends : List Nat)
    (hs : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ starts)
    (ht : stateCode (scalarCarry t) (scalarCarry t) ∈ ends)
    (a b : Nat) (ha : a ≤ width) (hb : b ≤ width)
    (prefixes suffixes : List (List Nat))
    (hP : src.take a ∈ prefixes)
    (hS : src.drop (width - b) ∈ suffixes) :
    ∃ P, P ∈ prefixes ∧ ∃ S, S ∈ suffixes ∧
      P = src.take a ∧ S = src.drop (width - b) ∧
      ∀ j, j < width → ∀ field : Fin 8,
        (physicalRow t src dst j).getD field.val 0 ∈
          supportedValues width residue (pinEnds width P S allowed)
            starts ends j field := by
  refine ⟨src.take a, hP, src.drop (width - b), hS, rfl, rfl, ?_⟩
  exact edge_pinned_values_survive width t src dst h hg residue hcharge
    allowed hm starts ends hs ht a b ha hb

/-- The actual original boundary codes can be supplied as singleton masks.
Both exit equations are inherited from the complete original edge. -/
theorem edge_paired_branch_survives_actual_ports
    (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ k, k < 8 →
      allowed i k ((physicalRow t src dst i).getD k 0) = true)
    (a b : Nat) (ha : a ≤ width) (hb : b ≤ width)
    (prefixes suffixes : List (List Nat))
    (hP : src.take a ∈ prefixes)
    (hS : src.drop (width - b) ∈ suffixes) :
    ∃ P, P ∈ prefixes ∧ ∃ S, S ∈ suffixes ∧
      P = src.take a ∧ S = src.drop (width - b) ∧
      ∀ j, j < width → ∀ field : Fin 8,
        (physicalRow t src dst j).getD field.val 0 ∈
          supportedValues width residue (pinEnds width P S allowed)
            [stateCode (leftLow t (cut t)) (leftHigh t (cut t))]
            [stateCode (scalarCarry t) (scalarCarry t)] j field := by
  exact edge_paired_branch_survives width t src dst h hg residue hcharge
    allowed hm _ _ (by simp) (by simp) a b ha hb prefixes suffixes hP hS

/-- Taking the union of fully supported branches preserves each actual field.
The old arbitrary domain-fit premise is not replaced by a producer assertion. -/
theorem edge_paired_value_survives (width t : Nat) (src dst : List Nat)
    (h : edgeB width t src dst = true) (hg : clock t = 0)
    (residue : Nat) (hcharge : alternatingSum src % 11 = (residue : Int))
    (allowed : Nat → Nat → Nat → Bool)
    (hm : ∀ i, i < width → ∀ k, k < 8 →
      allowed i k ((physicalRow t src dst i).getD k 0) = true)
    (starts ends : List Nat)
    (hs : stateCode (leftLow t (cut t)) (leftHigh t (cut t)) ∈ starts)
    (ht : stateCode (scalarCarry t) (scalarCarry t) ∈ ends)
    (a b : Nat) (ha : a ≤ width) (hb : b ≤ width)
    (prefixes suffixes : List (List Nat))
    (hP : src.take a ∈ prefixes)
    (hS : src.drop (width - b) ∈ suffixes)
    (j : Nat) (hj : j < width) (field : Fin 8) :
    (physicalRow t src dst j).getD field.val 0 ∈
      pairedSupportedValues width residue prefixes suffixes allowed
        starts ends j field := by
  obtain ⟨P, hpm, S, hsm, _, _, hall⟩ :=
    edge_paired_branch_survives width t src dst h hg residue hcharge
      allowed hm starts ends hs ht a b ha hb prefixes suffixes hP hS
  unfold pairedSupportedValues
  exact List.mem_flatMap.mpr ⟨P, hpm,
    List.mem_flatMap.mpr ⟨S, hsm, hall j hj field⟩⟩

#print axioms edge_pinned_values_survive
#print axioms edge_paired_branch_survives
#print axioms edge_paired_branch_survives_actual_ports
#print axioms edge_paired_value_survives
end W20ScalarT240.JointChargeSupport

