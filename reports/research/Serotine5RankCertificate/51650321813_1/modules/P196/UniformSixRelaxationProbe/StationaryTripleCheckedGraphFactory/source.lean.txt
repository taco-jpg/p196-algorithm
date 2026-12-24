import P196.UniformSixRelaxationProbe.StationaryTripleRankChecksCore

/-! Package the accepted executable-row rank implications as an exact-domain
CheckedGraph. Complete row-check truth remains an explicit hypothesis.
No concrete rank array, graph query, physical bridge, or cyclic extension is
used by this module. -/
namespace UniformSixRelaxationProbe.StationaryTripleCheckedGraphFactory

open StationaryGraphCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The original executable computed-row relation on natural-number IDs. -/
def Rel (u v : Nat) : Prop :=
  ∃ targets : List Nat, computedRow u = some targets ∧ v ∈ targets

/-- Keep exactly those target IDs which inhabit the certificate domain. -/
def boundedTargets : List Nat → List (Fin 82308)
  | [] => []
  | u :: targets =>
      if hu : u < 82308 then
        ⟨u, hu⟩ :: boundedTargets targets
      else
        boundedTargets targets

/-- A target already known to lie in the domain is never discarded. -/
theorem boundedTargets_mem_iff (targets : List Nat) (j : Fin 82308) :
    j ∈ boundedTargets targets ↔ j.val ∈ targets := by
  induction targets with
  | nil =>
      simp only [boundedTargets, List.not_mem_nil]
  | cons u targets ih =>
      by_cases hu : u < 82308
      · simp only [boundedTargets, dif_pos hu, List.mem_cons, ih]
        constructor
        · intro h
          rcases h with h | h
          · exact Or.inl (congrArg Fin.val h)
          · exact Or.inr h
        · intro h
          rcases h with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr h
      · simp only [boundedTargets, dif_neg hu, List.mem_cons, ih]
        constructor
        · intro h
          exact Or.inr h
        · intro h
          rcases h with h | h
          · have hu' : u < 82308 := by
              simpa only [h] using j.isLt
            exact False.elim (hu hu')
          · exact h

def successors (i : Fin 82308) : List (Fin 82308) :=
  match computedRow i.val with
  | none => []
  | some targets => boundedTargets targets

/-- Filtering loses no relation edge whose target is in the exact domain,
and every retained successor comes from that same executable row. -/
theorem successors_mem_iff (i j : Fin 82308) :
    j ∈ successors i ↔ Rel i.val j.val := by
  cases hrow : computedRow i.val with
  | none =>
      simp [successors, Rel, hrow]
  | some targets =>
      simp [successors, Rel, hrow, boundedTargets_mem_iff]

/-- The rank and direction are the supplied parameters without modification. -/
def checkedGraph
    (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (hchecked : ∀ i : Fin 82308,
      StationaryTripleRankChecksCore.rowCheck rank out i.val = true) :
    P196.FiniteRankCertificate.CheckedGraph Nat Rel where
  count := 82308
  vertex := fun i => i.val
  successors := successors
  rank := rank
  out := out
  complete := by
    intro i j hij
    exact (successors_mem_iff i j).mpr hij
  checked := by
    intro i
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨targets, hrow, hmem⟩ := (successors_mem_iff i j).mp hj
    have h := StationaryTripleRankChecksCore.computed_edge_rank
      rank out i j targets hrow hmem (hchecked i)
    simpa only [P196.FiniteRankCertificate.edgeCheck, decide_eq_true_eq] using h

theorem checkedGraph_vertex
    (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (hchecked : ∀ i : Fin 82308,
      StationaryTripleRankChecksCore.rowCheck rank out i.val = true)
    (i : Fin 82308) :
    (checkedGraph rank out hchecked).vertex i = i.val := rfl

theorem checkedGraph_rank
    (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (hchecked : ∀ i : Fin 82308,
      StationaryTripleRankChecksCore.rowCheck rank out i.val = true)
    (i : Fin 82308) :
    (checkedGraph rank out hchecked).rank i = rank i := rfl

theorem checkedGraph_out
    (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (hchecked : ∀ i : Fin 82308,
      StationaryTripleRankChecksCore.rowCheck rank out i.val = true)
    (i : Fin 82308) :
    (checkedGraph rank out hchecked).out i = out i := rfl

/-- Exact ID coverage, with the input bound supplying the Fin witness. -/
theorem coverage
    (rank : Fin 82308 → Nat) (out : Fin 82308 → Bool)
    (hchecked : ∀ i : Fin 82308,
      StationaryTripleRankChecksCore.rowCheck rank out i.val = true) :
    ∀ u : Nat, u < 82308 →
      ∃ i : Fin ((checkedGraph rank out hchecked).count),
        (checkedGraph rank out hchecked).vertex i = u := by
  intro u hu
  exact ⟨⟨u, hu⟩, rfl⟩

#print axioms boundedTargets_mem_iff
#print axioms successors_mem_iff
#print axioms checkedGraph
#print axioms checkedGraph_vertex
#print axioms checkedGraph_rank
#print axioms checkedGraph_out
#print axioms coverage

end UniformSixRelaxationProbe.StationaryTripleCheckedGraphFactory
