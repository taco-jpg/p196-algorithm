import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroNodes.Part012

/-! Root composition of the original203-node saved proof tree. Every node is
an individually audited lemma with exactly its free record-proof parameters.
Only original initial facts are supplied here. Matching finite implications
reuse accepted support objects; no solver, propagation, new branching,
hidden periodicity or physical realization is assumed. -/
namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem stencil_excluded_low_six_zero (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) (lowSix : L 6 1=0) : False := by
  have h0 : A 0 1 ∈ ([13] : List Nat) := by
    simpa [word] using (values ⟨0,by decide⟩)
  have h20 : A 1 1 ∈ ([6] : List Nat) := by
    simpa [word] using (values ⟨1,by decide⟩)
  have h40 : A 2 1 ∈ ([14] : List Nat) := by
    simpa [word] using (values ⟨2,by decide⟩)
  have h48 : L 2 2 ∈ ([0,1] : List Nat) := by
    change L 2 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 2 (by decide) 2).2.1))
  have h49 : L 2 3 ∈ ([0,1] : List Nat) := by
    change L 2 3 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1))
  have h60 : A 3 1 ∈ ([9] : List Nat) := by
    simpa [word] using (values ⟨3,by decide⟩)
  have h80 : A 4 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨4,by decide⟩)
  have h88 : L 4 2 ∈ ([0,1] : List Nat) := by
    change L 4 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 4 (by decide) 2).2.1))
  have h100 : A 5 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨5,by decide⟩)
  have h120 : A 6 1 ∈ ([0] : List Nat) := by
    simpa [word] using (values ⟨6,by decide⟩)
  have h127 : L 6 1 ∈ ([0] : List Nat) := by
    simpa using lowSix
  have h140 : A 7 1 ∈ ([7] : List Nat) := by
    simpa [word] using (values ⟨7,by decide⟩)
  have h160 : A 8 1 ∈ ([15] : List Nat) := by
    simpa [word] using (values ⟨8,by decide⟩)
  have h180 : A 9 1 ∈ ([5] : List Nat) := by
    simpa [word] using (values ⟨9,by decide⟩)
  have h200 : A 10 1 ∈ ([11] : List Nat) := by
    simpa [word] using (values ⟨10,by decide⟩)
  have h208 : L 10 2 ∈ ([0,1] : List Nat) := by
    change L 10 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1))
  have h220 : A 11 1 ∈ ([4] : List Nat) := by
    simpa [word] using (values ⟨11,by decide⟩)
  have h228 : L 11 2 ∈ ([0,1] : List Nat) := by
    change L 11 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1))
  have h240 : A 12 1 ∈ ([8] : List Nat) := by
    simpa [word] using (values ⟨12,by decide⟩)
  have h260 : A 13 1 ∈ ([12] : List Nat) := by
    simpa [word] using (values ⟨13,by decide⟩)
  have h280 : A 14 1 ∈ ([5] : List Nat) := by
    simpa [word] using (values ⟨14,by decide⟩)
  have h300 : A 15 1 ∈ ([15] : List Nat) := by
    simpa [word] using (values ⟨15,by decide⟩)
  have h320 : A 16 1 ∈ ([11] : List Nat) := by
    simpa [word] using (values ⟨16,by decide⟩)
  have h328 : L 16 2 ∈ ([0,1] : List Nat) := by
    change L 16 2 ∈ List.range 2
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((r.bounds 16 (by decide) 2).2.1))
  have h340 : A 17 1 ∈ ([6] : List Nat) := by
    simpa [word] using (values ⟨17,by decide⟩)
  exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_000 A L H r h0 h20 h40 h48 h49 h60 h80 h88 h100 h120 h127 h140 h160 h180 h200 h208 h220 h228 h240 h260 h280 h300 h320 h328 h340

theorem inlet_six_forced_one (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : Values A) : L 6 1=1 := by
  have hb : L 6 1≤1 := (r.bounds 6 (by decide) 1).2.1
  have hz : L 6 1≠0 := by
    intro hzero
    exact stencil_excluded_low_six_zero A L H r values hzero
  omega

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

theorem fields_excluded_low_six_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values (fun i d => Fields.column E (t+i) (c-d)))
    (lowSix : Fields.inlet E (t+6) (c-1)=0) : False :=
  stencil_excluded_low_six_zero _ _ _
    (EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven ho)
    values lowSix

theorem fields_normalized_excluded_low_six_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+7≤c)
    (values : Values (fun i d =>
      normalizeCoefficient rotation (Fields.column E (t+i) (c-d))))
    (lowSix : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=0) : False :=
  stencil_excluded_low_six_zero _ _ _
    (EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c
      ht hc heven ho) values lowSix

#print axioms stencil_excluded_low_six_zero
#print axioms inlet_six_forced_one
#print axioms fields_excluded_low_six_zero
#print axioms fields_normalized_excluded_low_six_zero
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn
