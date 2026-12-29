import HC28ActualEvenCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- A genuine actual growth step has precisely one new folded pair,
    literal source center present and literal target center absent. -/
theorem actual_growth_exact (t : Nat)
    (h : (actualWord t).pairs.length<(actualWord (t+1)).pairs.length) :
    (actualWord (t+1)).pairs.length=(actualWord t).pairs.length+1 ∧
      (actualWord t).center.isSome=true ∧ (actualWord (t+1)).center=none := by
  have hd := link_pairs_delta (actual_link t)
  have htar := actual_growth_target_none t h
  have hp : 0<linkPairDelta (actualWord t).center (actualWord (t+1)).center := by omega
  rw [htar] at hp hd
  cases hs : (actualWord t).center with
  | none =>
    rw [hs] at hp
    simp [linkPairDelta] at hp
  | some c =>
    rw [hs] at hd
    exact ⟨hd,rfl,htar⟩

abbrev GrowthFiberIndex (J : Nat) := Fin J × Fin J × Fin 11

/-- Exact ACTUAL cofinal edge fiber with source/target M states,
    literal observed source center, source width lower bound, and
    precisely one new pair. No arbitrary glued graph edges. -/
def ActualGrowthFiber (M : DFA J) (i : GrowthFiberIndex J) (B : Nat) : Prop :=
  ∃ t, B≤(actualWord t).pairs.length ∧
    (actualWord (t+1)).pairs.length=(actualWord t).pairs.length+1 ∧
    (actualWord t).center=slotCenter i.2.2.val ∧ (actualWord t).center.isSome=true ∧
    (actualWord (t+1)).center=none ∧
    M.run M.start (actualWord t).pairs=i.1 ∧
    M.run M.start (actualWord (t+1)).pairs=i.2.1

def growthFiberIndices (J : Nat) : List (GrowthFiberIndex J) :=
  (List.finRange J).flatMap (fun a =>
    (List.finRange J).flatMap (fun b =>
      (List.finRange 11).map (fun z => (a,b,z))))

theorem growthFiberIndices_all (i : GrowthFiberIndex J) : i∈growthFiberIndices J := by
  rcases i with ⟨a,b,z⟩
  exact List.mem_flatMap.mpr ⟨a,List.mem_ofFn.mpr ⟨_,rfl⟩,
    List.mem_flatMap.mpr ⟨b,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_map.mpr ⟨z,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩⟩

theorem actualGrowthFiber_mono (M : DFA J) (i : GrowthFiberIndex J) (B C : Nat)
    (hBC : B≤C) (h : ActualGrowthFiber M i C) : ActualGrowthFiber M i B := by
  obtain ⟨t,hC,hrest⟩ := h
  exact ⟨t,Nat.le_trans hBC hC,hrest⟩

theorem actualGrowthFiber_exists (M : DFA J) (B : Nat) : ∃ i, ActualGrowthFiber M i B := by
  obtain ⟨T,hT⟩ := actual_long_pairs B
  obtain ⟨t,ht,hg⟩ := actual_pair_growth_after T
  obtain ⟨hd,hcs,hct⟩ := actual_growth_exact t hg
  have hB := Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T t ht)
  have hspec := (actualObservation_spec M t).2.1
  exact ⟨(M.run M.start (actualWord t).pairs,M.run M.start (actualWord (t+1)).pairs,
    (actualObservation M t).1.2),t,hB,hd,hspec,hcs,hct,rfl,rfl⟩

/-- A single fixed original source/target state pair and literal
    source center occurs at arbitrarily large widths in actual
    growth steps, for any finite M. No assertion states distinct. -/
theorem actual_growth_fiber_cofinal (M : DFA J) : ∃ i, ∀ B, ActualGrowthFiber M i B := by
  have hH : ∀ B, ∃ i∈growthFiberIndices J, ActualGrowthFiber M i B := by
    intro B
    obtain ⟨i,hi⟩ := actualGrowthFiber_exists M B
    exact ⟨i,growthFiberIndices_all i,hi⟩
  obtain ⟨i,_,hi⟩ := finite_cofinal_fiber _ (ActualGrowthFiber M) (actualGrowthFiber_mono M) hH
  exact ⟨i,hi⟩

/-- Exact necessary interaction with original Closed/Safe/seed:
    these fixed cofinal source/target states accept their literal
    centers, and the target is outside the whole t28 block orbit.
    Distinctness follows ONLY if the source lies in the orbit. -/
theorem original_cofinal_growth_fiber_constraints (M : DFA J)
    (hc : Closed M) (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩) :
    ∃ i : GrowthFiberIndex J,
      (∀ B, ActualGrowthFiber M i B) ∧
      (slotCenter i.2.2.val).isSome=true ∧
      M.final i.1 (slotCenter i.2.2.val)=true ∧
      M.final i.2.1 none=true ∧
      ¬gc28BlockOrbit M i.2.1 ∧
      (gc28BlockOrbit M i.1 → i.1≠i.2.1) := by
  obtain ⟨i,hi⟩ := actual_growth_fiber_cofinal M
  obtain ⟨t,_,_,hcen,hcs,hct,hqs,hqt⟩ := hi 0
  have h1 := actual_accepts_every M hc hs t
  have h2 := actual_accepts_every M hc hs (t+1)
  change M.final (M.run M.start (actualWord t).pairs) (actualWord t).center=true at h1
  change M.final (M.run M.start (actualWord (t+1)).pairs) (actualWord (t+1)).center=true at h2
  rw [hcen,hqs] at h1
  rw [hct,hqt] at h2
  rw [hcen] at hcs
  have hout : ¬gc28BlockOrbit M i.2.1 := by
    rw [←hqt]
    exact gc28Actual_even_outside M hc hsafe hs (t+1) hct
  exact ⟨i,hi,hcs,h1,h2,hout,fun hmem he => hout (he ▸ hmem)⟩

#print axioms actual_growth_exact
#print axioms ActualGrowthFiber
#print axioms growthFiberIndices
#print axioms growthFiberIndices_all
#print axioms actualGrowthFiber_mono
#print axioms actualGrowthFiber_exists
#print axioms actual_growth_fiber_cofinal
#print axioms original_cofinal_growth_fiber_constraints
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
