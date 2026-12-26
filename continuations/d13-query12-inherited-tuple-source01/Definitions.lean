import P196.UniformSixRelaxationProbe.OriginalSeedQuery12Tuple.Data
import P196.UniformSixRelaxationProbe.FiniteInheritedEightEncoding
import P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Certificate

/-! The concrete inherited tuple obligation for each original saved history.
The reset occurs once before the first five observations. Parent states at
later retained positions are not reset to their last five-row suffixes.
Only the accompanying finite block certificates discharge SeedRow. -/
namespace UniformSixRelaxationProbe.OriginalSeedQuery12Tuple
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev ParentId := FiniteTenRowProductSuccessorCoverage.Query13.ParentId
abbrev OriginalId := OriginalSeedQuery12History.OriginalId
abbrev Observation := FiniteInheritedEightAdmission.Observation

def parentState (p : ParentId) : State :=
  stateData.getD p.val FiniteInheritedEightAdmission.reset

def parentMonitor (p : ParentId) : FiniteInheritedEightEncoding.Code :=
  FiniteInheritedEightEncoding.encode (parentState p)

def parentObservation (p : ParentId) (j : Nat) : Observation :=
  SavedQuery13ProductCoverage.observe
    (SavedQuery13ProductCoverage.parentHistory p
      ⟨j%5,Nat.mod_lt _ (by decide)⟩)

def initialState (p : ParentId) : State :=
  let a := parentObservation p
  FiniteInheritedEightAdmission.step
    (FiniteInheritedEightAdmission.step
      (FiniteInheritedEightAdmission.step
        (FiniteInheritedEightAdmission.step
          (FiniteInheritedEightAdmission.step FiniteInheritedEightAdmission.reset (a 0))
          (a 1)) (a 2)) (a 3)) (a 4)

def ComponentsEq (a b : State) : Prop :=
  a.first=b.first ∧ a.second=b.second ∧ a.twelve=b.twelve ∧
  a.binary=b.binary ∧ a.triple=b.triple ∧ a.ninth=b.ninth ∧
  a.high=b.high ∧ a.fourteen=b.fourteen

instance (a b : State) : Decidable (ComponentsEq a b) := by
  unfold ComponentsEq
  infer_instance

private theorem eq_of_components {a b : State} (h : ComponentsEq a b) : a=b := by
  cases a
  cases b
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  rfl

def SeedRow (u : OriginalId) : Prop :=
  ComponentsEq (parentState (OriginalSeedQuery12History.parent u))
    (initialState (OriginalSeedQuery12History.parent u))

instance (u : OriginalId) : Decidable (SeedRow u) := by
  unfold SeedRow
  infer_instance

def SeedAt (n : Nat) : Prop :=
  if h : n<2911 then SeedRow ⟨n,h⟩ else True

instance (n : Nat) : Decidable (SeedAt n) := by
  unfold SeedAt
  split <;> infer_instance

def SeedBlock (b : Nat) : Prop := ∀ i : Fin 16, SeedAt (16*b+i.val)

instance (b : Nat) : Decidable (SeedBlock b) := by
  unfold SeedBlock
  infer_instance

theorem seed_state (u : OriginalId) (h : SeedRow u) :
    parentState (OriginalSeedQuery12History.parent u)=
      FiniteInheritedEightAdmission.stateAt
        (parentObservation (OriginalSeedQuery12History.parent u)) 5 := by
  exact (eq_of_components h).trans
    (FiniteInheritedEightAdmission.stateAt_five
      (parentObservation (OriginalSeedQuery12History.parent u))).symm

theorem encoded_seed (u : OriginalId) (h : SeedRow u) :
    parentMonitor (OriginalSeedQuery12History.parent u)=
      FinitePrefixMonitor.encodedScan FiniteInheritedEightEncoding.delta
        FiniteInheritedEightEncoding.reset
        (parentObservation (OriginalSeedQuery12History.parent u)) 5 := by
  let a := parentObservation (OriginalSeedQuery12History.parent u)
  change FiniteInheritedEightEncoding.encode
    (parentState (OriginalSeedQuery12History.parent u))=
      FiniteInheritedEightEncoding.encode
        (FiniteInheritedEightAdmission.step
          (FiniteInheritedEightEncoding.decode
            (FinitePrefixMonitor.encodedScan FiniteInheritedEightEncoding.delta
              FiniteInheritedEightEncoding.reset a 4)) (a 4))
  rw [FiniteInheritedEightEncoding.decoded_scan]
  exact congrArg FiniteInheritedEightEncoding.encode
    ((seed_state u h).trans (FiniteInheritedEightAdmission.stateAt_step a 4))

def originalObservation (u : OriginalId) (j : Nat) : Observation :=
  SavedQuery13ProductCoverage.observe
    ((SavedFourHistoryTables.D.seed u).word.at ⟨j%5,Nat.mod_lt _ (by decide)⟩)

theorem original_observation (u : OriginalId) :
    parentObservation (OriginalSeedQuery12History.parent u)=originalObservation u := by
  funext j
  unfold parentObservation originalObservation
  rw [OriginalSeedQuery12History.original_seed_history u]

theorem original_encoded_seed (u : OriginalId) (h : SeedRow u) :
    parentMonitor (OriginalSeedQuery12History.parent u)=
      FinitePrefixMonitor.encodedScan FiniteInheritedEightEncoding.delta
        FiniteInheritedEightEncoding.reset (originalObservation u) 5 := by
  rw [← original_observation]
  exact encoded_seed u h

#print axioms seed_state
#print axioms encoded_seed
#print axioms original_observation
#print axioms original_encoded_seed
end UniformSixRelaxationProbe.OriginalSeedQuery12Tuple
