import P196.UniformSixRelaxationProbe.SavedFourHistoryTables
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions

/-! Exact original2911-to-Query12 history binding. This supplies no inherited
monitor scan, successor completeness, physical Entry or original196 claim. -/
namespace UniformSixRelaxationProbe.OriginalSeedQuery12History
open SavedFiveHistorySeedCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev OriginalId := SeedId

def parent (u : OriginalId) : SavedQuery13ProductCoverage.ParentId :=
  ⟨u.val, Nat.lt_trans u.isLt (by decide)⟩

def parentFive (p : SavedQuery13ProductCoverage.ParentId) : Five :=
  ⟨SavedQuery13ProductCoverage.parentHistory p 0,
   SavedQuery13ProductCoverage.parentHistory p 1,
   SavedQuery13ProductCoverage.parentHistory p 2,
   SavedQuery13ProductCoverage.parentHistory p 3,
   SavedQuery13ProductCoverage.parentHistory p 4⟩

def HistoryRow (u : OriginalId) : Prop :=
  parentFive (parent u) = (SavedFourHistoryTables.D.seed u).word

instance (u : OriginalId) : Decidable (HistoryRow u) := by
  unfold HistoryRow
  infer_instance

def HistoryAt (n : Nat) : Prop :=
  if h : n<2911 then HistoryRow ⟨n,h⟩ else True

instance (n : Nat) : Decidable (HistoryAt n) := by
  unfold HistoryAt
  split <;> infer_instance

def Block (b : Nat) : Prop :=
  ∀ i : Fin 32, HistoryAt (32*b+i.val)

instance (b : Nat) : Decidable (Block b) := by
  unfold Block
  infer_instance

theorem parentFive_at (p : SavedQuery13ProductCoverage.ParentId) :
    (parentFive p).at = SavedQuery13ProductCoverage.parentHistory p := by
  funext j
  fin_cases j <;> rfl

theorem history_binding_of_row (u : OriginalId) (h : HistoryRow u) :
    SavedQuery13ProductCoverage.parentHistory (parent u) =
      (SavedFourHistoryTables.D.seed u).word.at := by
  have hf := congrArg Five.at h
  simpa only [parentFive_at] using hf

#print axioms parentFive_at
#print axioms history_binding_of_row
end UniformSixRelaxationProbe.OriginalSeedQuery12History
