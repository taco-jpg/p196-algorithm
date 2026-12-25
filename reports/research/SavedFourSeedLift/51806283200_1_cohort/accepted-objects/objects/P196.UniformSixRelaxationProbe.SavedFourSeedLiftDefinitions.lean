import P196.UniformSixRelaxationProbe.SavedFourSeedLiftData
import P196.UniformSixRelaxationProbe.RetainedFourArrowSavedFive
import P196.UniformSixRelaxationProbe.SavedFourHistoryTables

/-!
The shared Tables value is imported unchanged. A row certificate includes
raw-ID bounds, so the total Fin constructor below cannot silently identify
an out-of-range stored SeedId with another seed. No support catalog is read.
-/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def rawRow (u : HistoryId) : List (Nat × Nat) :=
  SavedFourSeedLiftData.rawRows.getD u.val []

private theorem seedCount_pos : 0 < (2911 : Nat) := by decide

def seedIndex (n : Nat) : SeedId :=
  ⟨n % 2911, Nat.mod_lt n seedCount_pos⟩

def liftCell (r : Nat × Nat) : LiftCell :=
  ⟨r.1, seedIndex r.2⟩

def liftRows : LiftRows :=
  fun u => (rawRow u).map liftCell

def RawIdsBounded (u : HistoryId) : Prop :=
  (rawRow u).all (fun r => decide (r.1 < 2314 ∧ r.2 < 2911)) = true

def RowCertified (u : HistoryId) : Prop :=
  RawIdsBounded u ∧
  SeedLiftRow SavedFourHistoryTables.D liftRows u

instance (u : HistoryId) : Decidable (RowCertified u) := by
  unfold RowCertified RawIdsBounded
  infer_instance

theorem raw_seed_exact (u : HistoryId) (r : Nat × Nat)
    (hb : RawIdsBounded u) (hr : r ∈ rawRow u) :
    (liftCell r).seed.val = r.2 := by
  have h : r.1 < 2314 ∧ r.2 < 2911 :=
    of_decide_eq_true (List.all_eq_true.mp hb r hr)
  change r.2 % 2911 = r.2
  exact Nat.mod_eq_of_lt h.2

#print axioms liftRows
#print axioms RowCertified
#print axioms raw_seed_exact

end UniformSixRelaxationProbe.SavedFourSeedLift
