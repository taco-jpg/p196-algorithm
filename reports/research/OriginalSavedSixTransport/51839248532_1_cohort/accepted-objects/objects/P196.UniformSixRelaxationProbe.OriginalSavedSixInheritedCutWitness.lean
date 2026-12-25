import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables
import P196.UniformSixRelaxationProbe.IntervalProductTwelveCycle

/-!
One exact original SavedSix path and a recorded inherited-product cut.

The four SeedIds, their words, and their three original arrows are checked
against the already accepted original tables. Only the three complete
outgoing rows349,2911,2912 of saved product95053 are copied below. The
fallback of recordedOutgoing is not a claim about any other product row.
The source manifest binds these literal rows to that immutable result.

The actual word violates the already accepted EightInterval predicate.
This is an abstract saved-graph witness, not a physical First228 witness,
a complete product-table certificate, or a hidden-period assertion.
-/
namespace UniformSixRelaxationProbe.OriginalSavedSixInheritedCutWitness

open SavedFiveHistorySeedCoverage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def seed349 : SeedId := ⟨349,by decide⟩
def seed792 : SeedId := ⟨792,by decide⟩
def seed1302 : SeedId := ⟨1302,by decide⟩
def seed1920 : SeedId := ⟨1920,by decide⟩

def wordIndices (w : Five) : List Nat :=
  [w.a.val,w.b.val,w.c.val,w.d.val,w.e.val]

/-- Exact original array positions, including their source/target histories. -/
theorem original_seed_word_bindings :
    (SavedFourHistoryTables.D.seed seed349).source.val=384 ∧
    (SavedFourHistoryTables.D.seed seed349).target.val=766 ∧
    wordIndices (SavedFourHistoryTables.D.seed seed349).word=[21,44,68,99,123] ∧
    (SavedFourHistoryTables.D.seed seed792).source.val=766 ∧
    (SavedFourHistoryTables.D.seed seed792).target.val=1028 ∧
    wordIndices (SavedFourHistoryTables.D.seed seed792).word=[44,68,99,123,148] ∧
    (SavedFourHistoryTables.D.seed seed1302).source.val=1028 ∧
    (SavedFourHistoryTables.D.seed seed1302).target.val=1601 ∧
    wordIndices (SavedFourHistoryTables.D.seed seed1302).word=[68,99,123,148,0] ∧
    (SavedFourHistoryTables.D.seed seed1920).source.val=1601 ∧
    (SavedFourHistoryTables.D.seed seed1920).target.val=1934 ∧
    wordIndices (SavedFourHistoryTables.D.seed seed1920).word=[99,123,148,0,41] := by
  decide

/-- Complete copied rows at the three stated original product IDs only. -/
def recordedOutgoing : Nat → List Nat
  | 349 => [2911,793]
  | 2911 => [2912,1303]
  | 2912 => [1923]
  | _ => []

/-- The four stated product payloads retain their original SeedId and
prefix code. No payload for another product ID is asserted. -/
def recordedNode : Nat → Option (Nat × Nat)
  | 349 => some (349,5)
  | 2911 => some (792,6)
  | 2912 => some (1302,7)
  | 1920 => some (1920,0)
  | _ => none

/-- The original three-arrow path is present; its recorded product prefix
has no arrow to the stated original target1920. -/
theorem original_path_with_recorded_cut :
    recordedNode 349=some (seed349.val,5) ∧
    recordedNode 2911=some (seed792.val,6) ∧
    recordedNode 2912=some (seed1302.val,7) ∧
    recordedNode 1920=some (seed1920.val,0) ∧
    seed792 ∈ SavedSixSuccessorTables.S.outgoing seed349 ∧
    seed1302 ∈ SavedSixSuccessorTables.S.outgoing seed792 ∧
    seed1920 ∈ SavedSixSuccessorTables.S.outgoing seed1302 ∧
    2911 ∈ recordedOutgoing 349 ∧
    2912 ∈ recordedOutgoing 2911 ∧
    1920 ∉ recordedOutgoing 2912 := by
  decide

def denseWord (i : Nat) : Base :=
  SavedFourHistoryTables.baseOfNat
    ([21,44,68,99,123,148,0,41].getD i 0)

def observedW (i : Nat) : Nat :=
  SavedFiveHistorySeedCoverage.value (denseWord i) ⟨0,by decide⟩

def observedLow (i : Nat) : Nat :=
  SavedFiveHistorySeedCoverage.low (denseWord i) ⟨0,by decide⟩

/-- These readouts use the accepted core-code definitions, not a new
choice of boundary ports. The last inlet is absent from the seven ports. -/
theorem original_word_readouts :
    (List.range 8).map observedW=[11,2,4,6,14,9,0,0] ∧
    (List.range 7).map observedLow=[0,0,0,1,0,1,0] ∧
    (SavedFiveHistorySeedCoverage.phase (denseWord 0)).val=0 := by
  decide

/-- Original SavedSix adjacency alone does not enforce this inherited
eight-row predicate. No physical realization of the word is asserted. -/
theorem violates_inherited_eight_interval :
    ¬ IntervalProductTwelveCycle.EightInterval observedW observedLow := by
  unfold IntervalProductTwelveCycle.EightInterval
  decide

#print axioms original_seed_word_bindings
#print axioms original_path_with_recorded_cut
#print axioms original_word_readouts
#print axioms violates_inherited_eight_interval

end UniformSixRelaxationProbe.OriginalSavedSixInheritedCutWitness
