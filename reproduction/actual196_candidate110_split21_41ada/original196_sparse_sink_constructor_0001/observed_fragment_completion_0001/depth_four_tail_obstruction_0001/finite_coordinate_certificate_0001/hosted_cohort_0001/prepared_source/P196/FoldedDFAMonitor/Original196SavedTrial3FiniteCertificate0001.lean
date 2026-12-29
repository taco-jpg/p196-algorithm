import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0000
import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0001
import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0002
import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0003
import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0004
import P196.FoldedDFAMonitor.Original196SavedTrial3FiniteStates0005

/- Exact saved trial0003 data; generated source only, pending kernel checking. -/
namespace Agent104.DFASafety.Original196SavedTrial3FiniteCertificate0001

open Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001
open Agent104.DFASafety.BoundedCompletionTail0001
open Agent104.DFASafety.Original196Filter2ExactTailBridge0001
open Agent104.DFASafety.Original196FiniteDepthCertificate0001

private theorem all_states_join_512_1024 (final : Fin 2916 → Option Nat → Bool) :
    checkWindow (stateCheck (machine final) coordinateData) 512 1024 = true := by
  exact checkWindow_join (stateCheck (machine final) coordinateData) 512 512 512 (state_block_0001 final) (state_block_0002 final)

private theorem all_states_join_0_1536 (final : Fin 2916 → Option Nat → Bool) :
    checkWindow (stateCheck (machine final) coordinateData) 0 1536 = true := by
  exact checkWindow_join (stateCheck (machine final) coordinateData) 0 512 1024 (state_block_0000 final) (all_states_join_512_1024 final)

private theorem all_states_join_2048_868 (final : Fin 2916 → Option Nat → Bool) :
    checkWindow (stateCheck (machine final) coordinateData) 2048 868 = true := by
  exact checkWindow_join (stateCheck (machine final) coordinateData) 2048 512 356 (state_block_0004 final) (state_block_0005 final)

private theorem all_states_join_1536_1380 (final : Fin 2916 → Option Nat → Bool) :
    checkWindow (stateCheck (machine final) coordinateData) 1536 1380 = true := by
  exact checkWindow_join (stateCheck (machine final) coordinateData) 1536 512 868 (state_block_0003 final) (all_states_join_2048_868 final)

private theorem all_states_join_0_2916 (final : Fin 2916 → Option Nat → Bool) :
    checkWindow (stateCheck (machine final) coordinateData) 0 2916 = true := by
  exact checkWindow_join (stateCheck (machine final) coordinateData) 0 1536 1380 (all_states_join_0_1536 final) (all_states_join_1536_1380 final)

theorem finite_coordinate_certificate (final : Fin 2916 → Option Nat → Bool) :
    Certificate (machine final) coordinateData 4 := by
  exact { rank_checked := rank_certificate,
          states_checked := all_states_join_0_2916 final,
          start_checked := start_certificate final }

theorem saved_trial3_raw_bounds (final : Fin 2916 → Option Nat → Bool)
    (a : Fin 2916) (q : Nat) (hq : q ≤ 18) :
    coordinateData.rawBase a < 2883 ∧ coordinateData.rawStep a q < 2916 ∧
      coordinateData.filter a < 36 :=
  checked_raw_bounds (machine final) coordinateData 4
    (finite_coordinate_certificate final) a q hq

theorem saved_trial3_reconstruction (final : Fin 2916 → Option Nat → Bool)
    (xs : List Nat) (hlegal : LegalPairWord xs) :
    (machine final).run (machine final).start xs =
      coordinateData.rebuild
        (coordinateData.base ((machine final).run (machine final).start xs))
        (filter2Run xs) :=
  checked_reconstruction (machine final) coordinateData 4
    (finite_coordinate_certificate final) xs hlegal

theorem saved_trial3_no_sink_certificate (final : Fin 2916 → Option Nat → Bool)
    (productRows : List (ProductRow 2916)) (safetyRows : List (SafetyRow 2916)) :
    checkCertificate196WithSink (machine final) productRows safetyRows ≠ true :=
  checked_no_sink_certificate (machine final) coordinateData
    (finite_coordinate_certificate final) productRows safetyRows

#print axioms finite_coordinate_certificate
#print axioms saved_trial3_raw_bounds
#print axioms saved_trial3_reconstruction
#print axioms saved_trial3_no_sink_certificate

end Agent104.DFASafety.Original196SavedTrial3FiniteCertificate0001
