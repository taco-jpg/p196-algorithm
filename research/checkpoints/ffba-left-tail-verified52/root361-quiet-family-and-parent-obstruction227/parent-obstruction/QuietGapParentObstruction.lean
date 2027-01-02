import P196.OriginalCountObserver.FixedDepthTwoImageProjection

/-! A fixed obstruction to forward-collapse of one counted fullBase fibre.
This module concerns the concrete no-overflow parent of family 0.
It does not assert a fullRawSignature collision of their successor words,
H10 membership of these selected grandparents, or literal196 membership. -/
namespace P196.OriginalCountObserver.QuietGapParentObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.CorrelatedPredecessors (observation)
open P196.OriginalCountObserver.FixedDepthTwoImageProjection (BaseSize fullBase)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def grandparent : Word := ⟨[2, 2, 0, 5, 15, 4, 4, 9, 15, 5, 0, 2, 2], some 0⟩
def competingGrandparent : Word := ⟨[2, 2, 5, 5, 10, 4, 4, 9, 15, 5, 0, 2, 2], some 0⟩
def chosenParent : Word := ⟨[4, 4, 0, 11, 10, 9, 9, 9, 10, 11, 0, 4, 4], some 0⟩
def competingParent : Word := ⟨[4, 4, 10, 11, 0, 9, 9, 9, 10, 11, 0, 4, 4], some 0⟩

private def baseState (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private theorem base_step_00 :
    fullBase.step (baseState 0) 2 = baseState 13000951 := by
  decide +kernel

private theorem base_step_01 :
    fullBase.step (baseState 13000951) 2 = baseState 81579202 := by
  decide +kernel

private theorem base_step_02 :
    fullBase.step (baseState 81579202) 0 = baseState 8722132 := by
  decide +kernel

private theorem base_step_03 :
    fullBase.step (baseState 8722132) 5 = baseState 90151990 := by
  decide +kernel

private theorem base_step_04 :
    fullBase.step (baseState 90151990) 15 = baseState 124454218 := by
  decide +kernel

private theorem base_step_05 :
    fullBase.step (baseState 124454218) 4 = baseState 471625654 := by
  decide +kernel

private theorem base_step_06 :
    fullBase.step (baseState 471625654) 4 = baseState 1307323213 := by
  decide +kernel

private theorem base_step_07 :
    fullBase.step (baseState 1307323213) 9 = baseState 1307295592 := by
  decide +kernel

private theorem base_step_08 :
    fullBase.step (baseState 1307295592) 15 = baseState 124456447 := by
  decide +kernel

private theorem base_step_09 :
    fullBase.step (baseState 124456447) 5 = baseState 471597622 := by
  decide +kernel

private theorem base_step_10 :
    fullBase.step (baseState 471597622) 0 = baseState 497307724 := by
  decide +kernel

private theorem base_step_11 :
    fullBase.step (baseState 497307724) 2 = baseState 1320178075 := by
  decide +kernel

private theorem base_step_12 :
    fullBase.step (baseState 1320178075) 2 = baseState 1320180511 := by
  decide +kernel

private theorem base_step_13 :
    fullBase.step (baseState 81579202) 5 = baseState 90151990 := by
  decide +kernel

private theorem base_step_14 :
    fullBase.step (baseState 90151990) 5 = baseState 90154219 := by
  decide +kernel

private theorem base_step_15 :
    fullBase.step (baseState 90154219) 10 = baseState 441596758 := by
  decide +kernel

private theorem base_step_16 :
    fullBase.step (baseState 441596758) 4 = baseState 1264482004 := by
  decide +kernel

private theorem base_step_17 :
    fullBase.step (baseState 1264482004) 4 = baseState 1324466053 := by
  decide +kernel

private theorem base_step_18 :
    fullBase.step (baseState 1324466053) 9 = baseState 1324438432 := by
  decide +kernel

private theorem base_step_19 :
    fullBase.step (baseState 1324438432) 15 = baseState 124456447 := by
  decide +kernel

private theorem run_grandparent :
    fullBase.run fullBase.start grandparent.pairs = baseState 1320180511 := by
  change fullBase.run (baseState 0) [2, 2, 0, 5, 15, 4, 4, 9, 15, 5, 0, 2, 2] = _
  change fullBase.run (fullBase.step (baseState 0) 2) [2, 0, 5, 15, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_00]
  change fullBase.run (fullBase.step (baseState 13000951) 2) [0, 5, 15, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_01]
  change fullBase.run (fullBase.step (baseState 81579202) 0) [5, 15, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_02]
  change fullBase.run (fullBase.step (baseState 8722132) 5) [15, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_03]
  change fullBase.run (fullBase.step (baseState 90151990) 15) [4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_04]
  change fullBase.run (fullBase.step (baseState 124454218) 4) [4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_05]
  change fullBase.run (fullBase.step (baseState 471625654) 4) [9, 15, 5, 0, 2, 2] = _
  rw [base_step_06]
  change fullBase.run (fullBase.step (baseState 1307323213) 9) [15, 5, 0, 2, 2] = _
  rw [base_step_07]
  change fullBase.run (fullBase.step (baseState 1307295592) 15) [5, 0, 2, 2] = _
  rw [base_step_08]
  change fullBase.run (fullBase.step (baseState 124456447) 5) [0, 2, 2] = _
  rw [base_step_09]
  change fullBase.run (fullBase.step (baseState 471597622) 0) [2, 2] = _
  rw [base_step_10]
  change fullBase.run (fullBase.step (baseState 497307724) 2) [2] = _
  rw [base_step_11]
  change fullBase.run (fullBase.step (baseState 1320178075) 2) [] = _
  rw [base_step_12]
  rfl

private theorem run_competingGrandparent :
    fullBase.run fullBase.start competingGrandparent.pairs = baseState 1320180511 := by
  change fullBase.run (baseState 0) [2, 2, 5, 5, 10, 4, 4, 9, 15, 5, 0, 2, 2] = _
  change fullBase.run (fullBase.step (baseState 0) 2) [2, 5, 5, 10, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_00]
  change fullBase.run (fullBase.step (baseState 13000951) 2) [5, 5, 10, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_01]
  change fullBase.run (fullBase.step (baseState 81579202) 5) [5, 10, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_13]
  change fullBase.run (fullBase.step (baseState 90151990) 5) [10, 4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_14]
  change fullBase.run (fullBase.step (baseState 90154219) 10) [4, 4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_15]
  change fullBase.run (fullBase.step (baseState 441596758) 4) [4, 9, 15, 5, 0, 2, 2] = _
  rw [base_step_16]
  change fullBase.run (fullBase.step (baseState 1264482004) 4) [9, 15, 5, 0, 2, 2] = _
  rw [base_step_17]
  change fullBase.run (fullBase.step (baseState 1324466053) 9) [15, 5, 0, 2, 2] = _
  rw [base_step_18]
  change fullBase.run (fullBase.step (baseState 1324438432) 15) [5, 0, 2, 2] = _
  rw [base_step_19]
  change fullBase.run (fullBase.step (baseState 124456447) 5) [0, 2, 2] = _
  rw [base_step_09]
  change fullBase.run (fullBase.step (baseState 471597622) 0) [2, 2] = _
  rw [base_step_10]
  change fullBase.run (fullBase.step (baseState 497307724) 2) [2] = _
  rw [base_step_11]
  change fullBase.run (fullBase.step (baseState 1320178075) 2) [] = _
  rw [base_step_12]
  rfl

theorem grandparents_ready_and_mod11 :
    Ready grandparent ∧ Ready competingGrandparent ∧
      V grandparent % 11 = 0 ∧ V competingGrandparent % 11 = 0 := by
  decide +kernel

theorem original_edges :
    stepWord grandparent = chosenParent ∧
      stepWord competingGrandparent = competingParent := by
  decide +kernel

theorem grandparents_same_count_and_base :
    grandparent.pairs.length = 13 ∧
      competingGrandparent.pairs.length = 13 ∧
      observation fullBase grandparent =
        observation fullBase competingGrandparent := by
  refine ⟨rfl, rfl, ?_⟩
  change (fullBase.run fullBase.start grandparent.pairs, some 0) =
    (fullBase.run fullBase.start competingGrandparent.pairs, some 0)
  rw [run_grandparent, run_competingGrandparent]

theorem distinct_forward_images :
    stepWord competingGrandparent ≠ stepWord grandparent := by
  rw [original_edges.1, original_edges.2]
  decide

theorem no_counted_base_forward_collapse :
    ¬ (∀ r : Word, Ready r →
      r.pairs.length = grandparent.pairs.length →
      observation fullBase r = observation fullBase grandparent →
      stepWord r = chosenParent) := by
  intro h
  have he : stepWord competingGrandparent = chosenParent :=
    h competingGrandparent grandparents_ready_and_mod11.2.1 rfl
      grandparents_same_count_and_base.2.2.symm
  have hn : competingParent ≠ chosenParent := by decide
  exact hn (original_edges.2.symm.trans he)

#print axioms grandparents_ready_and_mod11
#print axioms original_edges
#print axioms grandparents_same_count_and_base
#print axioms distinct_forward_images
#print axioms no_counted_base_forward_collapse

end P196.OriginalCountObserver.QuietGapParentObstruction
