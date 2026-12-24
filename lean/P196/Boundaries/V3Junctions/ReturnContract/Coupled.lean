import P196.Boundaries.V3Junctions.ReturnContract.OuterPort
import P196.Boundaries.V3Junctions.SourceConnection.Integration

/-! Exact original-word acceptance condition for the whole producer/refill
block. The two remainder carries are computed from the complete words;
neither a temporal carry assignment nor a preserved source class is assumed. -/
namespace V3ReturnContract.Coupled
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.WeakRefill V3SourceConnection.Integration
open V3ReturnContract.OuterPort
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def fourSplices (q : Nat) (m : RefillGauge) (A : List Nat) : Prop :=
  mwNextJ 10 (B 4) (U 4) (startState 4 q m (source A)) (V 4) (C 4)=
    U 5 ++ (cutState 4 q (source A) ++ rp (V 5) 2) ∧
  mwNextJ 10 (B 5) (U 5) (cutState 4 q (source A)) (V 5) (C 5)=
    U 6 ++ attainedState 4 q (source A) ∧
  mwNextJ 10 (B 6) (U 6) (attainedState 4 q (source A)) (V 6) (C 6)=
    U 7 ++ (refillState 4 q (source A) ++ rp (V 7) 2) ∧
  mwNextJ 10 (B 7) (U 7) (refillState 4 q (source A)) (V 7) (C 7)=
    U 8 ++ (finishState 4 q (source A) ++ V 8)

private theorem append_bound (P Q : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hQ : ∀ v ∈ Q, v≤18) :
    ∀ v ∈ P++Q, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · exact hQ v hv

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem middle_bound (A : List Nat) : ∀ v ∈ finalMiddle A, v≤18 := by
  apply append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
  intro v hv
  exact buffer_bound 7 v (List.mem_of_mem_drop hv)

/-- The fourth complete original splice holds exactly when its actual
outer port holds. The converse uses equality of the whole computed words,
not a port premise smuggled into a cap equation. -/
theorem fourth_splice_iff_port (q : Nat) (A : List Nat) :
    (mwNextJ 10 (B 7) (U 7) (refillState 4 q (source A)) (V 7) (C 7)=
      U 8 ++ (finishState 4 q (source A) ++ V 8)) ↔ secondPort A := by
  have hM := middle_bound A
  have hP := append_bound _ _ hM (buffer_bound 7)
  have hF : ∀ v ∈ nineEntryTarget 5, v≤18 := by decide +kernel
  have hc := buffer_forces_exit 7 (finalMiddle A) hM
  have h := odd_raw_correlated 7 q (finalMiddle A++buffer 7) (nineEntryTarget 5)
    (by decide) hP hF hc
  have hnext := nine_entry_phase1 6 5 (by decide) (by decide)
  have hrepair := odd_refill_repairs 6 (balancedPrefix 4 (source A)) (nineEntryTarget 5)
    (by decide) hF hnext.2.2.2
  change oddPrefix 7 (finalMiddle A++buffer 7) (nineEntryTarget 5)=
    repairedPrefix 6 (balancedPrefix 4 (source A)) at hrepair
  rw [hrepair,hnext.2.2.1,hnext.2.2.2] at h
  have hfull :
      mwNextJ 10 (B 7) (U 7) (refillState 4 q (source A)) (V 7) (C 7)=
      leftPort 7
        (norm 10 (finalMiddle A++buffer 7).reverse (1-exitLow 7 (nineEntryTarget 5))).2 ++
          (finishState 4 q (source A) ++ V 8) := by
    simpa only [refillState,finishState,finalMiddle,finalCap,Nat.reduceAdd] using h
  rw [hfull,List.append_cancel_right_eq]
  rfl

/-- Complete original four-splice acceptance is equivalent to the actual
two-remainder inequality. Bounded earlier coefficients are otherwise
arbitrary. This exact predicate is not asserted to return or persist. -/
theorem four_splices_iff_actual_remainders (q : Nat) (m : RefillGauge)
    (A : List Nat) (hA : ∀ v ∈ A, v≤18) :
    fourSplices q m A ↔ firstCarry A+secondCarry A≤1 := by
  constructor
  · intro h
    have hp := (fourth_splice_iff_port q A).mp h.2.2.2
    exact (block_second_port_iff A hA).mp hp
  · intro hc
    have hp1 := block_first_port A hA
    have hp2 := (block_second_port_iff A hA).mpr hc
    have hP : ∀ v ∈ source A, v≤18 := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · decide
      · exact hA v hv
    exact V3SourceConnection.Integration.producer_refill_block 4 q m (source A)
      (by decide) hP (by simpa only [firstPort,V3SourceConnection.Cuts.shortMiddle] using hp1)
      (by simpa only [secondPort,finalMiddle,nineEntryTarget] using hp2)

#print axioms fourth_splice_iff_port
#print axioms four_splices_iff_actual_remainders
end V3ReturnContract.Coupled
