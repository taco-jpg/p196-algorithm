import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveEarlierRows
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortyTwoPreimages

/-! The phase42 preimages are attached to the identical actual C,N,L of the
complete K7/head5 producer. Every earlier physical predicate is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenFivePhaseFortyTwoPreimages

abbrev SevenFivePhase42PreimageTrace (Q : Nat → List Nat) : Prop :=
  ∃ C N L,
    Q 41=10::7::C ∧ C=(Q 41).tail.tail ∧
    Q 42=1::15::N ∧ Q 43=6::7::L ∧
    exitCarry L.tail.reverse 0=1 ∧ Phase42PreimageTrace C N L

private theorem seven_five_actual_phase42_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hPrior : SevenFiveEarlierCompleteTrace Q) :
    SevenFivePhase42PreimageTrace Q := by
  obtain ⟨C,N,L,h41,hCactual,hCne,hCf,hCr,hNdef,hN,hNne,
    h42,h43,hL,hLne,hmap,hres,hNC,hLN,hL5,hQ435⟩ := hPrior.2.1
  obtain ⟨L0,M,W,N0,Z,Y,H,h43old,h45,h46,h47,h48,h49,
    hM,hNold,hY,h44res,h46res,h48res,hMr,hRows⟩ := hPrior.2.2
  have hLsame : L0=L :=
    (List.cons.inj (List.cons.inj (h43old.symm.trans h43)).2).2
  have hb41 : bounded (Q 41) := by
    intro x hx
    exact (h 41 (by decide)).1 x (List.mem_append_left _ hx)
  have hC : bounded C := by
    intro x hx
    apply hb41 x
    rw [h41]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 7 hx)
  have hheadsOld : L0.headD 0=7 ∨ L0.headD 0=8 := by
    unfold EarlierFiveRows at hRows
    rcases hRows with hr | hr
    · exact Or.inl hr.1
    · exact Or.inr hr.1
  have hportOld : exitCarry L0.tail.reverse 0=1 := by
    unfold EarlierFiveRows at hRows
    rcases hRows with hr | hr <;> exact hr.2.1
  have hheads : L.headD 0=7 ∨ L.headD 0=8 := by
    simpa only [hLsame] using hheadsOld
  have hport : exitCarry L.tail.reverse 0=1 := by
    simpa only [hLsame] using hportOld
  have hnew := phase42_seven_eight_complete C N L hC hN hL hCf hCr
    hNdef hres hheads
  exact ⟨C,N,L,h41,hCactual,h42,h43,hport,hnew⟩

/-- The whole preceding K7/head5 producer remains the literal first conjunct. -/
theorem returning_phase43_seven_five_phase42_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SevenFiveEarlierCompleteTrace Q ∧ SevenFivePhase42PreimageTrace Q := by
  have hkeep := returning_phase43_seven_five_earlier_rows Q h hsix hp hk7 h5
  exact ⟨hkeep,seven_five_actual_phase42_preimages Q h hkeep⟩

/-- The original terminal2 cut and second9 premise remain explicit. -/
theorem returning_phase12_two_second9_seven_five_phase42_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q ∧
      SevenFivePhase42PreimageTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_five_earlier_rows
    Q h P hrow12 h9 hk7 h5
  exact ⟨hkeep.1,hkeep.2,seven_five_actual_phase42_preimages Q h hkeep.2⟩

#print axioms returning_phase43_seven_five_phase42_preimages
#print axioms returning_phase12_two_second9_seven_five_phase42_preimages
end PhaseFortyThreeSevenFivePhaseFortyTwoPreimages
end UniformCapLeftTailDynamics
