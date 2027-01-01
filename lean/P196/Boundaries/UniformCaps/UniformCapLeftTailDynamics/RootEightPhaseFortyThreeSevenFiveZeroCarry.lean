import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveTenSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortySourceNine
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveTerminalSources

/-! The three complete phase40 preimage rows all bound the same phase41
suffix head. The generic phase42 theorem then fixes its actual carry to0.
Both complete head and terminal residual equations remain attached to the
same physical words. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseFortyThreeSevenFivePhaseFortyTwoPreimages
open PhaseFortyThreeSevenFiveSameCJoin
open PhaseFortyThreeSevenFiveTenSources
open PhaseFortyThreeSevenPhaseFortySourceNine
open PhaseFortyThreeSevenFiveTerminalSources
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenFiveZeroCarry

/-- The b9 row uses its actual reflected outlet1. Its whole terminal10
map is retained before extracting the head; no source bound is needed. -/
theorem phase40_nine_tail_head_bound
    (E D : List Nat) (hEr : exitCarry E.reverse 1=1)
    (hDne : D≠[]) (hmap : phase40FourteenTail 9 E=D++[10]) :
    D.headD 0≤9 := by
  have hlen : E.length=D.length := by
    have hh := congrArg List.length hmap
    simp only [phase40FourteenTail,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hEne : E≠[] := by
    intro he
    apply hDne
    apply List.length_eq_zero_iff.mp
    simpa only [he,List.length_nil] using hlen.symm
  obtain ⟨e,V,hEword⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨d,T,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hzero :
      List.zipWith (·+·) (digits E 1++[4+exitCarry E 1])
        (0::(digits E.reverse 1).reverse)=D++[10] := by
    simpa only [phase40FourteenTail,hEr,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hmap
  have hhead : (e+1)%10=d := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hzero
    simpa only [hEword,hDword,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
  have hmod : (e+1)%10<10 := Nat.mod_lt (e+1) (by decide)
  have hd : d≤9 := by omega
  simpa only [hDword,List.headD_cons] using hd

/-- Reuse the existing a10 bound and the stronger a9 complete record.
The remaining a14 row supplies b9 and the same actual reflected outlet1. -/
theorem phase40_all_preimages_head_bound
    (A B D : List Nat) (hPre : Phase40FivePreimage A B D)
    (hD : bounded D) (hDne : D≠[]) :
    Phase40FivePreimage A B D ∧ D.headD 0≤10 := by
  refine ⟨hPre,?_⟩
  have hCases := hPre
  obtain ⟨a,P,b,E,r,hAword,hP,hBword,hE,hEdef,hrdef,hrle,
    hAout,hbdef,hres,hrem,hRows⟩ := hCases
  rcases hRows with h10 | h9 | h14
  · have hmap0 : phase40FourteenTail 0 E=D++[10] := by
      simpa only [h10.2.2] using hrem
    exact (phase40_zero_tail_head_bound E D hE hmap0).2.2.2
  · have hA9 : A.headD 0=9 := by
      simpa only [hAword,List.headD_cons] using h9.1
    have hNine := phase40_five_nine_following_zero A B D hPre hD hA9
    obtain ⟨P0,E0,hA0,hB0,hComplete⟩ := hNine.2.2
    obtain ⟨hP0,hE0,hD0,hPr0,hEword0,hEr0,hmap0,
      hEne0,hDne0,hlen0,hlo0,hhi0,hD8⟩ := hComplete
    omega
  · have hEr : exitCarry E.reverse 1=1 := hrdef.symm.trans h14.2.2.2
    have hmap9 : phase40FourteenTail 9 E=D++[10] := by
      simpa only [h14.2.2.1] using hrem
    have hD9 := phase40_nine_tail_head_bound E D hEr hDne hmap9
    omega

abbrev SevenFiveZeroCarryTrace (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 41).tail.tail.tail.reverse 1=0 ∧
    (Q 42).tail.tail.headD 0=10 ∧ (Q 43).tail.tail.headD 0=7 ∧
    TenPhase42Following (Q 41).tail.tail.tail
      (Q 42).tail.tail.tail (Q 43).tail.tail.tail

/-- The small-head supplier has no a10 premise. All its inputs below are
the identical bounded words and actual carry supplied by the joined trace. -/
theorem same_c_zero_carry
    (Q : Nat → List Nat) (hJoin : SevenFiveSameCJoinedTrace Q) :
    SevenFiveSameCJoinedTrace Q ∧ SevenFiveZeroCarryTrace Q := by
  refine ⟨hJoin,?_⟩
  obtain ⟨A,B,D,M,R,t,h39,hAactual,h40,hBactual,h41,hDactual,h42,h43,
    hA,hB,hD,hM,hR,hAne,hBne,hDne,hMne,hRne,hBdef,hAr,hbit,ht,
    hDf,hMdef,hMD,hRM,hNr,hRr,h40map,h40pre,h42map⟩ := hJoin
  have hHead := phase40_all_preimages_head_bound A B D h40pre hD hDne
  have hFollowing := phase42_five_small_head_rows D M R t
    hD hM hR hDne hHead.2 hbit hMdef hRr h42map
  have htzero : t=0 := hFollowing.1
  have hzero : exitCarry D.reverse 1=0 := hbit.symm.trans htzero
  have hphysical : exitCarry D.reverse 1=0 ∧ (10:Nat)=10 ∧ (7:Nat)=7 ∧
      TenPhase42Following D M R := ⟨hzero,rfl,rfl,hFollowing.2⟩
  simpa only [SevenFiveZeroCarryTrace,h41,h42,h43,List.tail_cons,
    List.headD_cons,htzero,Nat.add_zero] using hphysical

/-- Head and terminal restrictions are attached to the same joined trace,
including both complete residual peels. -/
theorem same_c_zero_carry_and_terminal
    (Q : Nat → List Nat) (hJoin : SevenFiveSameCJoinedTrace Q) :
    SevenFiveSameCJoinedTrace Q ∧ SevenFiveZeroCarryTrace Q ∧
      SevenFiveSameCTerminalTrace Q := by
  exact ⟨hJoin,(same_c_zero_carry Q hJoin).2,
    (same_c_join_terminal Q hJoin).2⟩

/-- Preserve the complete four-part parent before adding the two traces. -/
theorem returning_phase43_seven_five_zero_carry
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q ∧
      SevenFivePhase42PreimageTrace Q ∧ SevenFiveSameCJoinedTrace Q) ∧
      SevenFiveZeroCarryTrace Q ∧ SevenFiveSameCTerminalTrace Q := by
  have hkeep := returning_phase43_seven_five_same_c Q h hsix hp hk7 h5
  have hnew := same_c_zero_carry_and_terminal Q hkeep.2.2.2
  exact ⟨hkeep,hnew.2.1,hnew.2.2⟩

/-- Preserve all original terminal2/second9 premises and the five-part
parent; the new carry and both word restrictions use its literal tails. -/
theorem returning_phase12_two_second9_seven_five_zero_carry
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q ∧
      SevenPhase40Trace Q ∧ SevenFivePhase42PreimageTrace Q ∧
      SevenFiveSameCJoinedTrace Q) ∧ SevenFiveZeroCarryTrace Q ∧
      SevenFiveSameCTerminalTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_five_same_c
    Q h P hrow12 h9 hk7 h5
  have hnew := same_c_zero_carry_and_terminal Q hkeep.2.2.2.2
  exact ⟨hkeep,hnew.2.1,hnew.2.2⟩

#print axioms phase40_nine_tail_head_bound
#print axioms phase40_all_preimages_head_bound
#print axioms same_c_zero_carry
#print axioms same_c_zero_carry_and_terminal
#print axioms returning_phase43_seven_five_zero_carry
#print axioms returning_phase12_two_second9_seven_five_zero_carry
end PhaseFortyThreeSevenFiveZeroCarry
end UniformCapLeftTailDynamics
