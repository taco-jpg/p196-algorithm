import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortySources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFivePhaseFortyTwoPreimages

/-! Join the phase40 lower bound to the phase42 rows through the identical
actual Q41 double tail. Both full producer traces remain available. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoPreimages
open PhaseFortyThreeSevenFivePhaseFortyTwoPreimages
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenFiveSameCJoin

abbrev SevenFiveSameCJoinedTrace (Q : Nat → List Nat) : Prop :=
  ∃ (A B D M R : List Nat) (t : Nat),
    Q 39=11::6::A ∧ A=(Q 39).tail.tail ∧
    Q 40=2::14::B ∧ B=(Q 40).tail.tail ∧
    Q 41=10::7::5::D ∧ D=(Q 41).tail.tail.tail ∧
    Q 42=1::15::(10+t)::M ∧ Q 43=6::7::(7+t)::R ∧
    bounded A ∧ bounded B ∧ bounded D ∧ bounded M ∧ bounded R ∧
    A≠[] ∧ B≠[] ∧ D≠[] ∧ M≠[] ∧ R≠[] ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
    exitCarry A.reverse 1=1 ∧
    t=exitCarry D.reverse 1 ∧ t≤1 ∧ exitCarry D 0=1 ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧
    M.length=D.length ∧ R.length=M.length ∧
    exitCarry ((10+t)::M).reverse 0=1 ∧ exitCarry R.reverse 0=1 ∧
    phase40AfterFourteen B=(5::D)++[10] ∧ Phase40FivePreimage A B D ∧
    phase42FiveResidual M t=R++[4]

/-- The two C witnesses are identified by their actual Q41 tail equalities.
The head0/1 rows disappear, and both full terminal residuals remain. -/
theorem phase40_phase42_same_c (Q : Nat → List Nat)
    (h40trace : SevenPhase40Trace Q)
    (h42trace : SevenFivePhase42PreimageTrace Q) :
    SevenFiveSameCJoinedTrace Q := by
  obtain ⟨A,B,C0,hQ39,hAactual,hA,hAne,hAr,hQ40,hBdef,hB,hBne,
    hQ41old,hC0actual,hC0,hC0ne,hC0f,hC0r,hMap40,hRes40,hBC,
    hC4,hC14,hPre40⟩ := h40trace
  obtain ⟨C,N,L,hQ41,hCactual,hQ42,hQ43,hLport,hPre42⟩ := h42trace
  have hCsame : C0=C := hC0actual.trans hCactual.symm
  obtain ⟨c,D,n,M,l,R,hCword,hNword,hLword,hD,hM,hR,
    hDne,hMne,hRne,hDf,hMdef,hMD,hRM,hNlinear,hRes42,hRows⟩ := hPre42
  have hc4 : 4≤c := by
    simpa only [hCsame,hCword,List.headD_cons] using hC4
  have hReduced := phase42_head_rows_of_lower l c (exitCarry D.reverse 1)
    n (exitCarry N.reverse 0) hRows hc4
  have hc5 : c=5 := hReduced.1
  let t := exitCarry D.reverse 1
  have ht : t≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hValues : n=10+t ∧ l=7+t ∧ exitCarry N.reverse 0=1 := by
    dsimp only [t]
    rcases hReduced.2 with hr | hr <;> omega
  have hn : n=10+t := hValues.1
  have hl : l=7+t := hValues.2.1
  have hNr : exitCarry ((10+t)::M).reverse 0=1 := by
    simpa only [hNword,hn] using hValues.2.2
  have hRr : exitCarry R.reverse 0=1 := by
    simpa only [hLword,List.tail_cons] using hLport
  have hC0head : C0.headD 0=5 := by
    simpa only [hCsame,hCword,List.headD_cons] using hc5
  have hPreD : Phase40FivePreimage A B D := by
    simpa only [hCsame,hCword,List.tail_cons] using hPre40 hC0head
  have hRes40D : phase40AfterFourteen B=(5::D)++[10] := by
    simpa only [hCsame,hCword,hc5] using hRes40
  have hRes42M : phase42FiveResidual M t=R++[4] :=
    (phase42_after_ten_plus M t hM ht).symm.trans
      (by simpa only [hn] using hRes42)
  have hQ41new : Q 41=10::7::5::D := by
    simpa only [hCword,hc5] using hQ41
  have hQ42new : Q 42=1::15::(10+t)::M := by
    simpa only [hNword,hn] using hQ42
  have hQ43new : Q 43=6::7::(7+t)::R := by
    simpa only [hLword,hl] using hQ43
  have hBactual : B=(Q 40).tail.tail := by
    simpa only [List.tail_cons] using
      (congrArg (fun X : List Nat => X.tail.tail) hQ40).symm
  have hDactual : D=(Q 41).tail.tail.tail := by
    simpa only [List.tail_cons] using
      (congrArg (fun X : List Nat => X.tail.tail.tail) hQ41new).symm
  exact ⟨A,B,D,M,R,t,hQ39,hAactual,hQ40,hBactual,hQ41new,hDactual,
    hQ42new,hQ43new,hA,hB,hD,hM,hR,hAne,hBne,hDne,hMne,hRne,
    hBdef,hAr,rfl,ht,hDf,hMdef,hMD,hRM,hNr,hRr,hRes40D,hPreD,hRes42M⟩

/-- The complete earlier producer and both complete source traces remain
literal conjuncts before the joined same-word consequence. -/
theorem returning_phase43_seven_five_same_c
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q ∧
      SevenFivePhase42PreimageTrace Q ∧ SevenFiveSameCJoinedTrace Q := by
  have h40 := returning_phase43_seven_five_phase40_sources Q h hsix hp hk7 h5
  have h42 := returning_phase43_seven_five_phase42_preimages Q h hsix hp hk7 h5
  exact ⟨h42.1,h40.2,h42.2,phase40_phase42_same_c Q h40.2 h42.2⟩

/-- The original terminal2 cut and second9 continuation remain unchanged. -/
theorem returning_phase12_two_second9_seven_five_same_c
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q ∧
      SevenPhase40Trace Q ∧ SevenFivePhase42PreimageTrace Q ∧
      SevenFiveSameCJoinedTrace Q := by
  have h40 := returning_phase12_two_second9_seven_five_phase40_sources
    Q h P hrow12 h9 hk7 h5
  have h42 := returning_phase12_two_second9_seven_five_phase42_preimages
    Q h P hrow12 h9 hk7 h5
  exact ⟨h42.1,h42.2.1,h40.2,h42.2.2,
    phase40_phase42_same_c Q h40.2 h42.2.2⟩

#print axioms phase40_phase42_same_c
#print axioms returning_phase43_seven_five_same_c
#print axioms returning_phase12_two_second9_seven_five_same_c
end PhaseFortyThreeSevenFiveSameCJoin
end UniformCapLeftTailDynamics
