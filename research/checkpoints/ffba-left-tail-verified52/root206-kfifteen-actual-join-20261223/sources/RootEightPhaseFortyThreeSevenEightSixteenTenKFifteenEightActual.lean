import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKFifteenEightSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenActual

/-! The actual K15 Eight branch is joined to the same-Q earlier three-row
restriction. Every complete parent remains present; the actual phase40
terminal10 and phase42 terminal4 words are retained on the same suffixes.
SOURCE_ONLY: independent review and native compilation remain required. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
open PhaseFortyThreeSevenEightSixteenTenKFifteenSources
open PhaseFortyThreeSevenEightSixteenTenKFifteenTerminalSources
open PhaseFortyThreeSevenEightSixteenTenKFifteenEightSources
open PhaseThirtySixThirtyEightTenThirteenSevenActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenTenKFifteenEightActual

def EightFortyContinuation (u : Nat) (B J W T : List Nat) : Prop :=
  (u=1 ∧ B=15::3::J ∧ exitCarry W.reverse 1=1 ∧
    phase40FourRemainder J 0 (3+exitCarry J.reverse 1)=T++[10]) ∨
  (u=6 ∧ B=15::12::J ∧ exitCarry W.reverse 1=0 ∧
    phase40FourRemainder J 1 (2+exitCarry J.reverse 1)=T++[10])

abbrev KFifteenEightEarlierTrace (Q : Nat → List Nat) : Prop :=
  SixteenTenKFifteenTrace Q ∧
    ((Q 43).tail.tail.tail.tail.headD 0=15 →
      (Q 41).tail.tail.tail.headD 0≠4 →
      ∃ (u : Nat) (W R38 U B T I J R0 : List Nat),
        (u=1 ∨ u=6) ∧
        Q 38=R38++[8] ∧ Q 39=11::6::10::13::7::u::W ∧
        Q 41=10::7::6::8::13::9::T ∧
        Q 42=1::15::12::17::7::0::I ∧
        Q 43=6::7::9::11::15::7::R0 ∧
        bounded R38 ∧ bounded U ∧ bounded B ∧ bounded T ∧ bounded I ∧
        bounded W ∧ bounded J ∧ bounded R0 ∧ T≠[] ∧
        U=7::u::W ∧ B=aligned U 1 1 ∧
        exitCarry U.reverse 1=0 ∧ exitCarry T.reverse 1=1 ∧
        I=aligned T 1 1 ∧ J=aligned W 0 1 ∧
        phase8Prefix R38 8=11::6::10::13::U ∧
        phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)=
          (13::9::T)++[10] ∧
        twoPadRemainder I 0 (exitCarry I.reverse 0)=R0++[4] ∧
        EightFortyContinuation u B J W T ∧
        SevenEarlierActualTrace Q u W)

theorem returning_kfifteen_eight_earlier_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hKeep : SixteenTenKFifteenTrace Q) :
    KFifteenEightEarlierTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hFifteen hNotFourActual
  have hTen := hKeep.1.1
  have hOnly := hTen.1.1
  have hSources := hTen.1.2.1
  have h37 := hOnly.2.1.2.2.2.1
  have hNo17 := hTen.1.2.2.1
  have hSevenActual := (hKeep.2 hFifteen).1
  obtain ⟨P,D,X,N,K,A,S,R,E,k,a,hQ39,hQ40,hQ41,hQ42,hQ43,hQ44,hQ45,
    hKshape,hAshape,hP,hD,hX,hN,hK,hA,hS,hR,hE,hDword,hPr,h40,hNword,
    hXr,h42,hKf,hKr,hAword,hEword,hRne,hRf,hSf,hSr,hSne,hRows,h44⟩ := hSources
  have hk : k=15 := by
    simpa only [hQ43,hKshape,List.tail_cons,List.headD_cons] using hFifteen
  have hNotFour : X.headD 0≠4 := by
    simpa only [hQ41,List.tail_cons] using hNotFourActual
  have hPNo17 : P.headD 0≠17 := by
    simpa only [hQ39,List.tail_cons] using hNo17
  have h42full : phase42AfterFifteen N=(9::11::15::R)++[4] := by
    simpa only [hKshape,hk] using h42
  have hRhead : R.headD 0=7 := by
    simpa only [hQ43,hKshape,hk,List.tail_cons,List.headD_cons] using hSevenActual
  obtain ⟨r,R0,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr7 : r=7 := by simpa only [hRshape,List.headD_cons] using hRhead
  have hRseven : R=7::R0 := by simpa only [hr7] using hRshape
  have hR0 : bounded R0 := fun x hx =>
    hR x (by rw [hRseven]; exact List.mem_cons_of_mem 7 hx)
  obtain ⟨y,m,Z,H,hXshape,hNshape,hZ,hH,hHword,hSourceRows,h42cut⟩ :=
    phase42_kfifteen_eight_sources X N R hX hN hXr hNword h42full hNotFour
  have h40eight : phase40FourteenTail 1 D=(8::y::Z)++[10] := by
    simpa only [hXshape] using h40
  obtain ⟨U,B,hPshape,hDshape,hU,hB,hUr,hBword,hBcut⟩ :=
    phase40_eight_thirteen_predecessor P D (y::Z) hP hD hPr
      hDword h40eight hPNo17
  have hBr : exitCarry B.reverse 1≤1 :=
    exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
  have hPad : (7+exitCarry B.reverse 1)%10≤8 := by omega
  have hHead :
      (phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)).headD 0=y := by
    simpa only [List.cons_append,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hBcut
  have hUpper := ffba_kfifteen_phase40_head_upper B 0
    ((7+exitCarry B.reverse 1)%10) (by decide)
  have hy17 : y≤17 := by omega
  have hSelected : y=13 ∧ m=7 := by
    rcases hSourceRows with h13 | h18
    · exact ⟨h13.1,h13.2.2⟩
    · have hy18 := h18.1
      omega
  have h42seven : phase42EightTenRemainder H 7=(7::R0)++[4] := by
    simpa only [hSelected.2,hRseven] using h42cut
  obtain ⟨T,I,hZshape,hHshape,hT,hI,hTne,hTr,hIword,hTwoPad⟩ :=
    phase42_eight_seven_prefix Z H R0 hZ hH hHword h42seven
  have h40full : phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)=
      (13::9::T)++[10] := by
    simpa only [hSelected.1,hZshape] using hBcut
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have h38full : phase8Prefix R38 8=11::6::10::13::U := by
    have hh := hL39word.symm.trans (hQ39actual.symm.trans hQ39)
    simpa only [hPshape] using hh
  obtain ⟨hKeep38,hKeep40,W,J,hW,hJ,hJword,hCases⟩ :=
    phase38_phase40_eight_thirteen_nine_sources R38 U B T hR38
      hU hB hUr hBword h38full h40full
  obtain ⟨u,hu,hUfull,hFortyRows⟩ :
      ∃ u, (u=1 ∨ u=6) ∧ U=7::u::W ∧ EightFortyContinuation u B J W T := by
    rcases hCases with hOne | hSix
    · exact ⟨1,Or.inl rfl,hOne.1,Or.inl ⟨rfl,hOne.2⟩⟩
    · exact ⟨6,Or.inr rfl,hSix.1,Or.inr ⟨rfl,hSix.2⟩⟩
  have hActual39 : Q 39=11::6::10::13::7::u::W := by
    simpa only [hPshape,hUfull] using hQ39
  have hActual41 : Q 41=10::7::6::8::13::9::T := by
    simpa only [hXshape,hSelected.1,hZshape] using hQ41
  have hActual42 : Q 42=1::15::12::17::7::0::I := by
    simpa only [hNshape,hSelected.2,hHshape] using hQ42
  have hActual43 : Q 43=6::7::9::11::15::7::R0 := by
    simpa only [hKshape,hk,hRseven] using hQ43
  have hEarlier := returning_phase39_ten_thirteen_seven_actual Q h u W hu hActual39
  exact ⟨u,W,R38,U,B,T,I,J,R0,hu,hQ38,hActual39,hActual41,hActual42,hActual43,
    hR38,hU,hB,hT,hI,hW,hJ,hR0,hTne,hUfull,hBword,hUr,hTr,hIword,
    hJword,hKeep38,hKeep40,hTwoPad,hFortyRows,hEarlier⟩

#print axioms returning_kfifteen_eight_earlier_sources

end PhaseFortyThreeSevenEightSixteenTenKFifteenEightActual
end UniformCapLeftTailDynamics
