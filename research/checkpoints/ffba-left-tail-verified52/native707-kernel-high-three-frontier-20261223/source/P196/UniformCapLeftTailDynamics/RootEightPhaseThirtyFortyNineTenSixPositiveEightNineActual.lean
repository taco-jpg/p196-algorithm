import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyNineTenSixPositiveLateActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFortyNineThirteenWordPropagation

/-! Same-Q positive-thirteen continuation through Q49.
The complete prior parent and accepted seven-later trace remain first.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelveCoupledTrace
open PhaseFortyThreeSevenLaterSources
open PhaseThirtyThirtyNineTenSixSevenTenActual
open PhaseThirtyThirtyNineTenSixPositiveLateActual
open PhaseFortySixFortyNineThirteenWordPropagation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyFortyNineTenSixPositiveEightNineActual

abbrev PositiveLateTrace (Q : Nat → List Nat) (R : List Nat) : Prop :=
    PositiveSevenTenTrace Q R ∧ Head12CompleteTrace Q ∧
    ∃ c P J b M F F1 G K k L A,
      c≤1 ∧ bounded P ∧ Q 39=11::6::10::13::(6+c)::P ∧
      J=aligned ((6+c)::P) 1 1 ∧ bounded J ∧
      b=exitCarry P.reverse 1 ∧ b≤1 ∧ M=aligned P 0 1 ∧ bounded M ∧
      J=(13+2*c+b)::M ∧ exitCarry J.reverse 1=1 ∧
      Q 40=2::14::1::7::J ∧ Q 41=10::7::6::8::F ∧ bounded F ∧
      F++[10]=paddedScan J 0 1 8 4 ∧
      F=(11+2*c+b)::F1 ∧ bounded F1 ∧
      F1++[10]=paddedScan M 1 1
        ((13+2*c+b+exitCarry M.reverse 1)%10) 4 ∧
      exitCarry F.reverse 1=1 ∧
      G=aligned F 0 1 ∧ bounded G ∧ Q 42=1::15::12::17::G ∧
      bounded K ∧ Q 43=6::7::9::11::K ∧
      K++[4]=paddedScan G 1 0 (7+exitCarry G.reverse 0) 2 ∧
      k=exitCarry K.reverse 0 ∧ k≤1 ∧ L=aligned K 1 0 ∧ bounded L ∧
      Q 44=12::15::9::(2+k)::L ∧ bounded A ∧
      Q 45=8::9::5::(12+k)::A ∧
      A++[16]=paddedScan L 0 0 (2+k+exitCarry L.reverse 0) 8

theorem returning_ten_six_positive_eight_nine_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (R : List Nat)
    (h29 : Q 29=10::6::5::4::5::6::6::12::R) :
    PositiveLateTrace Q R ∧ SevenContinuationTrace Q ∧
    ∃ k A N a M V t Y1 H1,
      k≤1 ∧ bounded A ∧ Q 45=8::9::5::(12+k)::A ∧
      N=aligned (5::(12+k)::A) 0 1 ∧ bounded N ∧
      a=exitCarry A.reverse 1 ∧ a≤1 ∧ M=aligned A 1 1 ∧ bounded M ∧
      N=11::(4+2*k+a)::M ∧ exitCarry N.reverse 1=1 ∧
      Q 46=(18::N)++[14] ∧
      V=paddedScan M 0 1 (4+2*k+a+exitCarry M.reverse 1) 4 ∧ bounded V ∧
      Q 47=16::11::(6+2*k+a)::V ∧
      11::(6+2*k+a)::V=sevenPhase46Residual N 1 0 ∧
      t=exitCarry ((6+2*k+a)::V).reverse 1 ∧ t≤1 ∧
      Y1=aligned ((6+2*k+a)::V) 1 1 ∧ bounded Y1 ∧
      Q 48=14::(3+t)::Y1 ∧ exitCarry ((3+t)::Y1).reverse 0=0 ∧
      Q 49=7::(8+t)::H1 ∧ bounded H1 ∧
      exitCarry ((8+t)::H1).reverse 0=0 ∧
      H1++[4]=paddedScan Y1 0 0 (3+t+exitCarry Y1.reverse 0) 2 ∧
      (t=1 → k=1 ∧ a=1 ∧ exitCarry V.reverse 1=1) := by
  have hParent : PositiveLateTrace Q R :=
    returning_ten_six_positive_late_words Q h R h29
  have hSaved := hParent
  rcases hParent.2.2 with
    ⟨c,P,J,b0,M0,F,F1,G,K,k,L,A,hc,hP,h39,hJdef,hJ,hb0def,hb0,
      hM0def,hM0,hJshape,hJr,h40,h41,hF,hFmap,hFshape,hF1,hF1map,hFr,
      hGdef,hG,h42,hK,h43,hKmap,hkdef,hk,hLdef,hL,h44,hA,h45,hAmap⟩
  have hEarly := hSaved.1.2
  rcases hEarly with
    ⟨uBase,BBase,MBase,CBase,cBase,DBase,PBase,hBBase,huBase0,huBase1,
      h35Base,hMBaseDef,hMBase,hCBase,hCBaseNe,hCBaseNine,h37,
      hCBaseMap,hcBaseDef,hcBase,hDBaseDef,hDBase,hPBaseDef,hPBase,h38Base,
      h39Base,hSBase,h40Base⟩
  have hsix : (Q 37).tail.headD 0=6 := by
    simp only [h37,List.tail_cons,List.headD_cons]
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 :=
    Or.inr (by simp only [h39,List.tail_cons,List.headD_cons])
  have hk7 : (Q 43).tail.headD 0=7 := by
    simp only [h43,List.tail_cons,List.headD_cons]
  have hSeven := returning_phase43_seven_later_sources Q h hsix hp hk7
  have hSevenSaved := hSeven
  rcases hSeven with ⟨hKeep,h43Source,hRows,h50,h47Ports,h51,h49,hActual⟩
  rcases hActual with
    ⟨hp6,hAinv,h41k7,hCinv,L0,U0,W0,V0,c0,
      h43old,hL0,hL0ne,hc0def,hc0,h44old,h45one,hU0,hU0ne,hU0f,hU0r,hU0shape,
      hW0,hW0ne,hW0f,hW0r,hW0c,hV0def,hV0,h46word,h46map,h47word,h48word,
      h48map,hFollow,h46,h48,hLaterRows⟩
  have hUshape : U0=9::5::(12+k)::A := (List.cons.inj (h45one.symm.trans h45)).2
  have hUW : 8+c0=9 ∧ W0=5::(12+k)::A :=
    List.cons.inj (hU0shape.symm.trans hUshape)
  have hcOne : c0=1 := by omega
  have hWshape : W0=5::(12+k)::A := hUW.2
  have hWrZero : exitCarry W0.reverse 1=0 := hW0c hcOne
  rcases h46 with
    ⟨N,Z,hNdef,hN,hNne,hNlen,hVshape,hQ47,hZdef,hZ,hZtwo,hZlen,hZf⟩
  have hNword : N=aligned (5::(12+k)::A) 0 1 := by
    simpa only [hWshape] using hNdef
  have hZword : Z=sevenPhase46Residual N 1 0 := by
    simpa only [hcOne,hWrZero] using hZdef
  obtain ⟨a,M,V,hadef,ha,hMdef,hM,hNshape,hNr,hVdef,hV,hZshape⟩ :=
    phase46_thirteen_complete_suffix A N Z k hA hN hZ hk hNword hZword
  have h46new : Q 46=(18::N)++[14] := by
    simpa only [hVshape,hcOne,hWrZero,Nat.reduceMul,Nat.reduceAdd,
      Nat.add_zero] using h46word
  have h47new : Q 47=16::11::(6+2*k+a)::V := by
    simpa only [hcOne,hWrZero,hZshape,Nat.reduceMul,Nat.reduceAdd,
      Nat.add_zero] using hQ47
  have hZcomplete : 11::(6+2*k+a)::V=sevenPhase46Residual N 1 0 := by
    simpa only [hZshape] using hZword
  have h48Z : SevenPhase48Sources Z (Q 48) (Q 49) 1 0 := by
    simpa only [hQ47,List.tail_cons,hcOne,hWrZero] using h48
  rcases h48Z with
    ⟨h48def,h48map0,r,b,z,Y,H,hrdef,hr,hbdef,hb0,hb1,hYdef,hY,hYlen,
      hQ48,hQ49,hH,hHtwo,hHlen,hHf,hHr,hHmap,hRows48⟩
  have hRow : r=1 ∧ b=14 ∧ z=7 ∧ exitCarry H.reverse 0=0 := by
    rcases hRows48 with hRow | hRow | hRow
    · have hbad : (1 : Nat)=0 := hRow.1
      omega
    · have hbad : (1 : Nat)=0 := hRow.1
      omega
    · rcases hRow with ⟨_,_,hr1,_,hb14,hz7,hhr0⟩
      exact ⟨hr1,hb14,hz7,hhr0⟩
  have hb14 : b=14 := hRow.2.1
  have hz7 : z=7 := hRow.2.2.1
  have hHrZero : exitCarry H.reverse 0=0 := hRow.2.2.2
  have hHmap14 : H++[4]=sevenPhase48Residual Y 14 := by
    simpa only [hb14] using hHmap.symm
  obtain ⟨t,Y1,H1,htdef,ht,hY1def,hY1,hYshape,hYr,hHshape,hH1,hH1map,hOne⟩ :=
    phase48_thirteen_complete_head V Z Y H k a hV hY hH hk ha
      hZshape hYdef hHmap14
  have h48new : Q 48=14::(3+t)::Y1 := by
    simpa only [hb14,hYshape] using hQ48
  have hYrNew : exitCarry ((3+t)::Y1).reverse 0=0 := by
    simpa only [hYshape] using hYr
  have h49new : Q 49=7::(8+t)::H1 := by
    simpa only [hz7,hHshape] using hQ49
  have hHrNew : exitCarry ((8+t)::H1).reverse 0=0 := by
    simpa only [hHshape] using hHrZero
  exact ⟨hSaved,hSevenSaved,k,A,N,a,M,V,t,Y1,H1,hk,hA,h45,hNword,hN,
    hadef,ha,hMdef,hM,hNshape,hNr,h46new,hVdef,hV,h47new,hZcomplete,
    htdef,ht,hY1def,hY1,h48new,hYrNew,h49new,hH1,hHrNew,hH1map,hOne⟩

#print axioms returning_ten_six_positive_eight_nine_words
end PhaseThirtyFortyNineTenSixPositiveEightNineActual
end UniformCapLeftTailDynamics
