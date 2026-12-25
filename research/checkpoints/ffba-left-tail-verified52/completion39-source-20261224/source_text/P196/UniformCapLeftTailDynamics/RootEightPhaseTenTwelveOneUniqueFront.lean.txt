import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneElevenTwelveExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneElevenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierExclusion

/-! Compose the three actual B12 exclusions. The complete existing
four-front trace is retained; its unique surviving phase7 pair is13/12. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original B12 witness and every complete word remain unchanged.
Only the actual thirteen/twelve alternative survives the three exclusions. -/
theorem returning_phase10_twelve_one_phase7_unique_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s ∧
        ∃ p b a x E k U u v F l,
          Q 9=p::b::D ∧ bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧
          k=(x+(a+1)/10)/10 ∧
          PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
          phase8Residual E k x=D++[16] ∧
          (x=9 → exitCarry E.reverse 0=1) ∧
          bounded U ∧ U≠[] ∧ Q 7=8::U ∧
          exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
          Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
          exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ U=u::v::F ∧ l=(v+1)/10 ∧
          FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
          SecondAlignedCell x (exitCarry (v::F).reverse 0) v
            (exitCarry F.reverse 0) l ∧
          exitCarry F l=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] ∧
          l=1 ∧
          PhaseSevenTwelveOneJoint.SixFronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseSevenNextFronts.FourB12Fronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          u=13 ∧ v=12 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩ :=
    returning_phase10_twelve_one_phase7_four_fronts
      Q h R z hz hrow10 V B htrace
  have hpair : u=13 ∧ v=12 := by
    have hrows := hfour
    rcases hrows with ⟨hp,hb,hh⟩|hh|hh
    · rcases hh with ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩|
        ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩
      · have hactual11 : (Q 7).tail.headD 0=11 := by
          simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
        have hactual9 : (Q 7).tail.tail.headD 0=9 := by
          simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
        exact False.elim (returning_phase10_twelve_one_eleven_nine_rejected
          Q h R z hz hrow10 V B htrace hactual11 hactual9)
      · have hactual16 : (Q 7).tail.headD 0=16 := by
          simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
        exact False.elim (returning_phase10_twelve_one_neutral_rejected
          Q h R z hz hrow10 V B htrace hactual16)
    · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
      have hactual11 : (Q 7).tail.headD 0=11 := by
        simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
      have hactual12 : (Q 7).tail.tail.headD 0=12 := by
        simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
      exact False.elim (returning_phase10_twelve_one_eleven_twelve_rejected
        Q h R z hz hrow10 V B htrace hactual11 hactual12)
    · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
      exact ⟨hu,hv⟩
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hpair.1,hpair.2⟩

/-- The surviving pair is read from the same physical Q7. -/
theorem returning_phase10_twelve_one_phase7_thirteen_twelve
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    (Q 7).tail.headD 0=13 ∧ (Q 7).tail.tail.headD 0=12 := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hu,hv⟩ :=
    returning_phase10_twelve_one_phase7_unique_front Q h R z hz hrow10 V B htrace
  simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using And.intro hu hv

#print axioms returning_phase10_twelve_one_phase7_unique_front
#print axioms returning_phase10_twelve_one_phase7_thirteen_twelve
end UniformCapLeftTailDynamics
