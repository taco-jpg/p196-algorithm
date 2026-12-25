import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenFollowingCarry
import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenSevenNextCarry

/-! Join the existing early and late restrictions on the same original Q.
All 73 late predecessor fields remain, including the actual following carry.
The combined restrictions leave five correlated successor states. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
open PhaseFourteenHeadTwoThird PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveSixteenFiveRows

abbrev FiveRows (h c g k j : Nat) : Prop :=
  (h=3 ∧ c=0 ∧ g=7 ∧ k=0 ∧ j=11) ∨
  (h=3 ∧ c=1 ∧ g=8 ∧ k=0 ∧ j=12) ∨
  (h=7 ∧ c=1 ∧ g=16 ∧ k=1 ∧ j=11) ∨
  (h=8 ∧ c=0 ∧ g=17 ∧ k=1 ∧ j=12) ∨
  (h=8 ∧ c=1 ∧ g=18 ∧ k=1 ∧ j=13)

private theorem rows_of_nine (h c g k j : Nat)
    (hrows : ThirteenTwelveSixteenNextHead.NineNextRows h c g k j)
    (hnot2 : h≠2) (hnot9 : j≠9) (hseven : h=7 → c=1) :
    FiveRows h c g k j := by
  rcases hrows with hs|hs|hs|hs|hs|hs|hs|hs|hs
  all_goals rcases hs with ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all [FiveRows]

private theorem second_set (h c g k j : Nat) (hs : FiveRows h c g k j) :
    j=11 ∨ j=12 ∨ j=13 := by
  rcases hs with hh|hh|hh|hh|hh
  all_goals rcases hh with ⟨_,_,_,_,hj⟩
  all_goals omega

private theorem early_next_ne_two
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (h16 : F7.headD 0=16) : F7.tail.headD 0≠2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hhigh_refined⟩ :=
    returning_phase10_twelve_one_sixteen_high_without_five
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hfset⟩ := hhigh_refined h16
  intro htwo
  rcases hfset with h3|h6|h7|h8 <;> omega

private theorem early_seven_carry
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (h16 : F7.headD 0=16) (hseven : F7.tail.headD 0=7) :
    exitCarry F7.tail.tail.reverse 0=1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hnext_carry⟩ :=
    returning_phase10_twelve_one_sixteen_seven_next_carry
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  exact (hnext_carry h16 hseven).1

end ThirteenTwelveSixteenFiveRows

/-- Preserve the full late trace and retain five correlated F16 successor states. -/
theorem returning_phase10_twelve_one_sixteen_five_rows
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
          PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenFourthSet (F.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0)
            (exitCarry E.tail.reverse 0) (D.headD 0) ∧
          ThirteenTwelveLateReverseFronts.LateReverseFronts
            (D.headD 0) (exitCarry D.tail.reverse 1) ∧
          ThirteenTwelveLateHeadCorrelations.NineLateRows
            (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
            (T.headD 0) (exitCarry T.tail.reverse 1)
            ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
            ((Q 13).tail.tail.headD 0) ∧
          ThirteenTwelveLateHeadCorrelations.LateBSecond (D.headD 0) (B.tail.headD 0) ∧
          (F.headD 0=16 → F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧
            ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0) ∧
            ThirteenTwelveSixteenNextHead.NineNextRows
              (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
              (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
            (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1)) ∧
          (F.headD 0=16 → D.tail.headD 0≠9) ∧
          (F.headD 0=16 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
            exitCarry D.tail.tail.reverse 1=0) ∧
          (F.headD 0=16 →
            ThirteenTwelveSixteenFiveRows.FiveRows
              (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
              (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0)) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing⟩ :=
    returning_phase10_twelve_one_sixteen_following_carry
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hrow7' : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hfive : F.headD 0=16 →
      ThirteenTwelveSixteenFiveRows.FiveRows
        (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) := by
    intro h16
    have hnot2 := ThirteenTwelveSixteenFiveRows.early_next_ne_two
      Q h F hrow7' R z hz hrow10 V B htrace h16
    have hseven := ThirteenTwelveSixteenFiveRows.early_seven_carry
      Q h F hrow7' R z hz hrow10 V B htrace h16
    obtain ⟨_,_,_,_,hrows,_⟩ := hsixteen h16
    exact ThirteenTwelveSixteenFiveRows.rows_of_nine
      _ _ _ _ _ hrows hnot2 (hnotnine h16) hseven
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,hfive⟩

/-- The remaining fourth-cell states and following reverse inlet belong to the original Q. -/
theorem returning_phase10_twelve_one_sixteen_phase9_three_remaining
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    (Q 7).tail.tail.tail.headD 0=16 →
      ((Q 9).tail.tail.tail.headD 0=11 ∨
        (Q 9).tail.tail.tail.headD 0=12 ∨
        (Q 9).tail.tail.tail.headD 0=13) ∧
      (((Q 9).tail.tail.tail.headD 0=11 ∨
        (Q 9).tail.tail.tail.headD 0=13) →
          exitCarry (Q 9).tail.tail.tail.tail.reverse 1=0) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen,hnotnine,hfollowing,hfive⟩ :=
    returning_phase10_twelve_one_sixteen_five_rows
      Q h R z hz hrow10 V B htrace
  intro h16
  have hf16 : F.headD 0=16 := by
    simpa only [h7word,hUword,List.tail_cons] using h16
  have hDset := ThirteenTwelveSixteenFiveRows.second_set
    _ _ _ _ _ (hfive hf16)
  constructor
  · simpa only [hDid] using hDset
  · intro hcase
    have hDcase : D.tail.headD 0=11 ∨ D.tail.headD 0=13 := by
      simpa only [hDid] using hcase
    simpa only [hDid] using hfollowing hf16 hDcase

#print axioms returning_phase10_twelve_one_sixteen_five_rows
#print axioms returning_phase10_twelve_one_sixteen_phase9_three_remaining
end UniformCapLeftTailDynamics
