import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwoSevenJoint
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwelveOneJoint
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNextHeadBounds

/-! Join the same physical second/third coefficients with the earlier
complete-front classifications. All earlier words and ports are retained. -/
namespace UniformCapLeftTailDynamics.PhaseSevenNextFronts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ThreeB10Fronts (b x e s d : Nat) : Prop :=
  (b=4 ∧ x=1 ∧ e=0 ∧ s=10 ∧ d=0) ∨
  (b=4 ∧ x=10 ∧ e=1 ∧ s=14 ∧ d=1) ∨
  (b=9 ∧ x=6 ∧ e=0 ∧ s=12 ∧ d=1)

abbrev FourB12Fronts (p b a x k e u v c d l : Nat) : Prop :=
  (p=11 ∧ b=3 ∧
    ((a=3 ∧ x=0 ∧ k=0 ∧ e=0 ∧ u=11 ∧ v=9 ∧ c=1 ∧ d=1 ∧ l=1) ∨
     (a=12 ∧ x=9 ∧ k=1 ∧ e=1 ∧ u=16 ∧ v=9 ∧ c=0 ∧ d=0 ∧ l=1))) ∨
  (p=11 ∧ b=8 ∧ a=3 ∧ u=11 ∧ c=1 ∧ l=1 ∧
    x=5 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=0) ∨
  (p=15 ∧ b=13 ∧ a=7 ∧ u=13 ∧ c=1 ∧ l=1 ∧
    x=6 ∧ k=0 ∧ e=0 ∧ v=12 ∧ d=1)

theorem three_b10_from_four
    (b x e s d : Nat) (h : PhaseSevenTwoSevenJoint.FourFronts b x e s d)
    (hs : s≤14) : ThreeB10Fronts b x e s d := by
  rcases h with h10|h14|h12|h17
  · exact Or.inl h10
  · exact Or.inr (Or.inl h14)
  · exact Or.inr (Or.inr h12)
  · have hs17 : s=17 := h17.2.2.2.1
    have hbad : (17:Nat)≤14 := by simpa only [hs17] using hs
    exact False.elim ((by decide : ¬ ((17:Nat)≤14)) hbad)

theorem four_b12_from_six
    (p b a x k e u v c d l : Nat)
    (h : PhaseSevenTwelveOneJoint.SixFronts p b a x k e u v c d l)
    (h11 : u=11 → v≤14) (h13 : u=13 → v≤16) :
    FourB12Fronts p b a x k e u v c d l := by
  rcases h with h3|h8|h15
  · exact Or.inl h3
  · rcases h8 with ⟨hp,hb,ha,hu,hc,hl,hcase⟩
    rcases hcase with h5|h14
    · rcases h5 with ⟨hx,hk,he,hv,hd⟩
      exact Or.inr (Or.inl ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩)
    · have hv16 : v=16 := h14.2.2.2.1
      have hbad : (16:Nat)≤14 := by simpa only [hv16] using h11 hu
      exact False.elim ((by decide : ¬ ((16:Nat)≤14)) hbad)
  · rcases h15 with ⟨hp,hb,ha,hu,hc,hl,hcase⟩
    rcases hcase with h6|h15
    · rcases h6 with ⟨hx,hk,he,hv,hd⟩
      exact Or.inr (Or.inr ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩)
    · have hv17 : v=17 := h15.2.2.2.1
      have hbad : (17:Nat)≤16 := by simpa only [hv17] using h13 hu
      exact False.elim ((by decide : ¬ ((17:Nat)≤16)) hbad)

#print axioms three_b10_from_four
#print axioms four_b12_from_six
end UniformCapLeftTailDynamics.PhaseSevenNextFronts

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
open PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem returning_phase10_two_seven_phase7_three_fronts
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R A T : List Nat) (z : Nat)
    (hrow10 : Q 10=R++[z,14])
    (htrace : PhaseTenTwoSevenCompleteSourceTrace Q R z A T) :
    PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
      ∃ b D a x E U r s F, bounded D ∧ D≠[] ∧ Q 9=11::b::D ∧
        (b=4 ∨ b=9) ∧ exitCarry D.reverse 1=0 ∧
        exitCarry D ((b+1)/10)=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1 ∧
        bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧ (a=3 ∨ a=12) ∧
        PhaseTenTwoSevenSource.Phase8TwoSevenFront b x (exitCarry (x::E).reverse 0) ∧
        (x+(a+1)/10)/10=x/10 ∧
        PhaseTenTwoSevenSource.phase8Residual E x=D++[16] ∧
        Q 7=8::U ∧ bounded U ∧ U≠[] ∧ exitCarry U.reverse 0=1 ∧
        exitCarry U 0=0 ∧
        Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
        exitCarry (Q 8) 1=0 ∧ U=r::s::F ∧ bounded F ∧ F≠[] ∧
        ((a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1) ∨
         (a=12 ∧ r=16 ∧ exitCarry (s::F).reverse 0=0)) ∧
        PhaseTenTwoSevenSource.Phase7SecondSource x s (exitCarry F.reverse 0)
          (exitCarry (s::F).reverse 0) ∧
        (s+1)/10=exitCarry (s::F).reverse 0 ∧
        exitCarry F (exitCarry (s::F).reverse 0)=0 ∧
        E=N152CarrySeparation.NeutralRunInverse.aligned F
          (exitCarry (s::F).reverse 0) 0++[8] ∧
        a=3 ∧ r=11 ∧ exitCarry (s::F).reverse 0=1 ∧
        PhaseSevenTwoSevenJoint.FourFronts b x
          (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) ∧
        s≤14 ∧ PhaseSevenNextFronts.ThreeB10Fronts b x
          (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) := by
  obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
      hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
      h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint⟩ :=
    returning_phase10_two_seven_phase7_four_fronts Q h R A T z hrow10 htrace
  have hhead11 : (Q 7).tail.headD 0=11 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hr11
  have hs14 : s≤14 := by
    have hb := returning_phase7_second_eleven_third_le_fourteen Q h hhead11
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hb
  have hthree := PhaseSevenNextFronts.three_b10_from_four
    b x (exitCarry (x::E).reverse 0) s (exitCarry F.reverse 0) hjoint hs14
  exact ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
    hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
    h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
    hs14,hthree⟩

theorem returning_phase10_twelve_one_phase7_four_fronts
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
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint⟩ :=
    returning_phase10_twelve_one_phase7_six_fronts Q h R z hz hrow10 V B htrace
  have hbound11 : u=11 → v≤14 := by
    intro hu
    have hh : (Q 7).tail.headD 0=11 := by
      simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
    have hb := returning_phase7_second_eleven_third_le_fourteen Q h hh
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hb
  have hbound13 : u=13 → v≤16 := by
    intro hu
    have hh : (Q 7).tail.headD 0=13 := by
      simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
    have hb := returning_phase7_second_thirteen_third_le_sixteen Q h hh
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hb
  have hfour := PhaseSevenNextFronts.four_b12_from_six
    p b a x k (exitCarry (x::E).reverse 0) u v
    (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l
    hjoint hbound11 hbound13
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩


abbrev PhaseSevenSixHeadPairs (u v : Nat) : Prop :=
  (u=11 ∧ (v=9 ∨ v=10 ∨ v=12 ∨ v=14)) ∨
  (u=13 ∧ v=12) ∨ (u=16 ∧ v=9)

/-- The earlier two-branch producer selects B only once.
Both physical branches now restrict the same actual Q7 head pair. -/
theorem returning_phase10_phase7_six_head_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      PhaseSevenSixHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,htrace,hsource⟩ :=
    returning_phase10_two_early_branch_complete_sources Q h R z hz hrow10
  refine ⟨B,htrace,hsource,?_⟩
  have hbranch := htrace
  rcases hbranch with ⟨_,_,_,_,_,_,_,_,_,hbranch⟩
  rcases hbranch with ⟨hB10,_,_⟩|hB12
  · obtain ⟨A,T,hsub⟩ := hsource hB10
    obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
        hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
        h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
        hs14,hthree⟩ :=
      returning_phase10_two_seven_phase7_three_fronts Q h R A T z hrow10 hsub
    have hpair : PhaseSevenSixHeadPairs r s := by
      rcases hthree with h10|h14|h12
      · exact Or.inl ⟨hr11,Or.inr (Or.inl h10.2.2.2.1)⟩
      · exact Or.inl ⟨hr11,Or.inr (Or.inr (Or.inr h14.2.2.2.1))⟩
      · exact Or.inl ⟨hr11,Or.inr (Or.inr (Or.inl h12.2.2.2.1))⟩
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hpair
  · obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
        hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
        p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
        hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
        hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩ :=
      returning_phase10_twelve_one_phase7_four_fronts Q h R z hz hrow10 V B hB12
    have hpair : PhaseSevenSixHeadPairs u v := by
      rcases hfour with h3|h8|h15
      · rcases h3 with ⟨_,_,hcase⟩
        rcases hcase with h11|h16
        · rcases h11 with ⟨_,_,_,_,hu,hv,_,_,_⟩
          exact Or.inl ⟨hu,Or.inl hv⟩
        · rcases h16 with ⟨_,_,_,_,hu,hv,_,_,_⟩
          exact Or.inr (Or.inr ⟨hu,hv⟩)
      · rcases h8 with ⟨_,_,_,hu,_,_,_,_,_,hv,_⟩
        exact Or.inl ⟨hu,Or.inr (Or.inr (Or.inl hv))⟩
      · rcases h15 with ⟨_,_,_,hu,_,_,_,_,_,hv,_⟩
        exact Or.inr (Or.inl ⟨hu,hv⟩)
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hpair

#print axioms returning_phase10_phase7_six_head_pairs
#print axioms returning_phase10_two_seven_phase7_three_fronts
#print axioms returning_phase10_twelve_one_phase7_four_fronts
end UniformCapLeftTailDynamics
