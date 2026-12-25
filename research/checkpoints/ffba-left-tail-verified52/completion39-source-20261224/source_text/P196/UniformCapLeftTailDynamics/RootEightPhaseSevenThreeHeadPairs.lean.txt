import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFiveHeadPairs
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneElevenNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFourteenReverse

/-! Retain the original phase10 branch witness and all preceding producer
relations while excluding B12 third9 and B10 third14 on that same trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseSevenThreeHeadPairs (u v : Nat) : Prop :=
  (u=11 ∧ (v=10 ∨ v=12)) ∨ (u=13 ∧ v=12)

/-- The existing five-pair producer selects B once. Each exclusion receives
that original branch trace and its existing A/T or V/B witnesses. The full
old public result remains before the sharper three-pair consequence. -/
theorem returning_phase10_phase7_three_head_pairs
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := PhaseTwelvePrefix.phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned
        (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T) ∧
      PhaseSevenSixHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) ∧
      PhaseSevenFiveHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) ∧
      (Q 7).tail.headD 0≤13 ∧
      PhaseSevenThreeHeadPairs ((Q 7).tail.headD 0) ((Q 7).tail.tail.headD 0) := by
  let V := PhaseTwelvePrefix.phase12Prefix
    (N152CarrySeparation.NeutralRunInverse.aligned
      (PhaseTenFourteenPrefix.phase10Prefix R z) 1 1)
  obtain ⟨B,htrace,hsource,hsix,hfive,hbound⟩ :=
    returning_phase10_phase7_five_head_pairs Q h R z hz hrow10
  refine ⟨B,htrace,hsource,hsix,hfive,hbound,?_⟩
  have hbranch := htrace
  rcases hbranch with ⟨_,_,_,_,_,_,_,_,_,hbranch⟩
  rcases hbranch with ⟨hB10,_,_⟩|hB12
  · obtain ⟨A,T,hsub⟩ := hsource hB10
    obtain ⟨hold,b,D,a,x,E,U,r,s,F,hD,hDne,h9word,hb,hDr,hDf,hAimage,
        hE,hEne,h8word,ha,hfront,hq8,hresidual,h7word,hU,hUne,hUr,hUf,h8image,
        h8f,hUword,hF,hFne,hfirst,hsecond,hq,hFf,hEimage,ha3,hr11,hc1,hjoint,
        hs14,hthree⟩ :=
      returning_phase10_two_seven_phase7_three_fronts Q h R A T z hrow10 hsub
    have hpair : PhaseSevenThreeHeadPairs r s := by
      rcases hthree with ⟨hb,hx,he,hs,hd⟩|⟨hb,hx,he,hs,hd⟩|⟨hb,hx,he,hs,hd⟩
      · exact Or.inl ⟨hr11,Or.inl hs⟩
      · have h14 : (Q 7).tail.tail.headD 0=14 := by
          simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
        exact False.elim (returning_phase10_two_seven_phase7_third_ne_fourteen
          Q h R A T z hrow10 hsub h14)
      · exact Or.inl ⟨hr11,Or.inr hs⟩
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hpair
  · obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
        hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
        p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
        hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
        hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour⟩ :=
      returning_phase10_twelve_one_phase7_four_fronts Q h R z hz hrow10 V B hB12
    have hpair : PhaseSevenThreeHeadPairs u v := by
      rcases hfour with ⟨hp,hb,hh⟩|hh|hh
      · rcases hh with ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩|
          ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩
        · have hactual11 : (Q 7).tail.headD 0=11 := by
            simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
          have hactual9 : (Q 7).tail.tail.headD 0=9 := by
            simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
          exact False.elim (returning_phase10_twelve_one_eleven_nine_rejected
            Q h R z hz hrow10 V B hB12 hactual11 hactual9)
        · have hactual16 : (Q 7).tail.headD 0=16 := by
            simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hu
          have hbad : (16 : Nat)≤13 := by
            simpa only [hactual16] using hbound
          exact False.elim ((by decide : ¬(16 : Nat)≤13) hbad)
      · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
        exact Or.inl ⟨hu,Or.inr hv⟩
      · rcases hh with ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩
        exact Or.inr ⟨hu,hv⟩
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hpair

#print axioms returning_phase10_phase7_three_head_pairs
end UniformCapLeftTailDynamics
