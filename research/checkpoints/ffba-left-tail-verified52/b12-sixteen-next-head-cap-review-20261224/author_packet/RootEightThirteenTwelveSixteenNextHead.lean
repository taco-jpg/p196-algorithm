import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateHeadCorrelations
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThirteenTwelveFourthPullback

/-! The F-head16 arm has nine correlated next-cell states. Complete words,
the original terminal16, and all actual reverse ports remain explicit. -/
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

namespace ThirteenTwelveSixteenNextHead

macro "ffba_sixteen_next_phase8_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront
    `UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons))

abbrev NextHeadSet (h : Nat) : Prop :=
  h=2 ∨ h=3 ∨ h=6 ∨ h=7 ∨ h=8

abbrev NineNextRows (h c g k j : Nat) : Prop :=
  (h=2 ∧ c=0 ∧ g=5 ∧ k=0 ∧ j=9) ∨
  (h=2 ∧ c=1 ∧ g=6 ∧ k=0 ∧ j=10) ∨
  (h=3 ∧ c=0 ∧ g=7 ∧ k=0 ∧ j=11) ∨
  (h=3 ∧ c=1 ∧ g=8 ∧ k=0 ∧ j=12) ∨
  (h=6 ∧ c=1 ∧ g=14 ∧ k=1 ∧ j=9) ∨
  (h=7 ∧ c=0 ∧ g=15 ∧ k=1 ∧ j=10) ∨
  (h=7 ∧ c=1 ∧ g=16 ∧ k=1 ∧ j=11) ∨
  (h=8 ∧ c=0 ∧ g=17 ∧ k=1 ∧ j=12) ∨
  (h=8 ∧ c=1 ∧ g=18 ∧ k=1 ∧ j=13)

private theorem scalar_next_rows (h c g q k j : Nat)
    (hc : c≤1) (hq : q≤1) (hsmall : h+c<10)
    (hg : g=(h+1)%10+h+c) (hk : k=(g+q)/10)
    (hj : j=(g+1)%10+(13+k)%10) (hjlow : 9≤j) :
    NextHeadSet h ∧ NineNextRows h c g k j := by
  have hc01 : c=0 ∨ c=1 := by omega
  have hh : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨
      h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 := by omega
  rcases hc01 with rfl|rfl <;>
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,NextHeadSet,NineNextRows] at * <;>
    omega

/-- The complete phase8 residual links the identical next F cell to its
actual reverse carry, the next E cell, and the next D cell. -/
theorem sixteen_phase8_next_rows
    (F E D : List Nat) (hF : bounded F) (hE : bounded E) (hD : bounded D)
    (hF16 : F.headD 0=16) (hHne : F.tail≠[])
    (hHr : exitCarry F.tail.reverse 0=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hDr : exitCarry D.tail.reverse 1=1) :
    D.headD 0=10 ∧ D.tail≠[] ∧ NextHeadSet (F.tail.headD 0) ∧
      NineNextRows (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
      (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1) := by
  cases F with
  | nil => simp at hF16
  | cons f H =>
    have hf : f=16 := by simpa only [List.headD_cons] using hF16
    subst f
    have hHr0 : exitCarry H.reverse 0=0 := by
      simpa only [List.tail_cons] using hHr
    have hH : bounded H := by
      intro x hx
      exact hF x (List.mem_cons_of_mem 16 hx)
    let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]
    have hEword : E=13::G := by
      simpa only [aligned_cons,hHr0,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,List.cons_append,G] using hEfull
    have hG : bounded G := by
      intro x hx
      apply hE x
      rw [hEword]
      exact List.mem_cons_of_mem 13 hx
    have hGbit : exitCarry G.reverse 0≤1 :=
      exit_bound G.reverse 0 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hErev : exitCarry (13::G).reverse 0=1 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      omega
    have hraw := ffba_sixteen_next_phase8_cons G 13 0 6
    have hpeel : 10::phase8Residual G 1 13=D++[16] := by
      simpa only [hEword,hraw,hErev,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hfull
    cases D with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hpeel
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons d L =>
      have hd : d=10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hpeel
        simpa only [List.cons_append,List.headD_cons] using hh.symm
      subst d
      have hrest : phase8Residual G 1 13=L++[16] := by
        have ht := congrArg List.tail hpeel
        simpa only [List.cons_append,List.tail_cons] using ht
      have hL : bounded L := by
        intro x hx
        exact hD x (List.mem_cons_of_mem 10 hx)
      cases H with
      | nil => exact False.elim (hHne rfl)
      | cons h M =>
        have hM : bounded M := by
          intro x hx
          exact hH x (List.mem_cons_of_mem h hx)
        let c := exitCarry M.reverse 0
        have hc : c≤1 := exit_bound M.reverse 0 (by decide)
          (fun x hx => hM x (List.mem_reverse.mp hx))
        have hsmall : h+c<10 := by
          have hh : (h+c)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry,c] using hHr0
          omega
        let g := (h+1)%10+h+c
        let K := N152CarrySeparation.NeutralRunInverse.aligned M ((h+1)/10) 0++[8]
        have hGword : G=g::K := by
          dsimp only [G]
          simp only [aligned_cons,List.cons_append,Nat.mod_eq_of_lt hsmall,c,g,K,
            Nat.add_assoc]
        have hK : bounded K := by
          intro x hx
          apply hG x
          rw [hGword]
          exact List.mem_cons_of_mem g hx
        let q := exitCarry K.reverse 0
        have hq : q≤1 := exit_bound K.reverse 0 (by decide)
          (fun x hx => hK x (List.mem_reverse.mp hx))
        have hGrev : exitCarry G.reverse 0=(g+q)/10 := by
          simp only [hGword,List.reverse_cons,exit_append,exitCarry,q]
        have hsize : (phase8Residual G 1 13).length=G.length+1 := by
          simp [phase8Residual,List.length_zipWith,digits_length,Nat.add_comm]
        have hLne : L≠[] := by
          intro hnil
          have hh := congrArg List.length hrest
          rw [hsize,hnil,hGword] at hh
          simp only [List.nil_append,List.length_cons,List.length_nil] at hh
          omega
        cases L with
        | nil => exact False.elim (hLne rfl)
        | cons j N =>
          have hN : bounded N := by
            intro x hx
            exact hL x (List.mem_cons_of_mem j hx)
          let e := exitCarry N.reverse 1
          have he : e≤1 := exit_bound N.reverse 1 (by decide)
            (fun x hx => hN x (List.mem_reverse.mp hx))
          have hJrev : (j+e)/10=1 := by
            simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,e] using hDr
          have hjlow : 9≤j := by omega
          have hj : j=(g+1)%10+(13+exitCarry G.reverse 0)%10 := by
            have hh := congrArg (fun W : List Nat => W.headD 0) hrest
            simpa only [hGword,phase8Residual,digits,List.cons_append,
              List.zipWith_cons_cons,List.headD_cons] using hh.symm
          have hrows := scalar_next_rows h c g q (exitCarry G.reverse 0) j
            hc hq hsmall rfl hGrev hj hjlow
          have hnext : j=9 → e=1 := by omega
          refine ⟨rfl,hLne,?_,?_,?_⟩
          · simpa only [List.tail_cons,List.headD_cons] using hrows.1
          · simpa only [hEword,List.tail_cons,List.headD_cons,hGword,c] using hrows.2
          · simpa only [List.tail_cons,List.headD_cons,e] using hnext

end ThirteenTwelveSixteenNextHead

private theorem original_sixteen_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F : List Nat)
    (hrow7 : Q 7=8::13::12::F) (h16 : F.headD 0=16) :
    exitCarry F.tail.reverse 0=0 ∧ F.tail≠[] := by
  have hopen := returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7
  obtain ⟨oU,oa,oA,ob,oB,ov,oC,ou,oD,ox,oE,oq,oG,oy,oF,ohU,ohUne,oh7,ohUr,ohUf,oh8,oh8f,ohA,ohAne,
      oh6word,ohfront,ohmap6,ohfull6,oh6f,oh6r,ohmap5,oh5f,oh5r,ohB,ohBne,oh5word,ohfront5,ohBf,
      ohrest,ohC,ohCne,oh4word,ohfront4,ohmap4,ohfull4,oh4f,oh4r,ohmap3,oh3f,oh3r,ohD,ohDne,oh3word,
      ohfront3,ohDf,ohrest3,ohE,ohEne,oh2word,ohjoined,ohDr,ohmap2,ohfull2,oh2f,oh2r,ohG,ohGne,
      oh0word,ohq,ohF,ohFne,oh1word,ohjoined0,ohmap0,ohfull0,ohmap1,oh1f,oh1r,ohFr,ohFf,ohFalign,
      oh0f',oh0r',oh2r0,oh2f0,ohUword,ohF7,om,oG0,ot,oH,on,oK,op,oJ,ohG0,ohH,ohK,ohJ,ohKne,ohJne,
      ohF7ne,ohAword,ohBword,ohGword,ohHword,ohm6,ohn,ohfronts,ohsix,ohHf,ohJf,ohGimage,ohKimage,
      ohpeel12,ohnext,ohkin,ohGrev,ohQ6,ohQ5,ohF7f,ohFbound,ohFbound15⟩ := hopen
  have hs := PhaseSixThirteenTwelveFourthPullback.phase6_six_fifteen_sixteen_reverse_zero
    oK F on ohK ohF7 ohn ohnext h16
  obtain ⟨_,L,_,_,_,_,_,hr,hne⟩ := hs
  exact ⟨hr,hne⟩

theorem returning_phase10_twelve_one_sixteen_next_head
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
            (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1)) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond⟩ :=
    returning_phase10_twelve_one_late_head_correlations
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hrow7 : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hfixed : x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hfixed.1,hfixed.2] using hfull
  have hsixteen : F.headD 0=16 → F.tail≠[] ∧ D.headD 0=10 ∧ D.tail≠[] ∧
      ThirteenTwelveSixteenNextHead.NextHeadSet (F.tail.headD 0) ∧
      ThirteenTwelveSixteenNextHead.NineNextRows
        (F.tail.headD 0) (exitCarry F.tail.tail.reverse 0)
        (E.tail.headD 0) (exitCarry E.tail.reverse 0) (D.tail.headD 0) ∧
      (D.tail.headD 0=9 → exitCarry D.tail.tail.reverse 1=1) := by
    intro hf16
    obtain ⟨hHr,hHne⟩ := original_sixteen_boundary Q h F hrow7 hf16
    have hd10 : D.headD 0=10 := by
      have hrows := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
      omega
    have hDtr : exitCarry D.tail.reverse 1=1 := by
      have hrows := hlate
      simp only [ThirteenTwelveLateReverseFronts.LateReverseFronts] at hrows
      omega
    have hnew := ThirteenTwelveSixteenNextHead.sixteen_phase8_next_rows
      F E D hF hE hD hf16 hHne hHr hEfull1 hfull6 hDtr
    exact ⟨hHne,hnew⟩
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hsixteen⟩

#print axioms ThirteenTwelveSixteenNextHead.sixteen_phase8_next_rows
#print axioms returning_phase10_twelve_one_sixteen_next_head
end UniformCapLeftTailDynamics
