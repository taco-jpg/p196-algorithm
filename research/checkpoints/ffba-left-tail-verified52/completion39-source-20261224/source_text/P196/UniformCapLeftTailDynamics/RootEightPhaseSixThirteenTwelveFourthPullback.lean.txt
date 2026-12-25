import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourthHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFourteenReverse

/-! The same complete opening residual removes the sixteen/one late row.
The original terminal4 and both physical word traces remain explicit. -/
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

namespace PhaseSixThirteenTwelveFourthPullback
open PhaseSixSevenComplete

abbrev SixLinkedFronts (f c e k d : Nat) : Prop :=
  (f=11 ∧ c=1 ∧ e=4 ∧ d=10) ∨
  (f=12 ∧ c=0 ∧ e=5 ∧ d=11) ∨
  (f=12 ∧ c=1 ∧ e=6 ∧ d=12) ∨
  (f=13 ∧ c=0 ∧ e=7 ∧ d=13) ∨
  (f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15) ∨
  (f=16 ∧ c=0 ∧ e=13 ∧ d=10)

abbrev SixteenResidual (K F : List Nat) (n : Nat) : Prop :=
  n=6 ∧ ∃ L, bounded L ∧ L≠[] ∧ K=9::L ∧
    exitCarry L.reverse 0=1 ∧
    phase6Residual L 9=F.tail++[4] ∧
    exitCarry F.tail.reverse 0=0 ∧ F.tail≠[]

/-- The complete source has pad6, head9 and genuine reverse-tail carry1.
The complete residual fixes the target tail's reverse carry to0. -/
theorem phase6_six_fifteen_sixteen_reverse_zero
    (K F : List Nat) (n : Nat) (hK : bounded K) (hF : bounded F)
    (hn : n=6 ∨ n=15)
    (hmap : phase6Residual K n=F++[4]) (hhead : F.headD 0=16) :
    SixteenResidual K F n := by
  have hFword : ∃ H, F=16::H := by
    cases F with
    | nil => simp at hhead
    | cons f H =>
      have hf : f=16 := by simpa only [List.headD_cons] using hhead
      subst f
      exact ⟨H,rfl⟩
  rcases hFword with ⟨H,rfl⟩
  have hH : bounded H := by
    intro x hx
    exact hF x (List.mem_cons_of_mem 16 hx)
  cases K with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hmap
    rcases hn with rfl|rfl <;>
      simp [phase6Residual,digits,exitCarry] at hh
  | cons r L =>
    have hr : r≤18 := hK r List.mem_cons_self
    have hL : bounded L := by
      intro x hx
      exact hK x (List.mem_cons_of_mem r hx)
    let c := exitCarry L.reverse 0
    have hc : c≤1 := exit_bound L.reverse 0 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    have hq : (r+c)/10≤1 := by omega
    have hrev : exitCarry (r::L).reverse 0=(r+c)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,c]
    have hcell : (r+n/10)%10+(n+(r+c)/10)%10=16 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [phase6Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,hrev] using hh
    rcases hn with rfl|rfl
    · have hpad : (6+(r+c)/10)%10=6+(r+c)/10 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hcell
      have hmod9 : r%10=9 := by
        have hmod := Nat.mod_lt r (by decide : 0<10)
        omega
      have hr9 : r=9 := by
        by_cases hrlt : r<10
        · simpa only [Nat.mod_eq_of_lt hrlt] using hmod9
        · have hmod : r%10=r-10 := by omega
          rw [hmod] at hmod9
          omega
      have hc1 : c=1 := by
        rw [hr9] at hcell
        simp only [Nat.reduceMod,Nat.reduceAdd] at hcell
        omega
      subst r
      have hLr : exitCarry L.reverse 0=1 := hc1
      have hLne : L≠[] := by
        intro hnil
        simp [hnil,exitCarry] at hLr
      have htail : phase6Residual L 9=H++[4] := by
        have he := congrArg List.tail hmap
        simpa only [ffba_next_head_residual_cons L 9 6 (by decide),
          List.cons_append,List.tail_cons] using he
      have hW : bounded (phase6Residual L 9) := by
        intro x hx
        rw [htail] at hx
        rcases List.mem_append.mp hx with hleft|hright
        · exact hH x hleft
        · have hx4 : x=4 := by simpa only [List.mem_singleton] using hright
          omega
      have hz := PhaseSevenFourteenReverse.phase6_nine_complete_reverse_zero
        L hL hLr hW
      rw [htail,List.reverse_append,exit_append] at hz
      change exitCarry H.reverse 0=0 at hz
      have hlength : L.length=H.length := by
        have he := congrArg List.length htail
        simpa [phase6Residual,digits_length] using he
      have hHne : H≠[] := by
        intro hnil
        have hzero : L.length=0 := by
          simpa only [hnil,List.length_nil] using hlength
        exact hLne (List.length_eq_zero_iff.mp hzero)
      exact ⟨rfl,L,hL,hLne,rfl,hLr,htail,hz,hHne⟩
    · have hpad : (15+(r+c)/10)%10=5+(r+c)/10 := by omega
      simp only [Nat.reduceDiv,hpad] at hcell
      have hmod := Nat.mod_lt (r+1) (by decide : 0<10)
      omega

/-- Keep the actual tail carry in the seven-row late producer. The
complete opening residual eliminates its sixteen/one row. -/
theorem phase6_opening_late_six_rows
    (K F : List Nat) (n e k d : Nat) (hK : bounded K) (hF : bounded F)
    (hn : n=6 ∨ n=15) (hmap : phase6Residual K n=F++[4])
    (hSeven : ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)
      (exitCarry F.tail.reverse 0) e k d) :
    SixLinkedFronts (F.headD 0) (exitCarry F.tail.reverse 0) e k d ∧
      (F.headD 0=16 → SixteenResidual K F n) := by
  have hspecial : F.headD 0=16 → SixteenResidual K F n :=
    fun h16 => phase6_six_fifteen_sixteen_reverse_zero K F n hK hF hn hmap h16
  refine ⟨?_,hspecial⟩
  rcases hSeven with h1|h2|h3|h4|h5|h6|h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  · obtain ⟨_,L,_,_,_,_,_,hz,_⟩ := hspecial h7.1
    exact False.elim ((by decide : (0:Nat)≠1) (hz.symm.trans h7.2.1))

/-- The complete opening producer, with the same physical tail F7. -/
abbrev CompleteOpening (Q : Nat → List Nat) (F7 : List Nat) : Prop :=
    ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 ∧
      U=13::12::F7 ∧ bounded F7 ∧
      ∃ m G0 t H n K p J,
        bounded G0 ∧ bounded H ∧ bounded K ∧ bounded J ∧
        K≠[] ∧ J≠[] ∧ F7≠[] ∧
        A=m::G0 ∧ B=t::H ∧ G0=n::K ∧ H=p::J ∧
        (m=6 ∨ m=15) ∧ (n=6 ∨ n=15) ∧
        PhaseFiveSevenNonneutralFront.EightFronts
          a b 6 m t (exitCarry H.reverse 1) ∧
        OpeningThirteenTwelve.SixFronts a b m n t p (exitCarry J.reverse 1) ∧
        exitCarry H (t/10)=1 ∧ exitCarry J ((p+t/10)/10)=1 ∧
        G0=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] ∧
        PhaseSixSevenComplete.phase6Residual K n=F7++[4] ∧
        (n+m/10)/10=n/10 ∧
        exitCarry G0.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
        Q 6=a::m::n::K ∧ Q 5=b::t::p::J ∧
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15)

end PhaseSixThirteenTwelveFourthPullback

open PhaseSixThirteenTwelveFourthPullback

/-- Both complete physical producers retain the same F and B witnesses.
The new source prefix K is identified with the actual phase6 suffix. -/
theorem returning_phase10_twelve_one_phase6_fourth_pullback
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=13)
    (hv : (Q 7).tail.tail.headD 0=12) :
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
          CompleteOpening Q F ∧
          ∃ n K, bounded K ∧ K≠[] ∧ (n=6 ∨ n=15) ∧
            K=(Q 6).tail.tail.tail ∧ (Q 6).tail.tail.headD 0=n ∧
            PhaseSixSevenComplete.phase6Residual K n=F++[4] ∧
            SixLinkedFronts (F.headD 0) (exitCarry F.tail.reverse 0)
              (E.headD 0) (exitCarry E.tail.reverse 0) (D.headD 0) ∧
            (F.headD 0=16 → SixteenResidual K F n) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,
      hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,
      hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,
      hset,hFourthSet,hSeven⟩ :=
    returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads
      Q h R z hz hrow10 V B htrace hs hv
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hrow7' : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hopen : CompleteOpening Q F :=
    returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7'
  have hopenCopy := hopen
  obtain ⟨oU,oa,oA,ob,oB,ov,oC,ou,oD,ox,oE,oq,oG,oy,oF,ohU,ohUne,oh7,ohUr,ohUf,oh8,oh8f,ohA,ohAne,
      oh6word,ohfront,ohmap6,ohfull6,oh6f,oh6r,ohmap5,oh5f,oh5r,ohB,ohBne,oh5word,ohfront5,ohBf,
      ohrest,ohC,ohCne,oh4word,ohfront4,ohmap4,ohfull4,oh4f,oh4r,ohmap3,oh3f,oh3r,ohD,ohDne,oh3word,
      ohfront3,ohDf,ohrest3,ohE,ohEne,oh2word,ohjoined,ohDr,ohmap2,ohfull2,oh2f,oh2r,ohG,ohGne,
      oh0word,ohq,ohF,ohFne,oh1word,ohjoined0,ohmap0,ohfull0,ohmap1,oh1f,oh1r,ohFr,ohFf,ohFalign,
      oh0f',oh0r',oh2r0,oh2f0,ohUword,ohF7,om,oG0,ot,oH,on,oK,op,oJ,ohG0,ohH,ohK,ohJ,ohKne,ohJne,
      ohF7ne,ohAword,ohBword,ohGword,ohHword,ohm6,ohn,ohfronts,ohsix,ohHf,ohJf,ohGimage,ohKimage,
      ohpeel12,ohnext,ohkin,ohGrev,ohQ6,ohQ5,ohF7f,ohFbound,ohFbound15⟩ := hopenCopy
  have hjoined := phase6_opening_late_six_rows oK F on
    (E.headD 0) (exitCarry E.tail.reverse 0) (D.headD 0)
    ohK hF ohn ohnext hSeven
  have hKsame : oK=(Q 6).tail.tail.tail := by
    simp only [ohQ6,List.tail_cons]
  have hnsame : (Q 6).tail.tail.headD 0=on := by
    simp only [ohQ6,List.tail_cons,List.headD_cons]
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,
    hDne,hDid,hfront9,p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,hU,
    hUne,h7word,hUr,hUf,h8fromU,h8f,hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,
    hset,hFourthSet,hSeven,hopen,on,oK,ohK,ohKne,ohn,hKsame,hnsame,ohnext,hjoined.1,hjoined.2⟩

#print axioms PhaseSixThirteenTwelveFourthPullback.phase6_six_fifteen_sixteen_reverse_zero
#print axioms PhaseSixThirteenTwelveFourthPullback.phase6_opening_late_six_rows
#print axioms returning_phase10_twelve_one_phase6_fourth_pullback

end UniformCapLeftTailDynamics
