import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNextHead
import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateReverse

/-! The lower F-head11 branch retains its exact following words.
The complete neutral9 residual removes its reverse-zero next14 row;
the reverse-one next14 row and every original witness remain. Source-only. -/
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

namespace ThirteenTwelveElevenNeutralNext

private theorem selected_fourteen_rows (c g k d : Nat)
    (hrows : ThirteenTwelveElevenNextHead.NineNextRows 14 c g k d) :
    c=0 ∧ g=9 ∧ ((k=0 ∧ d=13) ∨ (k=1 ∧ d=14)) := by
  simp only [ThirteenTwelveElevenNextHead.NineNextRows] at hrows
  omega

/-- The modified leading output15 is only a device for applying the existing
raw neutral-residual theorem. Its tail L is the original same suffix, and the
original equation with leading13 and terminal16 is retained as an input. -/
private theorem neutral_zero_tail_impossible
    (N K L : List Nat) (hL : bounded L)
    (hNr : exitCarry N.reverse 0=0)
    (hKword : K=N152CarrySeparation.NeutralRunInverse.aligned N 1 0++[8])
    (hKr : exitCarry K.reverse 0=0)
    (hfull : phase8Residual (9::K) 0 4=(13::L)++[16])
    (hLr : exitCarry L.reverse 1=0) : False := by
  have hrev : exitCarry (9::K).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hKr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hraw4 := ffba_sixteen_next_phase8_cons K 9 0 4
  have hrest : phase8Residual K 0 9=L++[16] := by
    have ht := congrArg List.tail hfull
    simpa only [hraw4,hrev,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using ht
  have hraw6 := ffba_sixteen_next_phase8_cons K 9 0 6
  have hfull6 : phase8Residual (9::K) 0 6=(15::L)++[16] := by
    simpa only [hraw6,hrev,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append] using congrArg (fun W : List Nat => 15::W) hrest
  have hE14 : 9::K=N152CarrySeparation.NeutralRunInverse.aligned (14::N) 1 0++[8] := by
    simpa only [aligned_cons,hNr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,List.cons_append] using congrArg (fun W : List Nat => 9::W) hKword
  have hD15 : bounded (15::L) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      decide
    · exact hL x hx
  have hforced := ThirteenTwelveFourteenLateReverse.fourteen_phase8_reverse_carry
    (14::N) (9::K) (15::L) hD15 rfl hNr hKr hE14 hfull6
  have hLone : exitCarry L.reverse 1=1 := by
    simpa only [List.tail_cons] using hforced.2.2.2
  exact (by decide : (0:Nat)≠1) (hLr.symm.trans hLone)

/-- The actual next14 coefficient in the lower F11 arm has reverse outlet1
at the neutral E cell. All complete residual and terminal equations are supplied
by the same ElevenBranch; no additional nonempty premise is needed. -/
theorem eleven_next_fourteen_upper_port
    (F E D : List Nat)
    (hbranch : ThirteenTwelveElevenNextHead.ElevenBranch F E D)
    (hfollowing : (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
      exitCarry D.tail.tail.reverse 1=0)
    (h14 : F.tail.headD 0=14) :
    exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
      exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14 := by
  obtain ⟨hF1,hF2,hd10,hD1,hnext,hrows,hNf0,
    j,N,g,K,d,L,hFword,hEword,hDword,hN,hK,hL,hNne,
    hjr,hNf,hKword,hfull,hDr⟩ := hbranch
  have hj14 : j=14 := by
    simpa only [hFword,List.tail_cons,List.headD_cons] using h14
  subst j
  have hlocal : ThirteenTwelveElevenNextHead.NineNextRows 14
      (exitCarry N.reverse 0) g (exitCarry (g::K).reverse 0) d := by
    simpa only [hFword,hEword,hDword,List.tail_cons,List.headD_cons] using hrows
  obtain ⟨hNr,hg,hcase⟩ := selected_fourteen_rows _ _ _ _ hlocal
  subst g
  rcases hcase with ⟨hk0,hd13⟩|⟨hk1,hd14⟩
  · have hKbit : exitCarry K.reverse 0≤1 :=
      exit_bound K.reverse 0 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
    have hquot : (9+exitCarry K.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hk0
    have hKr : exitCarry K.reverse 0=0 := by omega
    have hK1 : K=N152CarrySeparation.NeutralRunInverse.aligned N 1 0++[8] := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hKword
    have hdcase : D.tail.headD 0=13 := by
      simpa only [hDword,List.tail_cons,List.headD_cons] using hd13
    have hLr : exitCarry L.reverse 1=0 := by
      simpa only [hDword,List.tail_cons] using hfollowing (Or.inr hdcase)
    have hfull13 : phase8Residual (9::K) 0 4=(13::L)++[16] := by
      simpa only [hd13] using hfull
    exact False.elim (neutral_zero_tail_impossible N K L hL hNr hK1 hKr hfull13 hLr)
  · refine ⟨?_,?_,?_,?_⟩
    · simpa only [hFword,List.tail_cons] using hNr
    · simp only [hEword,List.tail_cons,List.headD_cons]
    · simpa only [hEword,List.tail_cons] using hk1
    · simpa only [hDword,List.tail_cons,List.headD_cons] using hd14

end ThirteenTwelveElevenNeutralNext

/-- Retain the complete previous producer and the same original Q/B witnesses,
then append the conditional neutral-next restriction in the lower F11 arm. -/
theorem returning_phase10_twelve_one_eleven_neutral_next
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
           (F.headD 0=11 → ThirteenTwelveElevenNextHead.ElevenBranch F E D) ∧
           (F.headD 0=11 → (D.tail.headD 0=11 ∨ D.tail.headD 0=13) →
             exitCarry D.tail.tail.reverse 1=0) ∧
           (F.headD 0=11 → F.tail.headD 0=14 →
             exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
             exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing⟩ :=
    returning_phase10_twelve_one_eleven_next_head Q h R z hz hrow10 V B htrace
  have hneutralNext : F.headD 0=11 → F.tail.headD 0=14 →
      exitCarry F.tail.tail.reverse 0=0 ∧ E.tail.headD 0=9 ∧
      exitCarry E.tail.reverse 0=1 ∧ D.tail.headD 0=14 := by
    intro hF11 h14
    exact ThirteenTwelveElevenNeutralNext.eleven_next_fourteen_upper_port
      F E D (hbranch hF11) (hfollowing hF11) h14
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,
    hFset,hlinked,hlate,hcorrelation,hBsecond,hbranch,hfollowing,hneutralNext⟩

#print axioms ThirteenTwelveElevenNeutralNext.eleven_next_fourteen_upper_port
#print axioms returning_phase10_twelve_one_eleven_neutral_next
end UniformCapLeftTailDynamics
