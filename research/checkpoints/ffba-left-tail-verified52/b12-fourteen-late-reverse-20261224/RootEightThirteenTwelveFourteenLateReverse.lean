import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateHeadCorrelations
import P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront

/-! The full neutral9 phase8 residual forces the next actual reverse carry
in the F-head14 arm. This removes one late row without excluding F-head14. -/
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

namespace ThirteenTwelveFourteenLateReverse

macro "ffba_fourteen_late_phase8_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightNeutralSixteenEarlierFront
    `UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons))

private theorem aligned_one_zero_positive_head
    (H : List Nat) (hHr : exitCarry H.reverse 0=0) :
    1≤(N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]).headD 0 := by
  cases H with
  | nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
  | cons f K =>
    have hout : (f+exitCarry K.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hHr
    have hsmall : f+exitCarry K.reverse 0<10 := by omega
    simp only [aligned_cons,List.cons_append,List.headD_cons]
    rw [Nat.mod_eq_of_lt hsmall]
    by_cases hf9 : f=9
    · subst f
      simp only [Nat.reduceAdd,Nat.reduceMod]
      omega
    · have hfirst : f+1<10 := by omega
      rw [Nat.mod_eq_of_lt hfirst]
      omega

/-- Complete terminal16 equality makes the next actual D cell at least10;
its actual reverse scan therefore exits1. The neutral9 low inlet is0 here. -/
theorem fourteen_phase8_reverse_carry
    (F E D : List Nat) (hD : bounded D)
    (hF14 : F.headD 0=14)
    (hFr : exitCarry F.tail.reverse 0=0)
    (hEr : exitCarry E.tail.reverse 0=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16]) :
    D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
      exitCarry D.tail.reverse 1=1 := by
  cases F with
  | nil => simp at hF14
  | cons f H =>
    have hf : f=14 := by simpa only [List.headD_cons] using hF14
    subst f
    have hHr : exitCarry H.reverse 0=0 := by
      simpa only [List.tail_cons] using hFr
    let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]
    have hEword : E=9::G := by
      simpa only [aligned_cons,hHr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,List.cons_append,G] using hEfull
    have hGr : exitCarry G.reverse 0=0 := by
      simpa only [hEword,List.tail_cons] using hEr
    have hGlow : 1≤G.headD 0 := aligned_one_zero_positive_head H hHr
    have hErev : exitCarry (9::G).reverse 0=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hGr,
        Nat.reduceAdd,Nat.reduceDiv]
    have hraw := ffba_fourteen_late_phase8_cons G 9 0 6
    have hpeel : 15::phase8Residual G 0 9=D++[16] := by
      simpa only [hEword,hraw,hErev,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hfull
    cases D with
    | nil =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hpeel
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons d L =>
      have hd : d=15 := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hpeel
        simpa only [List.cons_append,List.headD_cons] using hh.symm
      subst d
      have hrest : phase8Residual G 0 9=L++[16] := by
        have ht := congrArg List.tail hpeel
        simpa only [List.cons_append,List.tail_cons] using ht
      have hL : bounded L := by
        intro x hx
        exact hD x (List.mem_cons_of_mem 15 hx)
      cases hGword : G with
      | nil =>
        simp only [hGword,List.headD_nil] at hGlow
        omega
      | cons g K =>
        have hg1 : 1≤g := by
          simpa only [hGword,List.headD_cons] using hGlow
        have hGrev : exitCarry (g::K).reverse 0=0 := by
          simpa only [hGword] using hGr
        have hq : (g+exitCarry K.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hGrev
        have hglt : g<10 := by omega
        have hsize : (phase8Residual G 0 9).length=G.length+1 := by
          simp [phase8Residual,List.length_zipWith,digits_length,Nat.add_comm]
        have hLne : L≠[] := by
          intro hnil
          have hlen := congrArg List.length hrest
          rw [hsize,hnil,hGword] at hlen
          simp only [List.nil_append,List.length_cons,List.length_nil] at hlen
          omega
        cases L with
        | nil => exact False.elim (hLne rfl)
        | cons j M =>
          have hj : j=g+9 := by
            have hh := congrArg (fun W : List Nat => W.headD 0) hrest
            simpa only [hGword,phase8Residual,digits,List.cons_append,
              List.zipWith_cons_cons,List.headD_cons,hGrev,Nat.add_zero,
              Nat.reduceMod,Nat.mod_eq_of_lt hglt] using hh.symm
          have hjlow : 10≤j := by omega
          have hbit : exitCarry (j::M).reverse 1≤1 :=
            exit_bound (j::M).reverse 1 (by decide)
              (fun x hx => hL x (List.mem_reverse.mp hx))
          have hrev : exitCarry (j::M).reverse 1=1 := by
            simp only [List.reverse_cons,exit_append,exitCarry] at hbit ⊢
            omega
          exact ⟨rfl,hLne,hjlow,hrev⟩

abbrev TwoFourteenRows (n w q b : Nat) : Prop :=
  (n=0 ∧ w=3 ∧ q=7 ∧ b=14) ∨
  (n=1 ∧ w=4 ∧ q=8 ∧ b=15)

/-- The actual carry1 removes the d15/c0 row and preserves the linked original B cell. -/
theorem nine_rows_fourteen_state
    (d c a t n w q c13 r c14 b : Nat)
    (hd : d=15) (hc : c=1)
    (hrows : ThirteenTwelveLateHeadCorrelations.NineLateRows d c a t n w q)
    (hstate : HeadTwoFourThirdState q c13 r c14 b) :
    a=12 ∧ t=11 ∧ TwoFourteenRows n w q b := by
  simp only [ThirteenTwelveLateHeadCorrelations.NineLateRows,
    HeadTwoFourThirdState,TwoFourteenRows] at *
  omega

end ThirteenTwelveFourteenLateReverse


/-- Retain all70 earlier fields and refine the same F-head14 arm. -/
theorem returning_phase10_twelve_one_fourteen_late_reverse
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
          (F.headD 0=14 →
            D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
            exitCarry D.tail.reverse 1=1 ∧ A.headD 0=12 ∧ T.headD 0=11 ∧
            ThirteenTwelveFourteenLateReverse.TwoFourteenRows
              (exitCarry T.tail.reverse 1)
              ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
              ((Q 13).tail.tail.headD 0) (B.tail.headD 0)) := by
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
  have hfixed : x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hfixed.1,hfixed.2] using hfull
  have hfourteen : F.headD 0=14 →
      D.headD 0=15 ∧ D.tail≠[] ∧ 10≤D.tail.headD 0 ∧
      exitCarry D.tail.reverse 1=1 ∧ A.headD 0=12 ∧ T.headD 0=11 ∧
      ThirteenTwelveFourteenLateReverse.TwoFourteenRows
        (exitCarry T.tail.reverse 1)
        ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
        ((Q 13).tail.tail.headD 0) (B.tail.headD 0) := by
    intro hf14
    have hboundary : exitCarry F.tail.reverse 0=0 ∧ exitCarry E.tail.reverse 0=0 := by
      have hrows := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hrows
      omega
    obtain ⟨hd15,hDtail,hDlow,hDr1⟩ :=
      ThirteenTwelveFourteenLateReverse.fourteen_phase8_reverse_carry
        F E D hD hf14 hboundary.1 hboundary.2 hEfull1 hfull6
    have hnewRows := ThirteenTwelveFourteenLateReverse.nine_rows_fourteen_state
      (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
      (T.headD 0) (exitCarry T.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
      ((Q 13).tail.tail.headD 0) (exitCarry (Q 13).tail.tail.tail.reverse 0)
      ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
      (B.tail.headD 0) hd15 hDr1 hcorrelation hstates
    exact ⟨hd15,hDtail,hDlow,hDr1,hnewRows.1,hnewRows.2.1,hnewRows.2.2⟩
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen⟩

#print axioms ThirteenTwelveFourteenLateReverse.fourteen_phase8_reverse_carry
#print axioms ThirteenTwelveFourteenLateReverse.nine_rows_fourteen_state
#print axioms returning_phase10_twelve_one_fourteen_late_reverse
end UniformCapLeftTailDynamics
