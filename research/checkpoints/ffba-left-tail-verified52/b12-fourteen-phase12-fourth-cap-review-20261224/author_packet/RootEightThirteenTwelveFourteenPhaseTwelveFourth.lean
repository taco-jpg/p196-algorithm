import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenLateSecond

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

namespace ThirteenTwelveFourteenPhaseTwelveFourth

private theorem phase12_fourth_zero_four_four (w : Nat) (K : List Nat) :
    (phase12Prefix (0::4::4::w::K)).tail.tail.tail.headD 0=
      w%10+(4+exitCarry (w::K).reverse 0)%10 := by
  have hhi : (digits (0::4::4::w::K).reverse 0).reverse=
      (0+exitCarry (4::4::w::K).reverse 0)%10::
        (4+exitCarry (4::w::K).reverse 0)%10::
        (4+exitCarry (w::K).reverse 0)%10::
        (digits (w::K).reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase12Prefix,digits,hhi,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

/-- The fourth coefficient uses the actual bounded aligned suffix and its reverse scan. -/
theorem late_eleven_second_phase12_fourth_lower
    (T W V : List Nat) (hT : bounded T) (hW : bounded W)
    (h11 : T.headD 0=11)
    (hnext : T.tail.headD 0=11 ∨ T.tail.headD 0=12)
    (hTr : exitCarry T.tail.reverse 1=1)
    (hWword : W=N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVword : V=phase12Prefix (0::4::W)) :
    7≤V.tail.tail.tail.headD 0 := by
  cases T with
  | nil => simp at h11
  | cons t N =>
    have ht : t=11 := by simpa only [List.headD_cons] using h11
    subst t
    cases N with
    | nil => simp at hnext
    | cons n P =>
      have hn : n=11 ∨ n=12 := by
        simpa only [List.tail_cons,List.headD_cons] using hnext
      have hPr : exitCarry (n::P).reverse 1=1 := by
        simpa only [List.tail_cons] using hTr
      have hP : bounded P := by
        intro x hx
        exact hT x (List.mem_cons_of_mem 11 (List.mem_cons_of_mem n hx))
      let c := exitCarry P.reverse 1
      have hc : c≤1 := exit_bound P.reverse 1 (by decide)
        (fun x hx => hP x (List.mem_reverse.mp hx))
      let w := (n+1)%10+(n+c)%10
      have hw : 3≤w ∧ w≤6 := by dsimp only [w]; omega
      have hnq : (n+1)/10=1 := by omega
      let K := N152CarrySeparation.NeutralRunInverse.aligned P 1 1
      have hWcons : W=4::w::K := by
        simpa only [aligned_cons,hPr,hnq,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,w,K,c] using hWword
      have hwK : bounded (w::K) := by
        intro x hx
        apply hW x
        rw [hWcons]
        exact List.mem_cons_of_mem 4 hx
      have hwr : exitCarry (w::K).reverse 0≤1 :=
        exit_bound (w::K).reverse 0 (by decide)
          (fun x hx => hwK x (List.mem_reverse.mp hx))
      have hvalue : V.tail.tail.tail.headD 0=
          w%10+(4+exitCarry (w::K).reverse 0)%10 := by
        simpa only [hVword,hWcons] using phase12_fourth_zero_four_four w K
      omega

end ThirteenTwelveFourteenPhaseTwelveFourth

theorem returning_phase10_twelve_one_fourteen_phase12_fourth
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
              ((Q 13).tail.tail.headD 0) (B.tail.headD 0)) ∧
          (F.headD 0=14 → D.tail.headD 0=18 ∧
            (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
            exitCarry T.tail.reverse 1=1 ∧
            (T.tail.headD 0=11 ∨ T.tail.headD 0=12) ∧
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
            (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15) ∧
          (F.headD 0=14 → 7≤(Q 13).tail.tail.tail.headD 0) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen,hnew⟩ :=
    returning_phase10_twelve_one_fourteen_late_second
      Q h R z hz hrow10 V B htrace
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU12,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro y hy
    exact hU12 y (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hy))
  have hfourth : (F.headD 0=14 → 7≤(Q 13).tail.tail.tail.headD 0) := by
    intro hF14
    have hold14 := hfourteen hF14
    have hlate14 := hnew hF14
    exact ThirteenTwelveFourteenPhaseTwelveFourth.late_eleven_second_phase12_fourth_lower
      T W (Q 13) hT hW hold14.2.2.2.2.2.1 hlate14.2.2.2.1
      hlate14.2.2.1 rfl h13
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen,hnew,hfourth⟩

#print axioms ThirteenTwelveFourteenPhaseTwelveFourth.late_eleven_second_phase12_fourth_lower
#print axioms returning_phase10_twelve_one_fourteen_phase12_fourth
end UniformCapLeftTailDynamics
