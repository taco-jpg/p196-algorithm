import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourteenNextHead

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

namespace ThirteenTwelveFourteenLateSecond

/-- Two actual neutral9 cells retain the full phase8 terminal16. -/
theorem fourteen_nine_phase8_two_cells
    (H E D : List Nat)
    (hHr : exitCarry H.reverse 0=0)
    (hEr : exitCarry E.tail.reverse 0=0)
    (hE : E=N152CarrySeparation.NeutralRunInverse.aligned (14::9::H) 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16]) :
    ∃ G D2, E=9::9::G ∧ exitCarry G.reverse 0=0 ∧
      D=15::18::D2 ∧ phase8Residual G 0 9=D2++[16] := by
  let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0++[8]
  have h9r : exitCarry (9::H).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hHr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hEword : E=9::9::G := by
    simpa only [aligned_cons,h9r,hHr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,List.cons_append,G] using hE
  have hGsmall : (9+exitCarry G.reverse 0)/10=0 := by
    simpa only [hEword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hEr
  have hGr : exitCarry G.reverse 0=0 := by omega
  have h9Gr : exitCarry (9::G).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hGr,
      Nat.reduceAdd,Nat.reduceDiv]
  have h99Gr : exitCarry (9::9::G).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hGr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hraw1 := ffba_fourteen_late_phase8_cons (9::G) 9 0 6
  have hraw2 := ffba_fourteen_late_phase8_cons G 9 0 9
  have hpeel : 15::18::phase8Residual G 0 9=D++[16] := by
    simpa only [hEword,hraw1,hraw2,h99Gr,h9Gr,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hfull
  cases D with
  | nil => simp at hpeel
  | cons d L =>
    have hd : d=15 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hpeel
      simpa only [List.cons_append,List.headD_cons] using hh.symm
    subst d
    cases L with
    | nil => simp at hpeel
    | cons j D2 =>
      have hj : j=18 := by
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hpeel
        simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
      subst j
      have hrest : phase8Residual G 0 9=D2++[16] := by
        have hh := congrArg (fun W : List Nat => W.tail.tail) hpeel
        simpa only [List.cons_append,List.tail_cons] using hh
      exact ⟨G,D2,hEword,hGr,rfl,hrest⟩

/-- The terminal z cannot replace the forced large second A coefficient. -/
theorem eighteen_aligned_source_second
    (D2 A : List Nat) (z : Nat) (hD2 : bounded D2) (hz : z=5 ∨ z=14)
    (hfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned (15::18::D2) 1 1) :
    ∃ a A2, A=12::a::A2 ∧ (a=17 ∨ a=18) := by
  let c := exitCarry D2.reverse 1
  have hc : c≤1 := exit_bound D2.reverse 1 (by decide)
    (fun x hx => hD2 x (List.mem_reverse.mp hx))
  have h18r : exitCarry (18::D2).reverse 1=1 := by
    have hq : (18+c)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,c] using hq
  let a := 17+c
  have ha : a=17 ∨ a=18 := by dsimp only [a]; omega
  have hcell : (18+1)%10+(18+c)%10=a := by dsimp only [a]; omega
  have hcell_actual : (18+1)%10+(18+exitCarry D2.reverse 1)%10=a := hcell
  have hword : A++[z,14]=12::a::N152CarrySeparation.NeutralRunInverse.aligned D2 1 1 := by
    simpa only [aligned_cons,h18r,hcell_actual,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hfull
  cases A with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.headD 0) hword
    simp only [List.nil_append,List.headD_cons] at hh
    omega
  | cons a0 L =>
    have ha0 : a0=12 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hword
      simpa only [List.cons_append,List.headD_cons] using hh
    subst a0
    cases L with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
      simp only [List.cons_append,List.nil_append,List.tail_cons,List.headD_cons] at hh
      omega
    | cons a1 A2 =>
      have ha1 : a1=a := by
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hword
        simpa only [List.cons_append,List.tail_cons,List.headD_cons] using hh
      subst a1
      exact ⟨a,A2,rfl,ha⟩

private theorem residual_image_second_cell (a : Nat) (A2 : List Nat) (z : Nat) :
    (residualImage (12::a::A2) 8 z).tail.headD 0=
      (a+1)%10+(12+exitCarry (a::A2).reverse ((z+1)/10))%10 := by
  have hhi : (digits (12::a::A2).reverse ((z+1)/10)).reverse=
      (12+exitCarry (a::A2).reverse ((z+1)/10))%10::
        (digits (a::A2).reverse ((z+1)/10)).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [residualImage,digits,Nat.reduceDiv,Nat.add_zero,hhi,
    List.cons_append,List.zipWith_cons_cons,List.tail_cons,List.headD_cons]

/-- The same late residual has second coefficient11 or12, hence true reverse outlet1. -/
theorem large_second_residual_carry
    (A T : List Nat) (z : Nat) (hA : bounded A) (hT : bounded T)
    (hz : z=5 ∨ z=14)
    (hAword : ∃ a A2, A=12::a::A2 ∧ (a=17 ∨ a=18))
    (hTword : T=residualImage A 8 z) :
    exitCarry T.tail.reverse 1=1 ∧ (T.tail.headD 0=11 ∨ T.tail.headD 0=12) := by
  obtain ⟨a,A2,hAeq,ha⟩ := hAword
  have hA2 : bounded A2 := by
    intro x hx
    apply hA x
    rw [hAeq]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem a hx)
  have hzbit : (z+1)/10≤1 := by rcases hz with rfl|rfl <;> decide
  have hc : exitCarry A2.reverse ((z+1)/10)≤1 :=
    exit_bound A2.reverse ((z+1)/10) hzbit
      (fun x hx => hA2 x (List.mem_reverse.mp hx))
  have htailr : exitCarry (a::A2).reverse ((z+1)/10)=1 := by
    have hq : (a+exitCarry A2.reverse ((z+1)/10))/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  have hsecond : T.tail.headD 0=(a+1)%10+3 := by
    simp only [hTword,hAeq,residual_image_second_cell,htailr,
      Nat.reduceAdd,Nat.reduceMod]
  have hrow : T.tail.headD 0=11 ∨ T.tail.headD 0=12 := by
    rcases ha with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hsecond <;> omega
  have hr : exitCarry T.tail.reverse 1=1 := by
    cases T with
    | nil => simp at hrow
    | cons t N =>
      have hN : bounded N := by
        intro x hx
        exact hT x (List.mem_cons_of_mem t hx)
      cases N with
      | nil => simp at hrow
      | cons n P =>
        have hn : 10≤n := by
          simp only [List.tail_cons,List.headD_cons] at hrow
          omega
        have hbound : exitCarry (n::P).reverse 1≤1 :=
          exit_bound (n::P).reverse 1 (by decide)
            (fun x hx => hN x (List.mem_reverse.mp hx))
        simp only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] at hbound ⊢
        omega
  exact ⟨hr,hrow⟩

end ThirteenTwelveFourteenLateSecond


private theorem same_cap_fourteen_tail_nine
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12)
    (h14 : F7.headD 0=14) :
    F7.tail.headD 0=9 ∧ exitCarry F7.tail.tail.reverse 0=0 := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,
    G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
    h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,
    hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,
    h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,hFne,h1word,
    hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,
    hH,hK,hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,
    hfronts,hsix,hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
    hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,hC1map,
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hseven,hthirteen,hfourteen,
    hnotseven,hfourteen_next⟩ :=
    returning_phase10_twelve_one_fourteen_next_head
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  exact (hfourteen_next h14).2

private theorem fourteen_late_second_data
    (F E D A T : List Nat) (z : Nat)
    (hD : bounded D) (hA : bounded A) (hT : bounded T)
    (hz : z=5 ∨ z=14) (h14 : F.headD 0=14)
    (h9 : F.tail.headD 0=9) (hFrr : exitCarry F.tail.tail.reverse 0=0)
    (hEr : exitCarry E.tail.reverse 0=0)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hAfull : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTfull : T=residualImage A 8 z) :
    D.tail.headD 0=18 ∧ (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
      exitCarry T.tail.reverse 1=1 ∧
      (T.tail.headD 0=11 ∨ T.tail.headD 0=12) := by
  cases F with
  | nil => simp at h14
  | cons f L =>
    have hf : f=14 := by simpa only [List.headD_cons] using h14
    subst f
    cases L with
    | nil => simp at h9
    | cons j H =>
      have hj : j=9 := by simpa only [List.tail_cons,List.headD_cons] using h9
      subst j
      have hHr : exitCarry H.reverse 0=0 := by
        simpa only [List.tail_cons] using hFrr
      obtain ⟨G,D2,hEword,hGr,hDword,hrest⟩ :=
        ThirteenTwelveFourteenLateSecond.fourteen_nine_phase8_two_cells
          H E D hHr hEr hEfull hfull
      have hD2 : bounded D2 := by
        intro x hx
        apply hD x
        rw [hDword]
        exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 18 hx)
      have hAfull2 : A++[z,14]=
          N152CarrySeparation.NeutralRunInverse.aligned (15::18::D2) 1 1 := by
        simpa only [hDword] using hAfull
      have hAshape := ThirteenTwelveFourteenLateSecond.eighteen_aligned_source_second
        D2 A z hD2 hz hAfull2
      have hTcarry := ThirteenTwelveFourteenLateSecond.large_second_residual_carry
        A T z hA hT hz hAshape hTfull
      have hAsecond : A.tail.headD 0=17 ∨ A.tail.headD 0=18 := by
        obtain ⟨a,A2,hAw,ha⟩ := hAshape
        simpa only [hAw,List.tail_cons,List.headD_cons] using ha
      exact ⟨by simp only [hDword,List.tail_cons,List.headD_cons],
        hAsecond,hTcarry.1,hTcarry.2⟩

theorem returning_phase10_twelve_one_fourteen_late_second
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
            (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen⟩ :=
    returning_phase10_twelve_one_fourteen_late_reverse
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hfixed : p=15 ∧ b=13 ∧ a=7 ∧ x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  obtain ⟨hp15,hb13,ha7,hx6,hk0⟩ := hfixed
  have hports : r=12 ∧ s=8 ∧ exitCarry D 1=1 ∧
      exitCarry D.reverse 1=1 ∧
      A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
    rcases hfront9 with hh|hh|hh
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      omega
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      omega
    · exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  obtain ⟨hr12,hs8,hDf,hDr,hDimage⟩ := hports
  have hTi8 : T=residualImage A 8 z := by
    simpa only [hs8] using hTi

  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hl1] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hx6,hk0] using hfull
  have hnew : (F.headD 0=14 → D.tail.headD 0=18 ∧
            (A.tail.headD 0=17 ∨ A.tail.headD 0=18) ∧
            exitCarry T.tail.reverse 1=1 ∧
            (T.tail.headD 0=11 ∨ T.tail.headD 0=12) ∧
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
            (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15) := by
    intro h14
    have hrow7 : Q 7=8::13::12::F := by
      simpa only [hUword,hu13,hv12] using h7word
    have hnext := same_cap_fourteen_tail_nine
      Q h F hrow7 R z hz hrow10 V B htrace h14
    have hEr0 : exitCarry E.tail.reverse 0=0 := by
      have hh := hlinked
      simp only [ThirteenTwelveFourthHeads.SevenLinkedFronts] at hh
      omega
    have hdata := fourteen_late_second_data
      F E D A T z hD hA hT hz h14 hnext.1 hnext.2 hEr0
      hEfull1 hfull6 hDimage hTi8
    have hold14 := hfourteen h14
    have hlate :
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0=4 ∧
        (Q 13).tail.tail.headD 0=8 ∧ B.tail.headD 0=15 := by
      have hh := hold14.2.2.2.2.2.2
      simp only [ThirteenTwelveFourteenLateReverse.TwoFourteenRows] at hh
      have hr := hdata.2.2.1
      omega
    exact ⟨hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2,
      hlate.1,hlate.2.1,hlate.2.2⟩
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond,hfourteen,hnew⟩

#print axioms ThirteenTwelveFourteenLateSecond.fourteen_nine_phase8_two_cells
#print axioms ThirteenTwelveFourteenLateSecond.eighteen_aligned_source_second
#print axioms ThirteenTwelveFourteenLateSecond.large_second_residual_carry
#print axioms returning_phase10_twelve_one_fourteen_late_second
end UniformCapLeftTailDynamics
