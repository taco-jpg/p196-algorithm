import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveExclusion

/-! Actual earlier words for the surviving K7 head7 arm. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenFiveExclusion
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenEarlier

private theorem phase42_upper_fifteen (N L : List Nat)
    (hN : bounded N) (hNne : N≠[]) (hLne : L≠[])
    (hmap : phase42AfterFifteen N=L++[4]) : L.headD 0≤15 := by
  have hr : exitCarry N.reverse 0≤1 :=
    exit_bound N.reverse 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
  have hh : (N.headD 0+1)%10+5+exitCarry N.reverse 0=L.headD 0 := by
    cases N with
    | nil => exact False.elim (hNne rfl)
    | cons n A =>
      cases L with
      | nil => exact False.elim (hLne rfl)
      | cons l R =>
        have he := congrArg (fun X : List Nat => X.headD 0) hmap
        simpa only [phase42AfterFifteen,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using he
  have hm := Nat.mod_lt (N.headD 0+1) (by decide : 0<10)
  omega

private theorem seven_head_seven_row (c q r a b v z k : Nat)
    (hrows : SevenLaterRows c q r a b v z k) (hz : z=7) :
    c=1 ∧ q=0 ∧ r=1 ∧ a=16 ∧ b=14 ∧ k=0 := by
  rcases hrows with h | h | h
  · rcases h with ⟨_,_,_,_,_,_,hz2,_⟩
    omega
  · rcases h with ⟨_,_,_,_,_,hz5,_⟩
    omega
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2⟩

/-- Same actual suffixes, complete residuals, bounds, lengths and outlets. -/
abbrev SevenSevenEarlierTrace (Q : Nat → List Nat) : Prop :=
  ∃ L M W N Z Y H : List Nat,
    Q 43=6::7::L ∧ Q 44=12::15::M ∧ Q 45=8::9::W ∧
    Q 46=(18::N)++[14] ∧ Q 47=16::Z ∧ Q 48=14::Y ∧ Q 49=7::H ∧
    bounded L ∧ bounded M ∧ bounded W ∧ bounded N ∧
    bounded Z ∧ bounded Y ∧ bounded H ∧
    L≠[] ∧ M≠[] ∧ W≠[] ∧ N≠[] ∧ 2≤Z.length ∧ 2≤Y.length ∧ 2≤H.length ∧
    exitCarry L 0=0 ∧ exitCarry L.reverse 0=1 ∧
    exitCarry W 0=1 ∧ exitCarry W.reverse 1=0 ∧
    exitCarry Z 1=1 ∧ exitCarry Z.reverse 1=1 ∧
    exitCarry H 0=0 ∧ exitCarry H.reverse 0=0 ∧
    M=aligned L 0 0 ∧ N=aligned W 0 1 ∧ Y=aligned Z 1 1 ∧
    sevenFollowingResidual M 1=W++[16] ∧
    Z=sevenPhase46Residual N 1 0 ∧
    sevenPhase48Residual Y 14=H++[4] ∧
    M.length=L.length ∧ W.length=L.length ∧
    N.length=W.length ∧ Z.length=W.length+1 ∧
    Y.length=Z.length ∧ H.length=Z.length ∧
    9≤L.headD 0 ∧ L.headD 0≤15 ∧ 4≤H.headD 0

theorem seven_seven_earlier_sources
    (Q : Nat → List Nat) (hPrior : SevenContinuationTrace Q)
    (hLower : SevenPhase42LowerTrace Q)
    (h7 : (Q 49).headD 0=7) : SevenSevenEarlierTrace Q := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hPrior
  obtain ⟨h39,h39r,h41seven,h41r,L,U,W,V,c,hQ43,hL,hLne,hcdef,hcb,
    hQ44,hQ45,hU,hUne,hUf,hUr,hUword,hW,hWne,hWf,hWrb,hCimp,
    hVword,hV,hQ46,hFull46,hQ47inner,hQ48,hFull48,
    hFollowing,h46,h48,hLater⟩ := hActual
  have hrow := seven_head_seven_row c (exitCarry W.reverse 1)
    (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0)
    ((Q 48).headD 0) (exitCarry (Q 48).tail.reverse 0)
    ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0) hLater h7
  have hc1 : c=1 := hrow.1
  have hWr : exitCarry W.reverse 1=0 := hrow.2.1
  have hZrActual : exitCarry (Q 47).tail.reverse 1=1 := hrow.2.2.1
  have hHrActual : exitCarry (Q 49).tail.reverse 0=0 := hrow.2.2.2.2.2
  have hLr : exitCarry L.reverse 0=1 := hcdef.symm.trans hc1
  obtain ⟨C42,N42,L42,h41word,hC42,hC42ne,hC42f,hC42r,hN42,
    hN42b,hN42ne,h42word,h43word,hL42,hL42ne,
    hMap42,hRes42,hNC,hLN,hLowL,hLowQ⟩ := hLower
  have hL42same : L42=L :=
    (List.cons.inj (List.cons.inj (h43word.symm.trans hQ43)).2).2
  have hL15 : L.headD 0≤15 := by
    simpa only [hL42same] using phase42_upper_fifteen N42 L42 hN42b hN42ne hL42ne hRes42
  have hL9 : 9≤L.headD 0 := by
    obtain ⟨l,T,hLword⟩ := List.exists_cons_of_ne_nil hLne
    have hT : bounded T := by
      intro x hx
      apply hL x
      rw [hLword]
      exact List.mem_cons_of_mem l hx
    have ht : exitCarry T.reverse 0≤1 :=
      exit_bound T.reverse 0 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hq : (l+exitCarry T.reverse 0)/10=1 := by
      simpa only [hLword,List.reverse_cons,exit_append,exitCarry] using hLr
    have hl : 9≤l := by omega
    simpa only [hLword,List.headD_cons] using hl
  obtain ⟨hSixTail,Li,M,ci,Wi,hKinner,hLi,hLine,hLif,hLir,hcib,
    hMdef,hM,hMne,hKAligned,hUinner,hWi,hWine,hWif,hWir,hciImp,
    h44res,hMW,hLW⟩ := hFollowing
  have hLiSame : Li=L := (List.cons.inj hKinner).2.symm
  have hci1 : ci=1 := by
    have hh := hLir
    rw [hLiSame,hLr] at hh
    exact hh.symm
  have hUactual : U=9::W := by
    simpa only [hc1,Nat.reduceAdd] using hUword
  have hUinner1 : U=9::Wi := by
    simpa only [hci1,Nat.reduceAdd] using hUinner
  have hWiSame : Wi=W := (List.cons.inj (hUinner1.symm.trans hUactual)).2
  have hMactual : M=aligned L 0 0 := by
    simpa only [hLiSame] using hMdef
  have hLforward : exitCarry L 0=0 := by
    simpa only [hLiSame] using hLif
  have h44actual : sevenFollowingResidual M 1=W++[16] := by
    simpa only [hci1,hWiSame] using h44res
  have h44word : Q 44=12::15::M := by
    have hKactual : aligned (7::L) 0 0=15::M := by
      simpa only [hLiSame,hci1,Nat.reduceAdd] using hKAligned
    simpa only [hKactual] using hQ44
  have h45actual : Q 45=8::9::W :=
    hQ45.trans (congrArg (List.cons 8) hUactual)
  have h46actual : SevenPhase46Sources W V (Q 47) 1 0 := by
    simpa only [hc1,hWr] using h46
  obtain ⟨N,Z,hNdef,hN,hNne,hNW,hVinner,h47inner,hZdef,hZ,
    hZlen,hZW,hZf⟩ := h46actual
  have hVactual : V=18::N := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hVinner
  have h46word : Q 46=(18::N)++[14] := by
    simpa only [hVactual] using hQ46
  have h47word : Q 47=16::Z := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using h47inner
  have hZr : exitCarry Z.reverse 1=1 := by
    simpa only [h47word,List.tail_cons] using hZrActual
  have h48actual : SevenPhase48Sources Z (Q 48) (Q 49) 1 0 := by
    simpa only [h47word,List.tail_cons,hc1,hWr] using h48
  obtain ⟨h48Aligned,h48Full,r,b,z,Y,H,hrdef,hrb,hbdef,hbmin,hbmax,
    hYdef,hY,hYZ,h48word,h49word,hH,hHlen,hHZ,hHf,hHrb,
    h48res,h48rows⟩ := h48actual
  have hr1 : r=1 := hrdef.trans hZr
  have hb14 : b=14 := by
    simpa only [hr1,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hbdef
  have hz7 : z=7 := by
    have hh : (Q 49).headD 0=z := by
      simpa only [List.headD_cons] using congrArg (fun A : List Nat => A.headD 0) h49word
    exact hh.symm.trans h7
  have h48word14 : Q 48=14::Y := by simpa only [hb14] using h48word
  have h49word7 : Q 49=7::H := by simpa only [hz7] using h49word
  have hHr : exitCarry H.reverse 0=0 := by
    simpa only [h49word7,List.tail_cons] using hHrActual
  have h48res14 : sevenPhase48Residual Y 14=H++[4] := by
    simpa only [hb14] using h48res
  have hYtwo : 2≤Y.length := by omega
  have hH4 : 4≤H.headD 0 := by
    have hyout : exitCarry Y.reverse 0≤1 :=
      exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hpad : (14+exitCarry Y.reverse 0)%10=4+exitCarry Y.reverse 0 := by omega
    cases Y with
    | nil => simp only [List.length_nil] at hYtwo; omega
    | cons y A =>
      cases H with
      | nil => simp only [List.length_nil] at hHlen; omega
      | cons h R =>
        have hh := congrArg (fun X : List Nat => X.headD 0) h48res14
        have he : (y+1)%10+(14+exitCarry (y::A).reverse 0)%10=h := by
          simpa only [sevenPhase48Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons] using hh
        rw [hpad] at he
        change 4≤h
        omega
  have hML : M.length=L.length := by
    have h1 : M.length=W.length := by simpa only [hWiSame] using hMW
    have h2 : L.length=W.length := by simpa only [hLiSame,hWiSame] using hLW
    omega
  have hWL : W.length=L.length := by
    have hh : L.length=W.length := by simpa only [hLiSame,hWiSame] using hLW
    exact hh.symm
  exact ⟨L,M,W,N,Z,Y,H,hQ43,h44word,h45actual,h46word,h47word,h48word14,h49word7,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZlen,hYtwo,hHlen,
    hLforward,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMactual,hNdef,hYdef,
    h44actual,hZdef,h48res14,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩

theorem returning_phase43_seven_seven_earlier
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q := by
  have hkeep := returning_phase43_seven_phase49_seven Q h hsix hp hk7
  exact ⟨hkeep,seven_seven_earlier_sources Q hkeep.1.1 hkeep.1.2.1 hkeep.2⟩

theorem returning_phase12_two_second9_seven_seven_earlier
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_phase49_seven Q h P hrow12 h9 hk7
  exact ⟨hkeep,seven_seven_earlier_sources Q hkeep.1.2.1 hkeep.1.2.2.1 hkeep.2⟩

end PhaseFortyThreeSevenSevenEarlier
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenEarlier.seven_seven_earlier_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenEarlier.returning_phase43_seven_seven_earlier
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenEarlier.returning_phase12_two_second9_seven_seven_earlier
