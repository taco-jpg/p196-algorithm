import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleActual

/-! Equality at the same phase46 suffix in the actual middle o10/t11 arm.
The full old middle producer and both physical return types remain attached.
Every newly displayed word is identified through the complete original maps.
This source has not been compiled or kernel checked. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleTenEleven

open PhaseFortyThreeSevenEightElevenOneMiddleActual

/-- Only the selected scalar row is used; no physical list enters this proof. -/
private theorem middle_ten_row
    (t o u a k r d : Nat)
    (h : MiddlePhase46SourceRows t o u a k r d) (ho : o=10) :
    t=11 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8 := by
  rcases h with h10 | h13 | h17
  · exact ⟨h10.1,h10.2.2⟩
  · exact False.elim ((by decide : (10:Nat)≠13) (ho.symm.trans h13.1))
  · exact False.elim ((by decide : (10:Nat)≠17) (ho.symm.trans h17.1))

private theorem one_eleven_head_scalar
    (b c : Nat) (hb : b≤18) (hc : c≤1)
    (h : b%10+1+(b+c)/10=11) : b=9 ∧ c=1 := by
  have hm : b%10≤9 := by omega
  have hq : (b+c)/10≤1 := by omega
  have hr : b%10=9 := by omega
  have hb9 : b=9 := by omega
  exact ⟨hb9,by omega⟩

private theorem aligned_nine_high_scalar
    (s c : Nat) (hs : s≤18) (hc : c≤1)
    (hr : (s+c)/10=1)
    (hh : (s+1)%10+(s+c)%10=9) : s=14 ∧ c=0 := by
  have hlo : 9≤s := by omega
  by_cases h9 : s=9
  · have hc1 : c=1 := by omega
    have hbad : (0:Nat)=9 := by
      simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using hh
    exact False.elim ((by decide : (0:Nat)≠9) hbad)
  · have hs10 : 10≤s := by omega
    have hm : (s+1)%10=s-9 := by omega
    have hn : (s+c)%10=s+c-10 := by omega
    exact ⟨by omega,by omega⟩

private theorem eleven_eight_target_scalar
    (q u c : Nat) (hq : q≤1) (hc : c≤1)
    (hu : u=11%10+(11+q)%10)
    (ht : u%10+(8+(u+c)/10)%10=11) :
    q=1 ∧ u=3 ∧ (u+c)/10=0 := by
  have huq : u=2+q := by omega
  exact ⟨by omega,by omega,by omega⟩

/-- The empty source gives [6]. Equality at head11 therefore selects
the actual first coefficient9 and its following reverse-one outlet1. -/
theorem one_phase46_head_eleven_preimage
    (B L : List Nat) (hB : bounded B)
    (hmap : L=onePhase46Tail B) (hhead : L.headD 0=11) :
    ∃ C : List Nat, B=9::C ∧ bounded C ∧ exitCarry C.reverse 1=1 := by
  cases B with
  | nil =>
    have hL : L=[6] := by
      simpa only [onePhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    have hbad : (6:Nat)=11 := by simpa only [hL,List.headD_cons] using hhead
    exact False.elim ((by decide : (6:Nat)≠11) hbad)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hfirst : L.headD 0=b%10+1+exitCarry (b::C).reverse 1 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [onePhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hrev : exitCarry (b::C).reverse 1=(b+exitCarry C.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hs : b%10+1+(b+exitCarry C.reverse 1)/10=11 := by
      simpa only [hrev] using hfirst.symm.trans hhead
    have hrow := one_eleven_head_scalar b (exitCarry C.reverse 1) hb hc hs
    refine ⟨C,?_,hC,hrow.2⟩
    rw [hrow.1]

/-- Both inlets of the aligned source are1. The whole source reverse
outlet1 is used before selecting14; its following suffix cannot be empty. -/
theorem aligned_nine_high_preimage
    (S C : List Nat) (hS : bounded S)
    (hSr : exitCarry S.reverse 1=1) (hword : 9::C=aligned S 1 1) :
    ∃ P : List Nat, S=14::P ∧ bounded P ∧ P≠[] ∧
      exitCarry P.reverse 1=0 ∧ C=aligned P 1 1 ∧ C≠[] := by
  cases S with
  | nil =>
    have hh : (9::C : List Nat)=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hword
    cases hh
  | cons s P =>
    have hs : s≤18 := hS s List.mem_cons_self
    have hP : bounded P := fun x hx => hS x (List.mem_cons_of_mem s hx)
    have hc : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have hquot : (s+exitCarry P.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have hhead : (s+1)%10+(s+exitCarry P.reverse 1)%10=9 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hword
      simpa only [aligned_cons,List.headD_cons] using hh.symm
    have hrow := aligned_nine_high_scalar s (exitCarry P.reverse 1)
      hs hc hquot hhead
    have hPne : P≠[] := by
      intro hn
      have hh : (1:Nat)=0 := by
        simpa only [hn,List.reverse_nil,exitCarry] using hrow.2
      exact (by decide : (1:Nat)≠0) hh
    have hCword : C=aligned P 1 1 := by
      have hh : (9::C : List Nat)=9::aligned P 1 1 := by
        simpa only [hrow.1,aligned_cons,hrow.2,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hword
      exact (List.cons.inj hh).2
    have hCne : C≠[] := by
      intro hn
      obtain ⟨p,X,hPX⟩ := List.exists_cons_of_ne_nil hPne
      have hh : ([] : List Nat)=aligned P 1 1 := hn.symm.trans hCword
      rw [hPX,aligned_cons] at hh
      cases hh
    refine ⟨P,?_,hP,hPne,hrow.2,hCword,hCne⟩
    rw [hrow.1]

/-- The actual target11 is read through the full terminal4 map.
The source/target length identity keeps the following suffix nonempty. -/
theorem phase48_eleven_following_sources
    (L U T : List Nat) (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[]) (hTne : T≠[])
    (hhead : L.headD 0=11) (hUword : U=aligned L 0 1)
    (hmap : eightElevenPhase48Tail 8 U=(11::T)++[4])
    (hlen : U.length=(11::T).length) :
    ∃ J V : List Nat, L=11::J ∧ U=3::V ∧
      bounded J ∧ bounded V ∧ J≠[] ∧ V≠[] ∧
      exitCarry J.reverse 1=1 ∧ exitCarry U.reverse 0=0 ∧
      V=aligned J 1 1 ∧ V.length=T.length := by
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=11 := by simpa only [hLcons,List.headD_cons] using hhead
  have hLshape : L=11::J := by simpa only [hl] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem 11 hx
  have hq : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hc := ffba_seven_even_tail_bound U 0 hU (by decide)
  have hAligned : U.headD 0=11%10+(11+exitCarry J.reverse 1)%10 := by
    simpa only [hLshape,List.headD_cons,List.tail_cons,Nat.add_zero] using
      ffba_seven_even_aligned_head L U 0 1 hLne hUword
  have hUr := ffba_seven_even_reverse_head U 0 hUne
  have hfirst := ffba_seven_even_padded_head U (11::T) 0 0
    ((8+exitCarry U.reverse 0)%10) (2+exitCarry U 0) 4
    hUne (by intro hn; cases hn) hmap
  have htarget : U.headD 0%10+
      (8+(U.headD 0+exitCarry U.tail.reverse 0)/10)%10=11 := by
    simpa only [List.headD_cons,Nat.add_zero,hUr] using hfirst
  have hrow := eleven_eight_target_scalar (exitCarry J.reverse 1)
    (U.headD 0) (exitCarry U.tail.reverse 0) hq hc hAligned htarget
  let V := aligned J 1 1
  have hUshape : U=3::V := by
    simpa only [hLshape,aligned_cons,hrow.1,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hUword
  have hV : bounded V := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem 3 hx
  have hVlen : V.length=T.length := by
    have hh : V.length+1=T.length+1 := by
      simpa only [hUshape,List.length_cons] using hlen
    exact Nat.add_right_cancel hh
  have hVne : V≠[] := by
    intro hn
    have ht : T.length=0 := hVlen.symm.trans (by simp only [hn,List.length_nil])
    exact hTne (List.length_eq_zero_iff.mp ht)
  have hJne : J≠[] := by
    intro hn
    apply hVne
    simp only [V,hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left]
  exact ⟨J,V,hLshape,hUshape,hJ,hV,hJne,hVne,hrow.1,
    hUr.trans hrow.2.2,rfl,hVlen⟩

/-- Every displayed suffix is from the same physical Q. The old complete
middle producer will be retained as a separate first conjunct. -/
abbrev MiddleTenElevenTrace (Q : Nat → List Nat) : Prop :=
  ∃ P C J V T : List Nat,
    Q 45=8::9::5::10::14::P ∧
    Q 46=(18::11::1::9::C)++[14] ∧
    Q 47=16::11::3::11::J ∧
    Q 48=14::3::8::3::V ∧
    Q 49=7::8::11::11::T ∧
    bounded P ∧ bounded C ∧ bounded J ∧ bounded V ∧ bounded T ∧
    P≠[] ∧ C≠[] ∧ J≠[] ∧ V≠[] ∧ T≠[] ∧
    exitCarry P.reverse 1=0 ∧ exitCarry C.reverse 1=1 ∧
    exitCarry J.reverse 1=1 ∧ exitCarry (3::V).reverse 0=0 ∧
    exitCarry P 1=1 ∧ exitCarry J 1=1 ∧ exitCarry T 1=0 ∧
    C=aligned P 1 1 ∧ V=aligned J 1 1 ∧ V.length=T.length ∧
    11::J=onePhase46Tail (9::C) ∧
    3::11::J=elevenPhase46Tail (1::9::C) ∧
    11::3::11::J=sevenPhase46Residual (11::1::9::C) 1 0 ∧
    eightElevenPhase48Tail 8 (3::V)=(11::T)++[4] ∧
    sevenPhase48Residual (3::8::3::V) 14=(8::11::11::T)++[4]

/-- The lower11 and upper11 apply to the identical L. All inherited
actual maps and carries are retained while the equality is pulled back. -/
theorem eleven_one_middle_ten_eleven_sources
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q)
    (ho : (Q 45).tail.tail.tail.headD 0=10) :
    ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q := by
  have hEarlier : ElevenOneEarlierSources Q := hMiddle.2.1.1
  have hOne : SevenEightElevenOneFollowingTrace Q := hEarlier.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  have hActual : MiddlePhase46ActualRows Q := hMiddle.2.2.2.1
  have hSelected := middle_ten_row ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.headD 0) hActual ho
  obtain ⟨t,b,T49,T,B50,D50,A50,G,V53,
    h49one,h50,h51,h52,h53,hTshape,hB50shape,hB50word,hD50word,hGword,
    hT49,hT,hB50,hD50,hA50,hG,hV53,
    hT49ne,hTne,hB50ne,hD50ne,hA50ne,hGne,hV53ne,
    hT49r,hT49f,hTf,hA50r,htlo,hthi,htne13,htdiv,
    hbdef,hbrows,ha3,ha9,haRows,hGhead,hVhead,hVlo,hVhi,hV13,hVf,
    hABlen,hGAlen,hVGlen,hDlen,h50full,h50cut,h52full,h52cut⟩ := hOne
  have ht : t=11 := by
    simpa only [h49one,hTshape,List.tail_cons,List.headD_cons] using hSelected.1
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hAactual : (Q 46).tail.tail.headD 0=A.headD 0 := by
    obtain ⟨a,B,hAB⟩ := List.exists_cons_of_ne_nil hAne
    simp only [h46,hAB,List.cons_append,List.tail_cons,List.headD_cons]
  have hAhead : A.headD 0=1 := hAactual.symm.trans hSelected.2.2.1
  have hKhead : K.headD 0=3 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.1
  have hKtail : exitCarry K.tail.reverse 1=1 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.2.1
  have hDhead : D.headD 0=8 := by
    simpa only [h48,List.tail_cons] using hSelected.2.2.2.2.2
  obtain ⟨o,S,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho10 : o=10 := by
    simpa only [h45,hOcons,List.tail_cons,List.headD_cons] using ho
  have hOshape : O=10::S := by simpa only [ho10] using hOcons
  have hS : bounded S := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 10 hx
  have hSr : exitCarry S.reverse 1=1 := by
    simpa only [h45,hOshape,List.tail_cons] using hSelected.2.1
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha1 : a=1 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=1::B := by simpa only [ha1] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 1 hx
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk3 : k=3 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=3::L := by simpa only [hk3] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 3 hx
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [hKshape,List.tail_cons] using hKtail
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::U := by
    have hh : 14::3::D=14::3::d::U := by
      simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hDhead
  have hDfull : D=8::U := by simpa only [hd8] using hDshape
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (3::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 3 L 1 1)
    have hDcut : D=8::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDfull.symm.trans hDcut)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have h48eleven : eightElevenPhase48Tail 8 U=(11::T)++[4] := by
    simpa only [hd8,h49one,hTshape,ht,List.tail_cons] using hCut48
  have hUlength : U.length=(11::T).length := by
    simpa only [h49one,hTshape,ht,List.tail_cons] using hULen
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=onePhase46Tail B := by
    have hh : 3::L=elevenPhase46Tail (1::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_one_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hLower := middle_eight_source_bounds L U T 11 hL hU hLne hUne
    hUword hLr h48eleven (Or.inl rfl)
  have hUpper := one_phase46_tail_head_upper B L hB hLmap
  have hLhead : L.headD 0=11 := Nat.le_antisymm hUpper hLower.1
  obtain ⟨C,hBshape,hC,hCr⟩ :=
    one_phase46_head_eleven_preimage B L hB hLmap hLhead
  have hBaligned : B=aligned S 1 1 := by
    have hh : 1::B=1::aligned S 1 1 := by
      simpa only [hAshape,hOshape,aligned_cons,hSr,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hAword
    exact (List.cons.inj hh).2
  have hNineAligned : 9::C=aligned S 1 1 := hBshape.symm.trans hBaligned
  obtain ⟨P,hSshape,hP,hPne,hPr,hCword,hCne⟩ :=
    aligned_nine_high_preimage S C hS hSr hNineAligned
  obtain ⟨J,V,hLshape,hUshape,hJ,hV,hJne,hVne,hJr,hUr,hVword,hVlen⟩ :=
    phase48_eleven_following_sources L U T hL hU hLne hUne hTne
      hLhead hUword h48eleven hUlength
  have hPf : exitCarry P 1=1 := by
    simpa only [hOshape,hSshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  have hJf : exitCarry J 1=1 := by
    simpa only [hKshape,hLshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hQ45 : Q 45=8::9::5::10::14::P := by
    simpa only [hw,hOshape,hSshape] using h45
  have hQ46 : Q 46=(18::11::1::9::C)++[14] := by
    simpa only [hn,hAshape,hBshape] using h46
  have hQ47 : Q 47=16::11::3::11::J := by
    simpa only [hn,hKshape,hLshape] using h47
  have hQ48 : Q 48=14::3::8::3::V := by
    simpa only [hy,hDfull,hUshape] using h48
  have hQ49 : Q 49=7::8::11::11::T := by
    simpa only [hTshape,ht] using h49one
  have hWhole49 : 7::h::R=7::8::11::11::T := h49.symm.trans hQ49
  have hHeadR : h=8 ∧ R=11::11::T :=
    List.cons.inj (List.cons.inj hWhole49).2
  have hMapOne : 11::J=onePhase46Tail (9::C) := by
    simpa only [hLshape,hBshape] using hLmap
  have hMapEleven : 3::11::J=elevenPhase46Tail (1::9::C) := by
    simpa only [hKshape,hLshape,hAshape,hBshape] using hKmap
  have hMapFull46 : 11::3::11::J=sevenPhase46Residual (11::1::9::C) 1 0 := by
    simpa only [hKshape,hLshape,hAshape,hBshape] using h46actual
  have hMapCut48 : eightElevenPhase48Tail 8 (3::V)=(11::T)++[4] := by
    simpa only [hUshape] using h48eleven
  have hMapFull48 : sevenPhase48Residual (3::8::3::V) 14=(8::11::11::T)++[4] := by
    simpa only [hy,hDfull,hUshape,hHeadR.1,hHeadR.2] using hMap48
  have hUrActual : exitCarry (3::V).reverse 0=0 := by
    simpa only [hUshape] using hUr
  exact ⟨hMiddle,P,C,J,V,T,hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hC,hJ,hV,hT,hPne,hCne,hJne,hVne,hTne,hPr,hCr,hJr,hUrActual,
    hPf,hJf,hTf,hCword,hVword,hVlen,hMapOne,hMapEleven,hMapFull46,
    hMapCut48,hMapFull48⟩

theorem returning_phase43_seven_eight_eleven_one_middle_ten_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_actual Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact eleven_one_middle_ten_eleven_sources Q (hKeep.2 h11 hone hTargets) ho

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_eleven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_actual Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact eleven_one_middle_ten_eleven_sources Q (hKeep.2 h11 hone hTargets) ho

end PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.one_phase46_head_eleven_preimage
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.aligned_nine_high_preimage
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.phase48_eleven_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.eleven_one_middle_ten_eleven_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.returning_phase43_seven_eight_eleven_one_middle_ten_eleven
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenEleven.returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_eleven
