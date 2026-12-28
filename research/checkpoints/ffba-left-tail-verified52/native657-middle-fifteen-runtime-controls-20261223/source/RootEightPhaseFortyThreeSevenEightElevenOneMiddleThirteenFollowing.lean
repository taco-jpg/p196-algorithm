import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

/-! The actual o13 branch retains the complete phase44, phase46 and
phase48 equations on the same suffixes. Reusing the phase44 lower bound
leaves two correlated following rows, not an existence or exclusion claim.
Both entire previous physical producers remain literal first conjuncts.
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

def MiddleThirteenFollowingRows (t s p b l q u : Nat) : Prop :=
  (t=14 ∧ s=4 ∧ p=1 ∧ b=10 ∧ l=7 ∧ q=1 ∧ u=15) ∨
  (t=15 ∧ s=5 ∧ p=0 ∧ b=11 ∧ l=8 ∧ q=0 ∧ u=16)

private theorem middle_thirteen_selected
    (t o p a k r d : Nat)
    (h : MiddleRemainingSourceRows t o p a k r d) (ho : o=13) :
    (t=14 ∨ t=15) ∧ p=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17 := by
  rcases h with h13 | h17
  · exact ⟨h13.1,h13.2.2⟩
  · exact False.elim ((by decide : (13:Nat)≠17) (ho.symm.trans h17.2.1))

/-- Only Nat coefficients occur in this arithmetic proof. -/
private theorem thirteen_following_scalar
    (s p b c l : Nat) (hs : 3≤s) (hp : p≤1) (hc : c≤1)
    (hquot : (s+p)/10=0)
    (hB : b=(s+1)%10+(s+p)%10)
    (hL : b%10+6+(b+c)/10=l) (hl : l=7 ∨ l=8) :
    (l=7 ∧ s=4 ∧ p=1 ∧ b=10) ∨
    (l=8 ∧ s=5 ∧ p=0 ∧ b=11) := by
  have hsmall : s+p<10 := by omega
  have hs9 : s≤9 := by omega
  have hl8 : l≤8 := by
    rcases hl with rfl | rfl <;> decide
  by_cases hNine : s=9
  · have hp0 : p=0 := by omega
    have hb9 : b=9 := by omega
    have hLow : 15≤l := by omega
    omega
  · have hs8 : s≤8 := by omega
    have hsum : b=2*s+1+p := by omega
    have hblo : 7≤b := by omega
    have hbhi : b≤18 := by omega
    have hb10 : 10≤b := by omega
    have hcarry : (b+c)/10=1 := by omega
    have hrelation : l=b-3 := by omega
    rcases hl with hSeven | hEight
    · exact Or.inl ⟨hSeven,by omega,by omega,by omega⟩
    · exact Or.inr ⟨hEight,by omega,by omega,by omega⟩

private theorem thirteen_following_correlated
    (t s p b c l q u e : Nat)
    (hs : 3≤s) (hp : p≤1) (hc : c≤1)
    (hquot : (s+p)/10=0)
    (hB : b=(s+1)%10+(s+p)%10)
    (hL : b%10+6+(b+c)/10=l)
    (ht : t=14 ∨ t=15) (hRows : MiddleSeventeenSourceRows t l q u e) :
    MiddleThirteenFollowingRows t s p b l q u ∧ e=1 := by
  have hl : l=7 ∨ l=8 := by
    rcases hRows with h11 | h14 | h15
    · rcases ht with h14 | h15
      · exact False.elim ((by decide : (11:Nat)≠14) (h11.1.symm.trans h14))
      · exact False.elim ((by decide : (11:Nat)≠15) (h11.1.symm.trans h15))
    · exact Or.inl h14.2.1
    · exact Or.inr h15.2.1
  have hPre := thirteen_following_scalar s p b c l hs hp hc hquot hB hL hl
  rcases hRows with h11 | h14 | h15
  · rcases ht with h14 | h15
    · exact False.elim ((by decide : (11:Nat)≠14) (h11.1.symm.trans h14))
    · exact False.elim ((by decide : (11:Nat)≠15) (h11.1.symm.trans h15))
  · rcases hPre with h7 | h8
    · exact ⟨Or.inl ⟨h14.1,h7.2.1,h7.2.2.1,h7.2.2.2,
        h14.2.1,h14.2.2.1,h14.2.2.2.1⟩,h14.2.2.2.2⟩
    · exact False.elim ((by decide : (7:Nat)≠8) (h14.2.1.symm.trans h8.1))
  · rcases hPre with h7 | h8
    · exact False.elim ((by decide : (8:Nat)≠7) (h15.2.1.symm.trans h7.1))
    · exact ⟨Or.inr ⟨h15.1,h8.2.1,h8.2.2.1,h8.2.2.2,
        h15.2.1,h15.2.2.1,h15.2.2.2.1⟩,h15.2.2.2.2⟩


/-- The bound on this same S comes from the complete phase44 map. -/
theorem middle_thirteen_following_rows
    (S B L U T : List Nat) (t : Nat)
    (hS : bounded S) (hB : bounded B) (hL : bounded L) (hU : bounded U)
    (hSne : S≠[]) (hBne : B≠[]) (hLne : L≠[]) (hUne : U≠[])
    (hSr : exitCarry S.reverse 1=0) (hBword : B=aligned S 1 1)
    (h46 : L=sixPhase46Tail B)
    (hUword : U=aligned L 0 1) (hLr : exitCarry L.reverse 1=0)
    (h48 : eightElevenPhase48Tail 17 U=(t::T)++[4])
    (ht : t=14 ∨ t=15) (hLower : 3≤S.headD 0) :
    MiddleThirteenFollowingRows t (S.headD 0) (exitCarry S.tail.reverse 1)
      (B.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1) (U.headD 0) ∧
      exitCarry U.reverse 0=1 := by
  have hp := ffba_seven_even_tail_bound S 1 hS (by decide)
  have hc := ffba_seven_even_tail_bound B 1 hB (by decide)
  have hSquot : (S.headD 0+exitCarry S.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head S 1 hSne).symm.trans hSr
  have hBhead := ffba_seven_even_aligned_head S B 1 1 hSne hBword
  have hBrev := ffba_seven_even_reverse_head B 1 hBne
  have hLhead : L.headD 0=B.headD 0%10+6+exitCarry B.reverse 1 := by
    obtain ⟨b,C,hBC⟩ := List.exists_cons_of_ne_nil hBne
    have hh := congrArg (fun X : List Nat => X.headD 0) h46
    simpa only [hBC,sixPhase46Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hLscalar : B.headD 0%10+6+
      (B.headD 0+exitCarry B.tail.reverse 1)/10=L.headD 0 := by
    simpa only [hBrev] using hLhead.symm
  have hMinimum : 5≤L.headD 0 :=
    Nat.le_trans (by decide : (5:Nat)≤6) (six_phase46_tail_head_lower B L h46)
  have hRows := middle_seventeen_complete_source_rows L U T t
    hL hU hLne hUne hMinimum hUword hLr h48 (Or.inr ht)
  exact thirteen_following_correlated t (S.headD 0) (exitCarry S.tail.reverse 1)
    (B.headD 0) (exitCarry B.tail.reverse 1) (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.reverse 0)
    hLower hp hc hSquot hBhead hLscalar ht hRows

abbrev MiddleThirteenActualFollowingRows (Q : Nat → List Nat) : Prop :=
  MiddleThirteenFollowingRows ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.tail.headD 0) ((Q 47).tail.tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.tail.headD 0)

/-- Every complete residual and actual suffix remains attached. -/
abbrev MiddleThirteenFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (t : Nat) (M A44 S B L U T : List Nat),
    Q 44=12::15::M ∧ Q 45=8::9::5::13::S ∧
    Q 46=(18::11::6::B)++[14] ∧ Q 47=16::11::8::L ∧
    Q 48=14::3::17::U ∧ Q 49=7::8::11::t::T ∧
    bounded M ∧ bounded A44 ∧ bounded S ∧ bounded B ∧
    bounded L ∧ bounded U ∧ bounded T ∧
    S≠[] ∧ B≠[] ∧ L≠[] ∧ U≠[] ∧ T≠[] ∧
    exitCarry S.reverse 1=0 ∧ exitCarry L.reverse 1=0 ∧
    exitCarry U.reverse 0=1 ∧ exitCarry S 1=1 ∧
    exitCarry L 0=1 ∧ exitCarry T 1=0 ∧
    B=aligned S 1 1 ∧ U=aligned L 0 1 ∧ M=9::3::A44 ∧
    sevenFollowingResidual M 1=(5::13::S)++[16] ∧
    thirteenPhase44Tail A44=S++[16] ∧
    L=sixPhase46Tail B ∧ 8::L=elevenPhase46Tail (6::B) ∧
    11::8::L=sevenPhase46Residual (11::6::B) 1 0 ∧
    eightElevenPhase48Tail 17 U=(t::T)++[4] ∧
    sevenPhase48Residual (3::17::U) 14=(8::11::t::T)++[4] ∧
    U.length=(t::T).length ∧
    MiddleThirteenFollowingRows t (S.headD 0) (exitCarry S.tail.reverse 1)
      (B.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1) (U.headD 0)


/-- The additional earlier trace is on the identical Q. It supplies the
complete phase44 map, not an independent head restriction. -/
theorem eleven_one_middle_thirteen_following_sources
    (Q : Nat → List Nat) (hKeep : ElevenOneMiddleRemainingTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q)
    (ho : (Q 45).tail.tail.tail.headD 0=13) :
    (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
      MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q := by
  have hEarlierKeep := hEarlier
  have hMiddle : ElevenOneMiddleActualTrace Q := hKeep.1.1
  have hEarlierSources : ElevenOneEarlierSources Q := hMiddle.2.1.1
  have hOne : SevenEightElevenOneFollowingTrace Q := hEarlierSources.1
  have hEven : SevenEvenOpeningTrace Q := hEarlierSources.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlierSources.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlierSources.2.2.2
  have hActual : MiddleRemainingActualRows Q := hKeep.2.1
  have hSelected := middle_thirteen_selected ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.headD 0) hActual ho
  obtain ⟨t,b,T49,T,B50,D50,A50,G,V53,
    h49one,h50,h51,h52,h53,hTshape,_⟩ := hOne
  have ht : t=14 ∨ t=15 := by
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
  have hAhead : A.headD 0=6 := hAactual.symm.trans hSelected.2.2.1
  have hKhead : K.headD 0=8 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.1
  have hKtail : exitCarry K.tail.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.2.1
  have hDhead : D.headD 0=17 := by
    simpa only [h48,List.tail_cons] using hSelected.2.2.2.2.2
  obtain ⟨o,S,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho13 : o=13 := by
    simpa only [h45,hOcons,List.tail_cons,List.headD_cons] using ho
  have hOshape : O=13::S := by simpa only [ho13] using hOcons
  have hSr : exitCarry S.reverse 1=0 := by
    simpa only [h45,hOshape,List.tail_cons] using hSelected.2.1
  have hS : bounded S := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 13 hx
  have hSne : S≠[] := by
    intro hnil
    have hh : (1:Nat)=0 := by simpa only [hnil,List.reverse_nil,exitCarry] using hSr
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha6 : a=6 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=6::B := by simpa only [ha6] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 6 hx
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk8 : k=8 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=8::L := by simpa only [hk8] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [hKshape,List.tail_cons] using hKtail
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::U := by
    have hh : 14::3::D=14::3::d::U := by
      simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hd17 : d=17 := by simpa only [hDshape,List.headD_cons] using hDhead
  have hDfull : D=17::U := by simpa only [hd17] using hDshape
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (8::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 8 L 1 1)
    have hDcut : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDfull.symm.trans hDcut)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have h48actual : eightElevenPhase48Tail 17 U=(t::T)++[4] := by
    simpa only [hd17,h49one,hTshape,List.tail_cons] using hCut48
  have hUlength : U.length=(t::T).length := by
    simpa only [h49one,hTshape,List.tail_cons] using hULen
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=sixPhase46Tail B := by
    have hh : 8::L=elevenPhase46Tail (6::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_six_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hBaligned : B=aligned S 1 1 := by
    have hh : 6::B=6::aligned S 1 1 := by
      simpa only [hAshape,hOshape,aligned_cons,hSr,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hAword
    exact (List.cons.inj hh).2
  have hBne : B≠[] := by
    intro hnil
    obtain ⟨s,P,hScons⟩ := List.exists_cons_of_ne_nil hSne
    have hh : ([] : List Nat)=aligned S 1 1 := hnil.symm.trans hBaligned
    rw [hScons,aligned_cons] at hh
    cases hh
  have hQ45 : Q 45=8::9::5::13::S := by
    simpa only [hw,hOshape] using h45
  have hQ46 : Q 46=(18::11::6::B)++[14] := by
    simpa only [hn,hAshape] using h46
  have hQ47 : Q 47=16::11::8::L := by
    simpa only [hn,hKshape] using h47
  have hQ48 : Q 48=14::3::17::U := by
    simpa only [hy,hDfull] using h48
  have hQ49 : Q 49=7::8::11::t::T := by
    simpa only [hTshape] using h49one
  obtain ⟨L44,M,W,N,Z,Y,H,h43,h44word,h45old,h46word,h47old,h48word,h49old,
    hL44,hM,hW,hN,hZ,hY,hH,hL44ne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hL44f,hL44r,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    hMap44,hMap46old,hMap48old,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWword : W=5::13::S :=
    (List.cons.inj (List.cons.inj (h45old.symm.trans hQ45)).2).2
  have hMhead : M.headD 0=9 := by
    simpa only [h44word,List.tail_cons] using hM9
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44word,List.tail_cons] using hMr0
  have hFull44 : sevenFollowingResidual M 1=(5::13::S)++[16] := by
    simpa only [hWword] using hMap44
  obtain ⟨s,P,hScons⟩ := List.exists_cons_of_ne_nil hSne
  have h44shape : sevenFollowingResidual M 1=(5::13::s::P)++[16] := by
    simpa only [hScons] using hFull44
  obtain ⟨A44,hMshape,hA44,h44tail,hLower⟩ :=
    phase44_five_thirteen_sources M P s hM hMhead hMr h44shape
  have h44res : thirteenPhase44Tail A44=S++[16] := by
    simpa only [hScons] using h44tail
  have hSbound : 3≤S.headD 0 := by
    simpa only [hScons,List.headD_cons] using hLower
  have hRows := middle_thirteen_following_rows S B L U T t
    hS hB hL hU hSne hBne hLne hUne hSr hBaligned hLmap
    hUword hLr h48actual ht hSbound
  have hSf : exitCarry S 1=1 := by
    simpa only [hOshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  have hLf : exitCarry L 0=1 := by
    simpa only [hKshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hWhole49 : 7::h::R=7::8::11::t::T := h49.symm.trans hQ49
  have hHeadR : h=8 ∧ R=11::t::T := List.cons.inj (List.cons.inj hWhole49).2
  have hT : bounded T := by
    intro x hx
    apply hR x
    rw [hHeadR.2]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem t hx)
  have hTf : exitCarry T 1=0 := by
    rcases ht with h14 | h15
    · simpa only [hHeadR.2,h14,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
    · simpa only [hHeadR.2,h15,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  have hTne : T≠[] := by
    intro hnil
    have hh : (1:Nat)=0 := by simpa only [hnil,exitCarry] using hTf
    exact (by decide : (1:Nat)≠0) hh
  have hMapEleven : 8::L=elevenPhase46Tail (6::B) := by
    simpa only [hKshape,hAshape] using hKmap
  have hMapFull46 : 11::8::L=sevenPhase46Residual (11::6::B) 1 0 := by
    simpa only [hKshape,hAshape] using h46actual
  have hMapFull48 : sevenPhase48Residual (3::17::U) 14=(8::11::t::T)++[4] := by
    simpa only [hy,hDfull,hHeadR.1,hHeadR.2] using hMap48
  have hActualB : (Q 46).tail.tail.tail.headD 0=B.headD 0 := by
    obtain ⟨b,C,hBC⟩ := List.exists_cons_of_ne_nil hBne
    simp only [hQ46,hBC,List.cons_append,List.tail_cons,List.headD_cons]
  have hActual : MiddleThirteenActualFollowingRows Q := by
    unfold MiddleThirteenActualFollowingRows
    simpa only [hQ45,hQ47,hQ48,hQ49,hActualB,List.tail_cons,List.headD_cons] using hRows.1
  refine ⟨⟨hKeep,hEarlierKeep⟩,?_,hActual⟩
  exact ⟨t,M,A44,S,B,L,U,T,h44word,hQ45,hQ46,hQ47,hQ48,hQ49,
    hM,hA44,hS,hB,hL,hU,hT,hSne,hBne,hLne,hUne,hTne,
    hSr,hLr,hRows.2,hSf,hLf,hTf,hBaligned,hUword,hMshape,
    hFull44,h44res,hLmap,hMapEleven,hMapFull46,h48actual,hMapFull48,
    hUlength,hRows.1⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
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
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_remaining Q h hsix hp hk7 h8
  have hOpen := returning_phase43_seven_eight_opening_five Q h hsix hp hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact eleven_one_middle_thirteen_following_sources Q
    (hKeep.2 h11 hone hTargets) hEarlier ho

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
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
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_remaining Q h P hrow12 h9 hk7 h8
  have hOpen := returning_phase12_two_second9_seven_eight_opening_five Q h P hrow12 h9 hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  exact eleven_one_middle_thirteen_following_sources Q
    (hKeep.2 h11 hone hTargets) hEarlier ho

#print axioms middle_thirteen_following_rows
#print axioms eleven_one_middle_thirteen_following_sources
#print axioms returning_phase43_seven_eight_eleven_one_middle_thirteen_following
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_following
end PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing
end UniformCapLeftTailDynamics
