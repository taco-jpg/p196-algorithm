import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenZeroExclusion

/-! The remaining r11/c1 row keeps the actual low1 inlet after the
phase49 source head. The full phase48/50/52 maps remain on the same
physical words. This source is uncompiled and independent review is pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneFollowing

def eightElevenOnePhase50Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((3+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

def eightElevenOnePhase52Tail (G : List Nat) : List Nat :=
  List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])
    ((3+exitCarry G.reverse 1)::(digits G.reverse 1).reverse)

private theorem eleven_one_row_projection
    (r c x u z f s d : Nat) (h : EightLeadingRows r c x u z f s d)
    (hr : r=11) (hc : c=1) (hz : z=0) :
    x=3 ∧ u=11 ∧ f=3 ∧ s=13 := by
  rcases h with h10 | h11a | h11b | h11c | h11d |
    h12a | h12b | h12c | h12d | h13
  · omega
  · omega
  · omega
  · exact ⟨h11c.2.2.1,h11c.2.2.2.1,
      h11c.2.2.2.2.2.1,h11c.2.2.2.2.2.2⟩
  all_goals omega

private theorem three_carry_arithmetic (e : Nat) (he : e≤1) :
    (3+e)/10=0 ∧ (3+e)%10=3+e := by
  constructor <;> omega

/-- All actual-word contexts are absent from this scalar step. -/
private theorem inner_one_source_arithmetic
    (t c b d a q : Nat) (ht : t≤18) (hc : c≤1) (hd : d≤1) (hq : q≤1)
    (htr : (t+c)/10=1)
    (hb : b=(t+1)%10+(t+c)%10)
    (ha : a=b%10+3+(b+d)/10)
    (har : (a+q)/10=0) :
    9≤t ∧ t≤17 ∧ t≠13 ∧ (t+1)/10=1 ∧ 3≤a ∧ a≤9 ∧
      ((t=9 ∧ c=1 ∧ b=0) ∨ (10≤t ∧ b=2*(t-10)+1+c)) ∧
      ((b≤6 ∧ (b+d)/10=0 ∧ a=b+3) ∨
        (10≤b ∧ b≤15 ∧ (b+d)/10=1 ∧ a+6=b)) := by
  have ht9 : 9≤t := by omega
  have ha9 : a≤9 := by omega
  have hbcut : b≤6 ∨ (10≤b ∧ b≤15) := by omega
  have ht17 : t≤17 := by omega
  have ht13 : t≠13 := by omega
  refine ⟨ht9,ht17,ht13,?_,?_,ha9,?_,?_⟩
  · omega
  · omega
  · by_cases h9 : t=9
    · exact Or.inl ⟨h9,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  · rcases hbcut with hlo | hhi
    · exact Or.inl ⟨hlo,by omega,by omega⟩
    · exact Or.inr ⟨hhi.1,hhi.2,by omega,by omega⟩

private theorem inner_one_target_range
    (a q g k v : Nat) (ha3 : 3≤a) (ha9 : a≤9) (hq : q≤1) (hk : k≤1)
    (har : (a+q)/10=0)
    (hg : g=(a+1)%10+(a+q)%10)
    (hv : v=g%10+3+(g+k)/10) :
    4≤v ∧ v≤13 ∧ (v=13 → g=9 ∧ k=1) := by
  have hglo : 7≤g := by omega
  have hghi : g≤18 := by omega
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intro hv13
    have hg_cases : g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨
        g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 ∨ g = 16 ∨ g = 17 ∨ g = 18 := by
      omega
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hg_cases with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk_cases with rfl | rfl <;>
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at hv <;>
      constructor <;> omega

/-- Peeling the leading3 changes the low inlet from1 to0 while
retaining the complete terminal8+exit expression and reverse0. -/
theorem phase50_three_complete_factor
    (B : List Nat) (hB : bounded B) :
    eightPhase50Inner (3::B)=11::eightElevenOnePhase50Tail B := by
  have he : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hs := three_carry_arithmetic (exitCarry B.reverse 0) he
  unfold eightPhase50Inner eightElevenOnePhase50Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 3 B 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hs.1,hs.2,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- The reflected phase52 inlet remains1 after peeling the leading3. -/
theorem phase52_three_complete_factor
    (G : List Nat) (hG : bounded G) :
    List.zipWith (·+·) (digits (3::G) 1++[4+exitCarry (3::G) 1])
      (9::(digits (3::G).reverse 1).reverse)=13::eightElevenOnePhase52Tail G := by
  have he : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hs := three_carry_arithmetic (exitCarry G.reverse 1) he
  unfold eightElevenOnePhase52Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 3 G 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

abbrev SevenEightElevenOneFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (t b : Nat) (T E B D A G V : List Nat),
    Q 49=7::8::11::T ∧ Q 50=15::17::3::B ∧
    Q 51=7::14::11::A ∧ Q 52=15::9::3::G ∧ Q 53=9::5::13::V ∧
    T=t::E ∧ B=b::D ∧ B=aligned T 1 0 ∧ D=aligned E 1 0 ∧ G=aligned A 1 1 ∧
    bounded T ∧ bounded E ∧ bounded B ∧ bounded D ∧
    bounded A ∧ bounded G ∧ bounded V ∧
    T≠[] ∧ E≠[] ∧ B≠[] ∧ D≠[] ∧ A≠[] ∧ G≠[] ∧ V≠[] ∧
    exitCarry T.reverse 0=1 ∧ exitCarry T 1=0 ∧ exitCarry E 1=0 ∧
    exitCarry A.reverse 1=0 ∧ 9≤t ∧ t≤17 ∧ t≠13 ∧ (t+1)/10=1 ∧
    b=(t+1)%10+(t+exitCarry E.reverse 0)%10 ∧
    ((t=9 ∧ exitCarry E.reverse 0=1 ∧ b=0) ∨
      (10≤t ∧ b=2*(t-10)+1+exitCarry E.reverse 0)) ∧
    3≤A.headD 0 ∧ A.headD 0≤9 ∧
    ((b≤6 ∧ exitCarry B.reverse 0=0 ∧ A.headD 0=b+3) ∨
      (10≤b ∧ b≤15 ∧ exitCarry B.reverse 0=1 ∧ A.headD 0+6=b)) ∧
    G.headD 0=(A.headD 0+1)%10+
      (A.headD 0+exitCarry A.tail.reverse 1)%10 ∧
    V.headD 0=G.headD 0%10+3+exitCarry G.reverse 1 ∧
    4≤V.headD 0 ∧ V.headD 0≤13 ∧
    (V.headD 0=13 → G.headD 0=9 ∧ exitCarry G.tail.reverse 1=1) ∧
    exitCarry V 1=1 ∧
    A.length=B.length ∧ G.length=A.length ∧ V.length=G.length ∧ D.length=E.length ∧
    eightPhase50Inner (3::B)=(11::A)++[16] ∧
    eightElevenOnePhase50Tail B=A++[16] ∧
    List.zipWith (·+·) (digits (3::G) 1++[4+exitCarry (3::G) 1])
      (9::(digits (3::G).reverse 1).reverse)=(13::V)++[10] ∧
    eightElevenOnePhase52Tail G=V++[10]

theorem seven_eight_eleven_one_following_sources
    (Q : Nat → List Nat) (hLeading : SevenEightLeadingTrace Q)
    (hSix : SevenEightSixRemainingRowsFacts Q)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hone : exitCarry (Q 49).tail.tail.tail.reverse 0=1) :
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13 := by
  have hKeep := hLeading
  have hSixKeep := hSix
  have hActualPort := hSix.2.1 h11
  obtain ⟨r,x,T,B,U,F,W,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hW,hTne,hBne,hUne,hFne,hWne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hWr,hWf,hBT,hUB,hFU,hWF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hWhead,hLeadingRows⟩ := hLeading
  have hr11 : r=11 := by simpa only [h49,List.tail_cons,List.headD_cons] using h11
  have hTr : exitCarry T.reverse 0=1 := by
    simpa only [h49,List.tail_cons] using hone
  have hAtailr : exitCarry U.tail.reverse 1=0 := by
    simpa only [h51,List.tail_cons] using hActualPort
  obtain ⟨hx3,hu11,hf3,hw13⟩ := eleven_one_row_projection r
    (exitCarry T.reverse 0) x (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (W.headD 0) (exitCarry F.tail.reverse 1)
    hLeadingRows hr11 hTr hAtailr
  obtain ⟨u,A,hUcons⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=11 := by simpa only [hUcons,List.headD_cons] using hu11
  have hUshape : U=11::A := by simpa only [hu] using hUcons
  have hA : bounded A := by
    intro a ha
    apply hU a
    rw [hUshape]
    exact List.mem_cons_of_mem 11 ha
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hUshape,List.tail_cons] using hAtailr
  have hAB : A.length=B.length := by
    have hh : A.length+1=B.length+1 := by
      simpa only [hUshape,List.length_cons] using hUB
    exact Nat.add_right_cancel hh
  have hAne : A≠[] := by
    intro hz
    have hb0 : B.length=0 := by
      simpa only [hz,List.length_nil] using hAB.symm
    exact hBne (List.length_eq_zero.mp hb0)
  have hCut50actual : eightPhase50Inner (3::B)=(11::A)++[16] := by
    simpa only [hx3,hUshape] using hCut50
  have hTail50 : eightElevenOnePhase50Tail B=A++[16] := by
    have hh := hCut50actual
    rw [phase50_three_complete_factor B hB] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hAfirst := ffba_seven_even_padded_head B A 0 0
    (3+exitCarry B.reverse 0) (8+exitCarry B 0) 16 hBne hAne hTail50
  have hAhead : A.headD 0=B.headD 0%10+3+exitCarry B.reverse 0 := by
    simpa only [Nat.add_zero,Nat.add_assoc] using hAfirst.symm
  obtain ⟨t,E,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hE : bounded E := by
    intro a ha
    apply hT a
    rw [hTshape]
    exact List.mem_cons_of_mem t ha
  have ht : t≤18 := by
    have hh : bounded (t::E) := by simpa only [hTshape] using hT
    exact hh t List.mem_cons_self
  let b := B.headD 0
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hd := ffba_seven_even_tail_bound B 0 hB (by decide)
  have hq := ffba_seven_even_tail_bound A 1 hA (by decide)
  have htr : (t+exitCarry E.reverse 0)/10=1 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hb : b=(t+1)%10+(t+exitCarry E.reverse 0)%10 := by
    have hh := ffba_seven_even_aligned_head T B 1 0 hTne hBdef
    simpa only [b,hTshape,List.tail_cons,List.headD_cons] using hh
  have hBr : exitCarry B.reverse 0=(b+exitCarry B.tail.reverse 0)/10 :=
    ffba_seven_even_reverse_head B 0 hBne
  have hha : A.headD 0=b%10+3+(b+exitCarry B.tail.reverse 0)/10 := by
    simpa only [b,hBr] using hAhead
  have hAquot : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr
  obtain ⟨ht9,ht17,ht13,htdiv,hAlo,hAhi,htbRows,hBScalar⟩ :=
    inner_one_source_arithmetic t (exitCarry E.reverse 0) b
      (exitCarry B.tail.reverse 0) (A.headD 0) (exitCarry A.tail.reverse 1)
      ht hc hd hq htr hb hha hAquot
  have hBRows :
      ((b≤6 ∧ exitCarry B.reverse 0=0 ∧ A.headD 0=b+3) ∨
       (10≤b ∧ b≤15 ∧ exitCarry B.reverse 0=1 ∧ A.headD 0+6=b)) := by
    simpa only [hBr] using hBScalar
  have hEf : exitCarry E 1=0 := by
    simpa only [hTshape,exitCarry,htdiv] using hTf
  have hEne : E≠[] := by
    intro hz
    have hh : (1:Nat)=0 := by simpa only [hz,exitCarry] using hEf
    exact (by decide : (1:Nat)≠0) hh
  obtain ⟨b0,D,hBcons0⟩ := List.exists_cons_of_ne_nil hBne
  have hb0 : b0=b := by simpa only [b,hBcons0,List.headD_cons]
  have hBshape : B=b::D := by simpa only [hb0] using hBcons0
  have hD : bounded D := by
    intro a ha
    apply hB a
    rw [hBshape]
    exact List.mem_cons_of_mem b ha
  have hBcons : B=aligned (t::E) 1 0 := by
    simpa only [hTshape] using hBdef
  have hBfull : B=b::aligned E 1 0 := by
    have hh := hBcons.trans (aligned_cons t E 1 0)
    simpa only [hb,htdiv] using hh
  have hDdef : D=aligned E 1 0 := by
    have hh : b::D=b::aligned E 1 0 := hBshape.symm.trans hBfull
    exact (List.cons.inj hh).2
  have hDE : D.length=E.length := by
    have hh : D.length+1=E.length+1 := by
      simpa only [hBshape,hTshape,List.length_cons] using hBT
    exact Nat.add_right_cancel hh
  have hDne : D≠[] := by
    intro hz
    have he0 : E.length=0 := by
      simpa only [hz,List.length_nil] using hDE.symm
    exact hEne (List.length_eq_zero.mp he0)
  obtain ⟨f,G,hFcons⟩ := List.exists_cons_of_ne_nil hFne
  have hf : f=3 := by simpa only [hFcons,List.headD_cons] using hf3
  have hFshape : F=3::G := by simpa only [hf] using hFcons
  have hG : bounded G := by
    intro a ha
    apply hF a
    rw [hFshape]
    exact List.mem_cons_of_mem 3 ha
  have hFactual : F=aligned (11::A) 1 1 := by
    simpa only [hUshape] using hFdef
  have hFfull : F=3::aligned A 1 1 := by
    have hh := hFactual.trans (aligned_cons 11 A 1 1)
    simpa only [hAr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hGdef : G=aligned A 1 1 := by
    have hh : 3::G=3::aligned A 1 1 := hFshape.symm.trans hFfull
    exact (List.cons.inj hh).2
  have hGA : G.length=A.length := by
    have hh : G.length+1=A.length+1 := by
      simpa only [hFshape,hUshape,List.length_cons] using hFU
    exact Nat.add_right_cancel hh
  have hGne : G≠[] := by
    intro hz
    have ha0 : A.length=0 := by
      simpa only [hz,List.length_nil] using hGA.symm
    exact hAne (List.length_eq_zero.mp ha0)
  have hGhead := ffba_seven_even_aligned_head A G 1 1 hAne hGdef
  obtain ⟨v,V,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hv : v=13 := by simpa only [hWcons,List.headD_cons] using hw13
  have hWshape : W=13::V := by simpa only [hv] using hWcons
  have hV : bounded V := by
    intro a ha
    apply hW a
    rw [hWshape]
    exact List.mem_cons_of_mem 13 ha
  have hVG : V.length=G.length := by
    have hh : V.length+1=G.length+1 := by
      simpa only [hWshape,hFshape,List.length_cons] using hWF
    exact Nat.add_right_cancel hh
  have hVne : V≠[] := by
    intro hz
    have hg0 : G.length=0 := by
      simpa only [hz,List.length_nil] using hVG.symm
    exact hGne (List.length_eq_zero.mp hg0)
  have hCut52actual :
      List.zipWith (·+·) (digits (3::G) 1++[4+exitCarry (3::G) 1])
        (9::(digits (3::G).reverse 1).reverse)=(13::V)++[10] := by
    simpa only [hFshape,hWshape] using hCut52
  have hTail52 : eightElevenOnePhase52Tail G=V++[10] := by
    have hh := hCut52actual
    rw [phase52_three_complete_factor G hG] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hVfirst := ffba_seven_even_padded_head G V 0 1
    (3+exitCarry G.reverse 1) (4+exitCarry G 0) 10 hGne hVne hTail52
  have hVhead : V.headD 0=G.headD 0%10+3+exitCarry G.reverse 1 := by
    simpa only [Nat.add_zero,Nat.add_assoc] using hVfirst.symm
  have hk := ffba_seven_even_tail_bound G 1 hG (by decide)
  have hGrev := ffba_seven_even_reverse_head G 1 hGne
  have hvactual : V.headD 0=G.headD 0%10+3+
      (G.headD 0+exitCarry G.tail.reverse 1)/10 := by
    simpa only [hGrev] using hVhead
  have hVrange := inner_one_target_range (A.headD 0) (exitCarry A.tail.reverse 1)
    (G.headD 0) (exitCarry G.tail.reverse 1) (V.headD 0)
    hAlo hAhi hq hk hAquot hGhead hvactual
  have hVf : exitCarry V 1=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hQ49 : Q 49=7::8::11::T := by simpa only [hr11] using h49
  have hQ50 : Q 50=15::17::3::B := by simpa only [hx3] using h50
  have hQ51 : Q 51=7::14::11::A := by simpa only [hUshape] using h51
  have hQ52 : Q 52=15::9::3::G := by simpa only [hFshape] using h52
  have hQ53 : Q 53=9::5::13::V := by simpa only [hWshape] using h53
  refine ⟨hKeep,hSixKeep,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
      hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
      hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,
      ht9,ht17,ht13,htdiv,hb,htbRows,hAlo,hAhi,hBRows,
      hGhead,hVhead,hVrange.1,hVrange.2.1,hVrange.2.2,hVf,
      hAB,hGA,hVG,hDE,hCut50actual,hTail50,hCut52actual,hTail52⟩
  · simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht9
  · simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht17
  · simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht13
  · simpa only [hQ53,List.tail_cons,List.headD_cons] using hVrange.1
  · simpa only [hQ53,List.tail_cons,List.headD_cons] using hVrange.2.1

/-- Reuse the complete phase48 factor on the actual earlier word.
The r11/c1 trace supplies T explicitly; no late-head condition is used. -/
theorem seven_eight_eleven_one_earlier_sources
    (Q : Nat → List Nat) (hOne : SevenEightElevenOneFollowingTrace Q)
    (hEven : SevenEvenOpeningTrace Q) (hEight : SevenEightOpeningFacts Q) :
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q := by
  have hOneKeep := hOne
  have hEvenKeep := hEven
  have hEightKeep := hEight
  obtain ⟨t,b,T,E0,B,D0,A0,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,hTshape,_⟩ := hOne
  have hTne : T≠[] := by
    intro hz
    have hh : t::E0=[] := hTshape.symm.trans hz
    cases hh
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,
    h45,h46,h47,h48,h49,hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAP,hKP,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3Actual,hYr0,hRrActual⟩ := hEight
  have hQ49same : 7::h::R=7::8::11::T := h49.symm.trans hQ49
  have h49parts := List.cons.inj (List.cons.inj hQ49same).2
  have hh8 : h=8 := h49parts.1
  have hRshape : R=11::T := h49parts.2
  have hy3 : y=3 := by
    simpa only [h48,List.tail_cons,List.headD_cons] using hy3Actual
  have hDLen : D.length=T.length+1 := by
    have hh : D.length=R.length := hDK.trans hRK.symm
    simpa only [hRshape,List.length_cons] using hh
  have hMap : sevenPhase48Residual (3::D) 14=(8::11::T)++[4] := by
    simpa only [hy3,hh8,hRshape] using hMap48
  have hActual := phase48_eleven_following_lower D T hD hDne hTne hDLen hMap
  obtain ⟨d,E,hDshape,hE,hEne,hELen,hdrows,hTail⟩ := hActual.2
  refine ⟨hOneKeep,hEvenKeep,hEightKeep,d,E,?_,hE,hEne,?_,hdrows,?_⟩
  · simpa only [hy3,hDshape] using h48
  · simpa only [hQ49,List.tail_cons] using hELen
  · simpa only [hQ49,List.tail_cons] using hTail


theorem returning_phase43_seven_eight_eleven_one_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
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
        )) := by
  have hKeep := returning_phase43_seven_eight_eleven_zero_exclusion Q h hsix hp hk7 h8
  have hLeadingParent := hKeep.1.1.1.1.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  have hSix : SevenEightSixRemainingRowsFacts Q := hKeep.1.1.1.2
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hone
  have hNew := seven_eight_eleven_one_following_sources Q hLeading hSix h11 hone
  have hEarlier := seven_eight_eleven_one_earlier_sources Q hNew.2.2.1 hEven hEight
  exact ⟨hNew,hEarlier⟩

theorem returning_phase12_two_second9_seven_eight_eleven_one_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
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
        )) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_zero_exclusion Q h P hrow12 h9 hk7 h8
  have hLeadingParent := hKeep.1.1.1.1.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  have hSix : SevenEightSixRemainingRowsFacts Q := hKeep.1.1.1.2
  have hOpeningParent := hLeadingParent.1.1
  have hEven : SevenEvenOpeningTrace Q := hOpeningParent.2.2.1
  have hEight : SevenEightOpeningFacts Q := hOpeningParent.2.2.2
  refine ⟨hKeep,?_⟩
  intro h11 hone
  have hNew := seven_eight_eleven_one_following_sources Q hLeading hSix h11 hone
  have hEarlier := seven_eight_eleven_one_earlier_sources Q hNew.2.2.1 hEven hEight
  exact ⟨hNew,hEarlier⟩

end PhaseFortyThreeSevenEightElevenOneFollowing
end UniformCapLeftTailDynamics


#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.phase50_three_complete_factor

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.phase52_three_complete_factor

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.seven_eight_eleven_one_following_sources

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.seven_eight_eleven_one_earlier_sources

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.returning_phase43_seven_eight_eleven_one_following

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneFollowing.returning_phase12_two_second9_seven_eight_eleven_one_following
