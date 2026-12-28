import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoTenFourteenFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! Correlated heads of the SAME high-c3 residual words. All full
phase30, phase32 and phase34 maps and their true inlets are retained.
The empty last source tail is discharged separately. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseThirtyFourThirtySixCommonSources PhaseTwentyEightThirtyHighThreeSources
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "high3_residual_twelve_mod" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.twelve_bit_mod))

macro "high3_residual_two_eleven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources.high_two_eleven_sources))

macro "high3_residual_three_twelve" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeSources
    `UniformCapLeftTailDynamics.PhaseTwentyEightThirtyHighThreeSources.aligned_three_twelve_zero_high))

namespace PhaseTwentyEightThirtyHighThreeResidualHeads

private theorem twelve_low_head_choices
    (g r e : Nat) (hg : g≤18) (hr : r≤1)
    (hHead : e=(g+1)%10+(12+(g+r)/10)%10)
    (hE : e=0 ∨ e=1 ∨ e=5 ∨ e=6) :
    (g=2 ∧ e=5) ∨ (g=3 ∧ e=6) ∨
      (g=11 ∧ e=5) ∨ (g=12 ∧ e=6) := by
  have hq : (g+r)/10≤1 := by omega
  rw [high3_residual_twelve_mod ((g+r)/10) hq] at hHead
  by_cases hLow : g<9
  · have hd : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    have hz : (g+r)/10=0 := by omega
    rw [hd,hz] at hHead
    rcases hE with h0 | h1 | h5 | h6
    · omega
    · omega
    · exact Or.inl ⟨by omega,h5⟩
    · exact Or.inr (Or.inl ⟨by omega,h6⟩)
  · by_cases hNine : g=9
    · subst g
      simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
      rcases hE with h0 | h1 | h5 | h6 <;> omega
    · have hd : (g+1)%10=g+1-10 := by omega
      have ho : (g+r)/10=1 := by omega
      rw [hd,ho] at hHead
      rcases hE with h0 | h1 | h5 | h6
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,h5⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,h6⟩))

private theorem late_source_rows
    (b t g r e : Nat) (hb : b≤18) (ht : t≤1) (hg : g≤18) (hr : r≤1)
    (hPort : (b+t)/10=1) (hG : g=b%10+(b+t)%10)
    (hHead : e=(g+1)%10+(12+(g+r)/10)%10)
    (hE : e=0 ∨ e=1 ∨ e=5 ∨ e=6) :
    (b=11 ∧ t=0 ∧ e=5) ∨ (b=11 ∧ t=1 ∧ e=6) ∨
      (b=15 ∧ t=1 ∧ e=5) ∨ (b=16 ∧ t=0 ∧ e=6) := by
  rcases twelve_low_head_choices g r e hg hr hHead hE with h2 | h3 | h11 | h12
  · rcases high3_residual_two_eleven b t g hb ht hPort hG (Or.inl h2.1) with h | h
    · exact Or.inl ⟨h.1,h.2.1,h2.2⟩
    · omega
  · rcases high3_residual_three_twelve b t g hb ht hPort hG.symm (Or.inl h3.1) with h | h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1,h3.2⟩)
    · omega
  · rcases high3_residual_two_eleven b t g hb ht hPort hG (Or.inr h11.1) with h | h
    · omega
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1,h11.2⟩))
  · rcases high3_residual_three_twelve b t g hb ht hPort hG.symm (Or.inr h12.1) with h | h
    · omega
    · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1,h12.2⟩))

private theorem phase32_head_rows
    (p a v z b : Nat) (hp : p≤18) (ha : a≤1) (hz : z≤1)
    (hPort : (p+a)/10=1) (hV : v=p%10+(p+a)%10)
    (hVr : (v+z)/10=0)
    (hHead : b=(v+1)%10+9) (hB : b=11 ∨ b=15 ∨ b=16) :
    (p=10 ∧ a=1 ∧ b=11) ∨
      (p=12 ∧ a=1 ∧ b=15) ∨ (p=13 ∧ a=0 ∧ b=16) := by
  have hp9 : 9≤p := by omega
  have hv : v≤9 := by omega
  by_cases hNine : p=9
  · subst p
    have ha1 : a=1 := by omega
    subst a
    have hv9 : v=9 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hV
    rw [hv9] at hHead
    simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
    rcases hB with h11 | h15 | h16 <;> omega
  · have hFirst : p%10=p-10 := by omega
    have hSecond : (p+a)%10=p+a-10 := by omega
    rw [hFirst,hSecond] at hV
    have hv8 : v≤8 := by
      by_contra hBad
      have hv9 : v=9 := by omega
      rw [hv9] at hHead
      simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
      rcases hB with h11 | h15 | h16 <;> omega
    have hd : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd] at hHead
    rcases hB with h11 | h15 | h16
    · exact Or.inl ⟨by omega,by omega,h11⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,h15⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega,h16⟩)

private theorem phase30_source_rows
    (s r l c p : Nat) (hs : s≤18) (hr : r≤1) (hl : l≤18) (hc : c≤1)
    (hPort : (s+r)/10=1)
    (hL : l=(s+1)%10+(s+r)%10)
    (hHead : p=l%10+5+(l+c)/10)
    (hP : p=10 ∨ p=12 ∨ p=13) :
    (s=12 ∧ r=0 ∧ l=5 ∧ p=10) ∨
      (s=13 ∧ r=0 ∧ l=7 ∧ p=12) ∨
      (s=13 ∧ r=1 ∧ l=8 ∧ p=13) ∨
      (s=16 ∧ r=1 ∧ l=14 ∧ p=10) ∨
      (s=17 ∧ r=1 ∧ l=16 ∧ p=12) ∨
      (s=18 ∧ r=0 ∧ l=17 ∧ p=13) := by
  have hs9 : 9≤s := by omega
  by_cases hNine : s=9
  · subst s
    have hr1 : r=1 := by omega
    subst r
    have hl0 : l=0 := by
      simpa only [Nat.reduceAdd,Nat.reduceMod] using hL
    subst l
    have hq0 : c/10=0 := by omega
    simp only [Nat.zero_mod,Nat.zero_add,hq0,Nat.add_zero] at hHead
    rcases hP with h10 | h12 | h13 <;> omega
  · have hFirst : (s+1)%10=s+1-10 := by omega
    have hSecond : (s+r)%10=s+r-10 := by omega
    rw [hFirst,hSecond] at hL
    have hq : (l+c)/10≤1 := by omega
    have hqCases : (l+c)/10=0 ∨ (l+c)/10=1 := by omega
    rcases hqCases with hq0 | hq1
    · have hMod : l%10=l := Nat.mod_eq_of_lt (by omega)
      rw [hMod,hq0] at hHead
      rcases hP with h10 | h12 | h13
      · exact Or.inl ⟨by omega,by omega,by omega,h10⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,h12⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,h13⟩))
    · have hl9 : 9≤l := by omega
      by_cases hlNine : l=9
      · subst l
        simp only [Nat.reduceMod,hq1] at hHead
        rcases hP with h10 | h12 | h13 <;> omega
      · have hMod : l%10=l-10 := by omega
        rw [hMod,hq1] at hHead
        rcases hP with h10 | h12 | h13
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,h10⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,h12⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,h13⟩))))

private theorem singleton_source_impossible
    (s l p a b : Nat) (L P1 : List Nat)
    (hSource :
      (s=12 ∧ (1:Nat)=0 ∧ l=5 ∧ p=10) ∨
      (s=13 ∧ (1:Nat)=0 ∧ l=7 ∧ p=12) ∨
      (s=13 ∧ (1:Nat)=1 ∧ l=8 ∧ p=13) ∨
      (s=16 ∧ (1:Nat)=1 ∧ l=14 ∧ p=10) ∨
      (s=17 ∧ (1:Nat)=1 ∧ l=16 ∧ p=12) ∨
      (s=18 ∧ (1:Nat)=0 ∧ l=17 ∧ p=13))
    (hMiddle : (p=10 ∧ a=1 ∧ b=11) ∨
      (p=12 ∧ a=1 ∧ b=15) ∨ (p=13 ∧ a=0 ∧ b=16))
    (hLword : L=aligned [s] 1 1)
    (hPword : phase36Scan L 0 (5+exitCarry L.reverse 0)=p::P1)
    (ha : a=exitCarry P1.reverse 0) : False := by
  rcases hSource with h12 | h13low | h13 | h16 | h17 | h18
  · exact (by decide : (1:Nat)≠0) h12.2.1
  · exact (by decide : (1:Nat)≠0) h13low.2.1
  · rcases h13 with ⟨rfl,hr,hl,rfl⟩
    have hL8 : L=[8] := hLword
    rw [hL8] at hPword
    change [13,10]=13::P1 at hPword
    have hP1 : P1=[10] := (List.cons.inj hPword).2.symm
    have ha1 : a=1 := by simpa only [hP1] using ha
    rcases hMiddle with h10 | h12 | h13 <;> omega
  · rcases h16 with ⟨rfl,hr,hl,rfl⟩
    have hL14 : L=[14] := hLword
    rw [hL14] at hPword
    change [10,7]=10::P1 at hPword
    have hP1 : P1=[7] := (List.cons.inj hPword).2.symm
    have ha0 : a=0 := by simpa only [hP1] using ha
    rcases hMiddle with h10 | h12 | h13 <;> omega
  · rcases h17 with ⟨rfl,hr,hl,rfl⟩
    have hL16 : L=[16] := hLword
    rw [hL16] at hPword
    change [12,9]=12::P1 at hPword
    have hP1 : P1=[9] := (List.cons.inj hPword).2.symm
    have ha0 : a=0 := by simpa only [hP1] using ha
    rcases hMiddle with h10 | h12 | h13 <;> omega
  · exact (by decide : (1:Nat)≠0) h18.2.1

def HighThreeResidualHeadActual
    (S L P V B F E : List Nat) : Prop :=
  ∃ s S1 l L1 p P1 v V1 b B1 g F1 e E1,
    S=s::S1 ∧ L=l::L1 ∧ P=p::P1 ∧ V=v::V1 ∧
    B=b::B1 ∧ F=g::F1 ∧ E=e::E1 ∧
    bounded S1 ∧ bounded L1 ∧ bounded P1 ∧ bounded V1 ∧
    bounded B1 ∧ bounded F1 ∧ bounded E1 ∧ S1≠[] ∧
    L1=aligned S1 ((s+1)/10) 1 ∧
    V1=aligned P1 (p/10) 0 ∧ F1=aligned B1 (b/10) 1 ∧
    phase36Scan L1 (l/10) ((l+exitCarry L1.reverse 0)%10)=P1 ∧
    phase32AfterSecond V1 v ((v+1)/10)=B1++[16] ∧
    paddedScan F1 ((g+1)/10) 1 ((g+exitCarry F1.reverse 1)%10) 4=E1++[10] ∧
    ((s=12 ∧ exitCarry S1.reverse 1=0 ∧ l=5 ∧ p=10) ∨
      (s=13 ∧ exitCarry S1.reverse 1=0 ∧ l=7 ∧ p=12) ∨
      (s=13 ∧ exitCarry S1.reverse 1=1 ∧ l=8 ∧ p=13) ∨
      (s=16 ∧ exitCarry S1.reverse 1=1 ∧ l=14 ∧ p=10) ∨
      (s=17 ∧ exitCarry S1.reverse 1=1 ∧ l=16 ∧ p=12) ∨
      (s=18 ∧ exitCarry S1.reverse 1=0 ∧ l=17 ∧ p=13)) ∧
    ((p=10 ∧ exitCarry P1.reverse 0=1 ∧ b=11) ∨
      (p=12 ∧ exitCarry P1.reverse 0=1 ∧ b=15) ∨
      (p=13 ∧ exitCarry P1.reverse 0=0 ∧ b=16)) ∧
    ((b=11 ∧ exitCarry B1.reverse 1=0 ∧ e=5) ∨
      (b=11 ∧ exitCarry B1.reverse 1=1 ∧ e=6) ∨
      (b=15 ∧ exitCarry B1.reverse 1=1 ∧ e=5) ∨
      (b=16 ∧ exitCarry B1.reverse 1=0 ∧ e=6))

theorem high_three_residual_head_sources
    (S L P V B F E : List Nat)
    (hS : bounded S) (hL : bounded L) (hP : bounded P) (hV : bounded V)
    (hB : bounded B) (hF : bounded F) (hE : bounded E)
    (hSne : S≠[]) (hEne : E≠[])
    (hSr : exitCarry S.reverse 1=1) (hPr : exitCarry P.reverse 0=1)
    (hVr : exitCarry V.reverse 0=0) (hBr : exitCarry B.reverse 1=1)
    (hLword : L=aligned S 1 1)
    (hPword : phase36Scan L 0 (5+exitCarry L.reverse 0)=P)
    (hVword : V=aligned P 0 0)
    (hBword : phase32AfterSecond V 9 1=B++[16])
    (hFword : F=aligned B 0 1)
    (hEword : paddedScan F 1 1 ((12+exitCarry F.reverse 1)%10) 4=E++[10])
    (hEheads : E.headD 0=0 ∨ E.headD 0=1 ∨ E.headD 0=5 ∨ E.headD 0=6) :
    L=aligned S 1 1 ∧ phase36Scan L 0 (5+exitCarry L.reverse 0)=P ∧
      V=aligned P 0 0 ∧ phase32AfterSecond V 9 1=B++[16] ∧
      F=aligned B 0 1 ∧
      paddedScan F 1 1 ((12+exitCarry F.reverse 1)%10) 4=E++[10] ∧
      HighThreeResidualHeadActual S L P V B F E := by
  have hPne : P≠[] := by
    intro hNil
    have hBad : (0:Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hPr
    exact (by decide : (0:Nat)≠1) hBad
  have hBne : B≠[] := by
    intro hNil
    have hFnil : F=[] := by
      simpa only [hNil,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left] using hFword
    have hBad : ([8] : List Nat)=E++[10] := by
      simpa only [hFnil,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceMod] using hEword
    cases E with
    | nil =>
      have hEq : (8:Nat)=10 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun A : List Nat => A.headD 0) hBad
      exact (by decide : (8:Nat)≠10) hEq
    | cons e E1 =>
      have hTail : ([] : List Nat)=E1++[10] := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hBad
      exact List.cons_ne_nil 10 [] (List.append_eq_nil.mp hTail.symm).2
  obtain ⟨s,S1,rfl⟩ := List.exists_cons_of_ne_nil hSne
  obtain ⟨p,P1,rfl⟩ := List.exists_cons_of_ne_nil hPne
  obtain ⟨b,B1,rfl⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨e,E1,rfl⟩ := List.exists_cons_of_ne_nil hEne
  have hs : s≤18 := hS s List.mem_cons_self
  have hp : p≤18 := hP p List.mem_cons_self
  have hb : b≤18 := hB b List.mem_cons_self
  have hS1 : bounded S1 := fun x hx => hS x (List.mem_cons_of_mem s hx)
  have hP1 : bounded P1 := fun x hx => hP x (List.mem_cons_of_mem p hx)
  have hB1 : bounded B1 := fun x hx => hB x (List.mem_cons_of_mem b hx)
  have hE1 : bounded E1 := fun x hx => hE x (List.mem_cons_of_mem e hx)
  have hr : exitCarry S1.reverse 1≤1 :=
    exit_bound S1.reverse 1 (by decide)
      (fun x hx => hS1 x (List.mem_reverse.mp hx))
  have ha : exitCarry P1.reverse 0≤1 :=
    exit_bound P1.reverse 0 (by decide)
      (fun x hx => hP1 x (List.mem_reverse.mp hx))
  have ht : exitCarry B1.reverse 1≤1 :=
    exit_bound B1.reverse 1 (by decide)
      (fun x hx => hB1 x (List.mem_reverse.mp hx))
  let l := (s+1)%10+(s+exitCarry S1.reverse 1)%10
  let L1 := aligned S1 ((s+1)/10) 1
  let v := p%10+(p+exitCarry P1.reverse 0)%10
  let V1 := aligned P1 (p/10) 0
  let g := b%10+(b+exitCarry B1.reverse 1)%10
  let F1 := aligned B1 (b/10) 1
  have hLshape : L=l::L1 := by simpa only [aligned_cons,l,L1] using hLword
  have hVshape : V=v::V1 := by
    simpa only [aligned_cons,Nat.add_zero,v,V1] using hVword
  have hFshape : F=g::F1 := by
    simpa only [aligned_cons,Nat.add_zero,g,F1] using hFword
  have hl : l≤18 := hL l (by rw [hLshape]; exact List.mem_cons_self)
  have hg : g≤18 := hF g (by rw [hFshape]; exact List.mem_cons_self)
  have hL1 : bounded L1 := fun x hx =>
    hL x (by rw [hLshape]; exact List.mem_cons_of_mem l hx)
  have hV1 : bounded V1 := fun x hx =>
    hV x (by rw [hVshape]; exact List.mem_cons_of_mem v hx)
  have hF1 : bounded F1 := fun x hx =>
    hF x (by rw [hFshape]; exact List.mem_cons_of_mem g hx)
  have hc : exitCarry L1.reverse 0≤1 :=
    exit_bound L1.reverse 0 (by decide)
      (fun x hx => hL1 x (List.mem_reverse.mp hx))
  have hz : exitCarry V1.reverse 0≤1 :=
    exit_bound V1.reverse 0 (by decide)
      (fun x hx => hV1 x (List.mem_reverse.mp hx))
  have hq : exitCarry F1.reverse 1≤1 :=
    exit_bound F1.reverse 1 (by decide)
      (fun x hx => hF1 x (List.mem_reverse.mp hx))
  have hSport : (s+exitCarry S1.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
  have hPport : (p+exitCarry P1.reverse 0)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
  have hBport : (b+exitCarry B1.reverse 1)/10=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
  have hVport : (v+exitCarry V1.reverse 0)/10=0 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry] using hVr
  have hPmap :
      (l%10+(5+exitCarry L.reverse 0))::
        phase36Scan L1 (l/10) ((l+exitCarry L1.reverse 0)%10)=p::P1 := by
    simpa only [hLshape,phase36_scan_cons,Nat.add_zero] using hPword
  have hPpair := List.cons.inj hPmap
  have hPhead : p=l%10+5+(l+exitCarry L1.reverse 0)/10 := by
    simpa only [hLshape,List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
      using hPpair.1.symm
  have hBmap :
      ((v+1)%10+(9+(v+exitCarry V1.reverse 0)/10)%10)::
        phase32AfterSecond V1 v ((v+1)/10)=b::(B1++[16]) := by
    simpa only [hVshape,phase32_after_second_cons,List.cons_append] using hBword
  have hBpair := List.cons.inj hBmap
  have hBhead : b=(v+1)%10+9 := by
    simpa only [hVport,Nat.add_zero,Nat.reduceMod] using hBpair.1.symm
  have hEmap :
      ((g+1)%10+(12+(g+exitCarry F1.reverse 1)/10)%10)::
        paddedScan F1 ((g+1)/10) 1 ((g+exitCarry F1.reverse 1)%10) 4=e::(E1++[10]) := by
    simpa only [hFshape,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.cons_append] using hEword
  have hEpair := List.cons.inj hEmap
  have hEchoices : e=0 ∨ e=1 ∨ e=5 ∨ e=6 := by
    simpa only [List.headD_cons] using hEheads
  have hLate := late_source_rows b (exitCarry B1.reverse 1) g
    (exitCarry F1.reverse 1) e hb ht hg hq hBport rfl hEpair.1.symm hEchoices
  have hBchoices : b=11 ∨ b=15 ∨ b=16 := by
    rcases hLate with h0 | h1 | h2 | h3
    · exact Or.inl h0.1
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3.1)
  have hMiddle := phase32_head_rows p (exitCarry P1.reverse 0) v
    (exitCarry V1.reverse 0) b hp ha hz hPport rfl hVport hBhead hBchoices
  have hPchoices : p=10 ∨ p=12 ∨ p=13 := by
    rcases hMiddle with h10 | h12 | h13
    · exact Or.inl h10.1
    · exact Or.inr (Or.inl h12.1)
    · exact Or.inr (Or.inr h13.1)
  have hSource := phase30_source_rows s (exitCarry S1.reverse 1) l
    (exitCarry L1.reverse 0) p hs hr hl hc hSport rfl hPhead hPchoices
  have hS1ne : S1≠[] := by
    intro hNil
    have hSingleton : L=aligned [s] 1 1 := by
      simpa only [hNil] using hLword
    exact singleton_source_impossible s l p (exitCarry P1.reverse 0) b L P1
      (by simpa only [hNil,List.reverse_nil,exitCarry] using hSource)
      hMiddle hSingleton hPword rfl
  refine ⟨hLword,hPword,hVword,hBword,hFword,hEword,?_⟩
  exact ⟨s,S1,l,L1,p,P1,v,V1,b,B1,g,F1,e,E1,
    rfl,hLshape,rfl,hVshape,rfl,hFshape,rfl,
    hS1,hL1,hP1,hV1,hB1,hF1,hE1,hS1ne,
    rfl,rfl,rfl,hPpair.2,hBpair.2,hEpair.2,hSource,hMiddle,hLate⟩

#print axioms high_three_residual_head_sources

end PhaseTwentyEightThirtyHighThreeResidualHeads
end UniformCapLeftTailDynamics
