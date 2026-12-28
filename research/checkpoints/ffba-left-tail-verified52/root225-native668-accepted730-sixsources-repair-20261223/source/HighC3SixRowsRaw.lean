import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightThirtyHighThreeResidualHeads

/-! A complete phase30 residual at defect8 is incompatible with the
same phase32 residual at predecessor6 and a zero reflected output port.
The empty phase30 source retains its terminal2. The phase32 word retains
its terminal16. This removes only the two p13/b16 residual rows.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseThirtyTwoTenFourteenFollowing
open PhaseTwentyEightThirtyHighThreeResidualHeads
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoHighThreeThirteenObstruction

private theorem seven_nine_six_cell_impossible
    (a r v q b : Nat) (ha7 : 7≤a) (ha9 : a≤9)
    (hr : r≤1) (hq : q≤1) (hb9 : b≤9)
    (hZero : (a+r)/10=0)
    (hV : v=(a+1)%10+(a+r)%10)
    (hHead : b=v%10+(6+(v+q)/10)%10) : False := by
  have haCases : a=7 ∨ a=8 ∨ a=9 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases haCases with rfl | rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    rcases hqCases with rfl | rfl
  all_goals
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hZero hV
  all_goals
    subst v
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hHead
    omega

private theorem eight_seventeen_defect
    (l r : Nat) (hr : r≤1) (hl : l=8 ∨ l=17) :
    l/10≤1 ∧ (l+r)%10+l/10=8+r := by
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hl with rfl | rfl <;> rcases hrCases with rfl | rfl <;> decide

theorem phase36_eight_phase32_six_zero_impossible
    (L P V B : List Nat) (i p : Nat)
    (hP : bounded P) (hV : bounded V) (hi : i≤1)
    (hState : p+i=8+exitCarry L.reverse 0)
    (hPword : phase36Scan L i p=P)
    (hPr : exitCarry P.reverse 0=0)
    (hVword : V=aligned P 1 0)
    (hBword : phase32AfterSecond V 6 0=B++[16])
    (hBr : exitCarry B.reverse 1=0) : False := by
  cases L with
  | nil =>
    have hState0 : p+i=8 := by
      simpa only [List.reverse_nil,exitCarry,Nat.add_zero] using hState
    have hPshape : P=[2+i+p] := by
      simpa only [phase36Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left]
        using hPword.symm
    have hPort : (2+i+p)/10=0 := by
      simpa only [hPshape,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.add_zero] using hPr
    omega
  | cons g G =>
    let a := (g+i)%10+p
    let A := phase36Scan G ((g+i)/10) ((g+exitCarry G.reverse 0)%10)
    have hPshape : P=a::A := by
      simpa only [phase36_scan_cons,a,A] using hPword.symm
    have hA : bounded A := fun x hx =>
      hP x (by rw [hPshape]; exact List.mem_cons_of_mem a hx)
    have hr : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hPort : (a+exitCarry A.reverse 0)/10=0 := by
      simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hPr
    have hp7 : 7≤p := by omega
    have ha7 : 7≤a := by
      dsimp [a]
      omega
    have ha9 : a≤9 := by omega
    have hBne : B≠[] := by
      intro hNil
      have hBad : (1:Nat)=0 := by
        simpa only [hNil,List.reverse_nil,exitCarry] using hBr
      exact (by decide : (1:Nat)≠0) hBad
    obtain ⟨b,T,rfl⟩ := List.exists_cons_of_ne_nil hBne
    have hBport : (b+exitCarry T.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hBr
    have hb9 : b≤9 := by omega
    let v := (a+1)%10+(a+exitCarry A.reverse 0)%10
    let W := aligned A ((a+1)/10) 0
    have hVshape : V=v::W := by
      simpa only [hPshape,aligned_cons,v,W] using hVword
    have hW : bounded W := fun x hx =>
      hV x (by rw [hVshape]; exact List.mem_cons_of_mem v hx)
    have hq : exitCarry W.reverse 0≤1 :=
      exit_bound W.reverse 0 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
    have hHead : b=v%10+(6+(v+exitCarry W.reverse 0)/10)%10 := by
      simpa only [hVshape,phase32_after_second_cons,List.cons_append,
        List.headD_cons,Nat.add_zero] using
        (congrArg (fun X : List Nat => X.headD 0) hBword).symm
    exact seven_nine_six_cell_impossible a (exitCarry A.reverse 0) v
      (exitCarry W.reverse 0) b ha7 ha9 hr hq hb9 hPort rfl hHead

theorem high_three_residual_thirteen_impossible
    (S L P V B F E : List Nat)
    (hVword : V=aligned P 0 0)
    (hActual : HighThreeResidualHeadActual S L P V B F E)
    (hThirteen : P.headD 0=13) : False := by
  obtain ⟨s,S1,l,L1,p,P1,v,V1,b,B1,g,F1,e,E1,
    hSshape,hLshape,hPshape,hVshape,hBshape,hFshape,hEshape,
    hS1,hL1,hP1,hV1,hB1,hF1,hE1,hS1ne,
    hL1word,hV1word,hF1word,hP1map,hB1map,hE1map,
    hSourceRows,hMiddleRows,hLateRows⟩ := hActual
  have hp : p=13 := by
    simpa only [hPshape,List.headD_cons] using hThirteen
  subst p
  have hLow : l=8 ∨ l=17 := by
    rcases hSourceRows with h12 | h13low | h13high | h16 | h17 | h18
    · exact False.elim ((by decide : (13:Nat)≠10) h12.2.2.2)
    · exact False.elim ((by decide : (13:Nat)≠12) h13low.2.2.2)
    · exact Or.inl h13high.2.2.1
    · exact False.elim ((by decide : (13:Nat)≠10) h16.2.2.2)
    · exact False.elim ((by decide : (13:Nat)≠12) h17.2.2.2)
    · exact Or.inr h18.2.2.1
  have hMiddle : exitCarry P1.reverse 0=0 ∧ b=16 := by
    rcases hMiddleRows with h10 | h12 | h13
    · exact False.elim ((by decide : (13:Nat)≠10) h10.1)
    · exact False.elim ((by decide : (13:Nat)≠12) h12.1)
    · exact h13.2
  have hBzero : exitCarry B1.reverse 1=0 := by
    rcases hLateRows with h11zero | h11one | h15 | h16
    · exact False.elim ((by decide : (16:Nat)≠11)
        (hMiddle.2.symm.trans h11zero.1))
    · exact False.elim ((by decide : (16:Nat)≠11)
        (hMiddle.2.symm.trans h11one.1))
    · exact False.elim ((by decide : (16:Nat)≠15)
        (hMiddle.2.symm.trans h15.1))
    · exact h16.2.1
  have hv : v=6 := by
    simpa only [hPshape,hVshape,aligned_cons,Nat.add_zero,hMiddle.1,
      List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using
      congrArg (fun X : List Nat => X.headD 0) hVword
  have hr : exitCarry L1.reverse 0≤1 :=
    exit_bound L1.reverse 0 (by decide)
      (fun x hx => hL1 x (List.mem_reverse.mp hx))
  have hState := eight_seventeen_defect l (exitCarry L1.reverse 0) hr hLow
  have hVtail : V1=aligned P1 1 0 := by
    simpa only [Nat.reduceDiv] using hV1word
  have hBtail : phase32AfterSecond V1 6 0=B1++[16] := by
    simpa only [hv,Nat.reduceAdd,Nat.reduceDiv] using hB1map
  exact phase36_eight_phase32_six_zero_impossible L1 P1 V1 B1
    (l/10) ((l+exitCarry L1.reverse 0)%10)
    hP1 hV1 hState.1 hState.2 hP1map hMiddle.1 hVtail hBtail hBzero

def HighThreeResidualStrictHeads (S P B E : List Nat) : Prop :=
  ((S.headD 0=12 ∧ exitCarry S.tail.reverse 1=0 ∧ P.headD 0=10) ∨
    (S.headD 0=13 ∧ exitCarry S.tail.reverse 1=0 ∧ P.headD 0=12) ∨
    (S.headD 0=16 ∧ exitCarry S.tail.reverse 1=1 ∧ P.headD 0=10) ∨
    (S.headD 0=17 ∧ exitCarry S.tail.reverse 1=1 ∧ P.headD 0=12)) ∧
  ((P.headD 0=10 ∧ exitCarry P.tail.reverse 0=1 ∧ B.headD 0=11) ∨
    (P.headD 0=12 ∧ exitCarry P.tail.reverse 0=1 ∧ B.headD 0=15)) ∧
  ((B.headD 0=11 ∧ exitCarry B.tail.reverse 1=0 ∧ E.headD 0=5) ∨
    (B.headD 0=11 ∧ exitCarry B.tail.reverse 1=1 ∧ E.headD 0=6) ∨
    (B.headD 0=15 ∧ exitCarry B.tail.reverse 1=1 ∧ E.headD 0=5))

theorem high_three_residual_strict_heads
    (S L P V B F E : List Nat)
    (hVword : V=aligned P 0 0)
    (hActual : HighThreeResidualHeadActual S L P V B F E) :
    HighThreeResidualHeadActual S L P V B F E ∧
      P.headD 0≠13 ∧ HighThreeResidualStrictHeads S P B E := by
  have hSaved := hActual
  have hNot13 : P.headD 0≠13 :=
    fun h13 => high_three_residual_thirteen_impossible S L P V B F E hVword hSaved h13
  obtain ⟨s,S1,l,L1,p,P1,v,V1,b,B1,g,F1,e,E1,
    hSshape,hLshape,hPshape,hVshape,hBshape,hFshape,hEshape,
    hS1,hL1,hP1,hV1,hB1,hF1,hE1,hS1ne,
    hL1word,hV1word,hF1word,hP1map,hB1map,hE1map,
    hSourceRows,hMiddleRows,hLateRows⟩ := hActual
  have hpNot13 : p≠13 := by
    simpa only [hPshape,List.headD_cons] using hNot13
  have hSourceFour :
      (s=12 ∧ exitCarry S1.reverse 1=0 ∧ p=10) ∨
      (s=13 ∧ exitCarry S1.reverse 1=0 ∧ p=12) ∨
      (s=16 ∧ exitCarry S1.reverse 1=1 ∧ p=10) ∨
      (s=17 ∧ exitCarry S1.reverse 1=1 ∧ p=12) := by
    rcases hSourceRows with h12 | h13low | h13high | h16 | h17 | h18
    · exact Or.inl ⟨h12.1,h12.2.1,h12.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h13low.1,h13low.2.1,h13low.2.2.2⟩)
    · exact False.elim (hpNot13 h13high.2.2.2)
    · exact Or.inr (Or.inr (Or.inl ⟨h16.1,h16.2.1,h16.2.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h17.1,h17.2.1,h17.2.2.2⟩))
    · exact False.elim (hpNot13 h18.2.2.2)
  have hMiddleTwo :
      (p=10 ∧ exitCarry P1.reverse 0=1 ∧ b=11) ∨
      (p=12 ∧ exitCarry P1.reverse 0=1 ∧ b=15) := by
    rcases hMiddleRows with h10 | h12 | h13
    · exact Or.inl h10
    · exact Or.inr h12
    · exact False.elim (hpNot13 h13.1)
  have hbNot16 : b≠16 := by
    intro hb16
    rcases hMiddleTwo with h10 | h12
    · exact (by decide : (16:Nat)≠11) (hb16.symm.trans h10.2.2)
    · exact (by decide : (16:Nat)≠15) (hb16.symm.trans h12.2.2)
  have hLateThree :
      (b=11 ∧ exitCarry B1.reverse 1=0 ∧ e=5) ∨
      (b=11 ∧ exitCarry B1.reverse 1=1 ∧ e=6) ∨
      (b=15 ∧ exitCarry B1.reverse 1=1 ∧ e=5) := by
    rcases hLateRows with h11zero | h11one | h15 | h16
    · exact Or.inl h11zero
    · exact Or.inr (Or.inl h11one)
    · exact Or.inr (Or.inr h15)
    · exact False.elim (hbNot16 h16.1)
  refine ⟨hSaved,hNot13,?_,?_,?_⟩
  · simpa only [hSshape,hPshape,List.headD_cons,List.tail_cons] using hSourceFour
  · simpa only [hPshape,hBshape,List.headD_cons,List.tail_cons] using hMiddleTwo
  · simpa only [hBshape,hEshape,List.headD_cons,List.tail_cons] using hLateThree

#print axioms phase36_eight_phase32_six_zero_impossible
#print axioms high_three_residual_thirteen_impossible
#print axioms high_three_residual_strict_heads

end PhaseThirtyThirtyTwoHighThreeThirteenObstruction
end UniformCapLeftTailDynamics
