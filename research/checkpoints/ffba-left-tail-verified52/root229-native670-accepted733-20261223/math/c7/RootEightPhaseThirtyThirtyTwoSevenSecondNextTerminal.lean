import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondTailSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
import Lean.PrivateName

/-! The next complete phase34 cut restricts the same c7 suffix B.
The whole existing physical trace remains present, including its actual
K/H/P1 witnesses and both r cases. This is a necessary terminal restriction,
not an exclusion of the whole r=1 branch. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyTwoPrefix
open PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThirtyTwoSevenSecondTailSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_next34_full_zip_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.full_zip_last))
macro "c7_next34_split_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.split_last))

namespace PhaseThirtyThirtyTwoSevenSecondNextTerminal

theorem c7_next34_terminal_equation (A E : List Nat) (a : Nat)
    (hmap : phase34Prefix (A++[a])=E++[10]) :
    4+exitCarry (A++[a]) 1+(a+1)%10=10 := by
  have hh := congrArg (fun X : List Nat => X.getLastD 0) hmap
  simpa only [phase34Prefix,c7_next34_full_zip_last,List.getLastD_concat] using hh

abbrev C7SameBTerminalRows (Q : Nat → List Nat) (B : List Nat) : Prop :=
  (∃ C u, bounded C ∧ B=C++[12] ∧ exitCarry C 1=0 ∧
    Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[5] ∧
    exitCarry (Q 34) 1=0) ∨
  (∃ C u, bounded C ∧ B=C++[16] ∧ exitCarry C 1=1 ∧
    Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[14] ∧
    exitCarry (Q 34) 1=1)

theorem c7_same_B_next34_terminal_sources
    (Q : Nat → List Nat) (B : List Nat)
    (hTerm : Phase33TwelveTerminalTrace Q)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B)
    (hMap : phase34Prefix (Q 34)=Q 35++[10]) :
    C7SameBTerminalRows Q B := by
  obtain ⟨T,hQ33,hT,hTr,hTf,hTerms⟩ := hTerm
  obtain ⟨b,K33,u,L33,s,J,G,hTword,hK,hKne,hLword,hL,h34,h35,
    hJ,hJne,hRows,hKf,hJf,h36,h37,hG,hGne,hGtailne,hGhead,
    hGlo,hGhi,hGr,hNine,hCut34,hCut36,hJK,hGJ,hKt,hJt,hKlen,hJlen⟩ := hTerms
  have hJoin : 12::b::K33=12::9::10::18::17::14::7::11::B :=
    (hQ33.trans (congrArg (List.cons 12) hTword)).symm.trans h33
  have hKword : K33=10::18::17::14::7::11::B := by
    simpa only [List.tail_cons] using
      congrArg (fun X : List Nat => X.tail.tail) hJoin
  rcases hKt with ⟨A,hA,hKa,hCarry,hLend⟩ | ⟨A,hA,hKa,hCarry,hLend⟩
  · have hBne : B≠[] := by
      intro hNil
      have hBad : (11:Nat)=12 := by
        simpa only [hNil,List.getLastD_concat,List.getLastD_cons,List.getLastD_nil] using
          congrArg (fun X : List Nat => X.getLastD 0) (hKword.symm.trans hKa)
      exact (by decide : (11:Nat)≠12) hBad
    obtain ⟨C,a,hB⟩ := c7_next34_split_last B hBne
    have hKsplit : K33=(10::18::17::14::7::11::C)++[a] := by
      rw [hKword,hB]
      rfl
    have hSame := hKsplit.symm.trans hKa
    have ha : a=12 := by
      simpa only [List.getLastD_concat] using
        congrArg (fun X : List Nat => X.getLastD 0) hSame
    have hPrefix : (10::18::17::14::7::11::C)=A := by
      simpa only [List.dropLast_concat] using congrArg List.dropLast hSame
    have hC : bounded C := by
      intro x hx
      apply hA x
      rw [←hPrefix]
      exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 18
        (List.mem_cons_of_mem 17 (List.mem_cons_of_mem 14
          (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 11 hx)))))
    have hCf : exitCarry C 1=0 := by
      simpa only [←hPrefix,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCarry
    have hQ34 : Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[5] := by
      rw [h34,hLend,←hPrefix]
      rfl
    have hLast := c7_next34_terminal_equation
      (5::u::aligned (10::18::17::14::7::11::C) 1 1) (Q 35) 5
      (by simpa only [hQ34] using hMap)
    have hForward : exitCarry (Q 34) 1=0 := by
      rw [←hQ34] at hLast
      simp only [Nat.reduceAdd,Nat.reduceMod] at hLast
      have hCancel : 10+exitCarry (Q 34) 1=10+0 :=
        (Nat.add_right_comm 4 (exitCarry (Q 34) 1) 6).symm.trans hLast
      exact Nat.add_left_cancel hCancel
    exact Or.inl ⟨C,u,hC,by simpa only [ha] using hB,hCf,hQ34,hForward⟩
  · have hBne : B≠[] := by
      intro hNil
      have hBad : (11:Nat)=16 := by
        simpa only [hNil,List.getLastD_concat,List.getLastD_cons,List.getLastD_nil] using
          congrArg (fun X : List Nat => X.getLastD 0) (hKword.symm.trans hKa)
      exact (by decide : (11:Nat)≠16) hBad
    obtain ⟨C,a,hB⟩ := c7_next34_split_last B hBne
    have hKsplit : K33=(10::18::17::14::7::11::C)++[a] := by
      rw [hKword,hB]
      rfl
    have hSame := hKsplit.symm.trans hKa
    have ha : a=16 := by
      simpa only [List.getLastD_concat] using
        congrArg (fun X : List Nat => X.getLastD 0) hSame
    have hPrefix : (10::18::17::14::7::11::C)=A := by
      simpa only [List.dropLast_concat] using congrArg List.dropLast hSame
    have hC : bounded C := by
      intro x hx
      apply hA x
      rw [←hPrefix]
      exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 18
        (List.mem_cons_of_mem 17 (List.mem_cons_of_mem 14
          (List.mem_cons_of_mem 7 (List.mem_cons_of_mem 11 hx)))))
    have hCf : exitCarry C 1=1 := by
      simpa only [←hPrefix,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCarry
    have hQ34 : Q 34=(5::u::aligned (10::18::17::14::7::11::C) 1 1)++[14] := by
      rw [h34,hLend,←hPrefix]
      rfl
    have hLast := c7_next34_terminal_equation
      (5::u::aligned (10::18::17::14::7::11::C) 1 1) (Q 35) 14
      (by simpa only [hQ34] using hMap)
    have hForward : exitCarry (Q 34) 1=1 := by
      rw [←hQ34] at hLast
      simp only [Nat.reduceAdd,Nat.reduceMod] at hLast
      have hCancel : 9+exitCarry (Q 34) 1=9+1 :=
        (Nat.add_right_comm 4 (exitCarry (Q 34) 1) 5).symm.trans hLast
      exact Nat.add_left_cancel hCancel
    exact Or.inr ⟨C,u,hC,by simpa only [ha] using hB,hCf,hQ34,hForward⟩

abbrev C7SecondNextTerminalTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondTerminalTrace Q B ∧ Phase33TwelveTerminalTrace Q ∧
    C7SameBTerminalRows Q B

theorem returning_phase31_c7_next34_terminal_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondNextTerminalTrace Q B := by
  have hKeep : C7SecondTerminalTrace Q B :=
    returning_phase31_c7_second_terminal_sources Q h B h33
  have h12 : (Q 33).headD 0=12 := by
    simp only [h33,List.headD_cons]
  have hTermKeep := returning_phase33_twelve_terminal_sources Q h h12
  have hWhole := hTermKeep.1
  obtain ⟨h31,h31f,h31r,h32,h32B,h32cut,h33B,h34,h33f,h33r,h34B,
    h34cut,hRest⟩ := hWhole
  exact ⟨hKeep,hTermKeep.2.2,
    c7_same_B_next34_terminal_sources Q B hTermKeep.2.2 h33 h34cut⟩

#print axioms c7_next34_terminal_equation
#print axioms c7_same_B_next34_terminal_sources
#print axioms returning_phase31_c7_next34_terminal_sources
end PhaseThirtyThirtyTwoSevenSecondNextTerminal
end UniformCapLeftTailDynamics
