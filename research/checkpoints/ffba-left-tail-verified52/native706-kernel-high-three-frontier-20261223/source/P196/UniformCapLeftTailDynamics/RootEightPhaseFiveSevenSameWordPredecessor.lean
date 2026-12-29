import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveSixComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNineSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightFullPaddedPrefixMembership

/-! The complete phase5 alignment feeds the same phase6/7 map.
The actual phase5 word has forward inlet1 exit1 and reverse inlet1 exit0.
The prefix cover keeps outer inlet0, base pad1 and the actual image reverse0.
The complete Q7/V parent and the correlated phase5 residual are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseSixSevenComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSevenNineSameWordPredecessor
open PhaseSixteenTwentyFourHighSevenLateClassification
open PhaseSixteenTwentyFourBadSevenActualExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiveSevenSameWordPredecessor

abbrev PhaseFiveSevenPredecessorPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseSevenNinePredecessorPrefix Q B n ∧
    ∃ U V a A b C, V=U++[4] ∧ Q 7=8::U ∧ Q 6=a::A ∧ Q 5=b::C ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
      bounded (Q 5) ∧ bounded C ∧ C≠[] ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      ((a=7 ∧ b=3 ∧ exitCarry C.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry C.reverse 1=1)) ∧
      exitCarry C 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).reverse 0) 2=
        Q 7++[4] ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) (a/10) 0
        ((a+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0)%10) 2=
        U++[4] ∧
      Terminal16State (V++[10]) 7 ∧
      (Q 5).length=(Q 6).length ∧ (Q 6).length=(Q 7).length ∧
      ((Q 5).take n).length=n ∧
      (Q 5).take n∈inv ((Q 7).take n) [] 1 0 1

theorem phase5_phase7_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hParent : PhaseSevenNinePredecessorPrefix Q B n) :
    PhaseFiveSevenPredecessorPrefix Q B n := by
  have hData := hParent.2
  rcases hData with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  obtain ⟨U',a',A',b,C,hU',hUne',h7',hUr',hUf',h8',h8f',
      hA',hAne',h6',ha',hPrefix6',hResidual6',h6f',h6r',
      hMap5,h5f,h5r,hC,hCne,h5,hFront',hCf,hRest'⟩ :=
    returning_phase5_six_seven_complete_cut Q h
  have hUSame : U'=U := (List.cons.inj (h7'.symm.trans h7)).2
  have hSame6 : a'::A'=a::A := h6'.symm.trans h6
  have haSame : a'=a := (List.cons.inj hSame6).1
  have hASame : A'=A := (List.cons.inj hSame6).2
  have hFront :
      (a=7 ∧ b=3 ∧ exitCarry C.reverse 1=0) ∨
      (a=16 ∧ b=7 ∧ exitCarry C.reverse 1=1) := by
    simpa only [haSame] using hFront'
  have hRest : A=N152CarrySeparation.NeutralRunInverse.aligned C 0 1 :=
    hASame.symm.trans hRest'
  have hResidualSame : phase6Residual A a=U++[4] := by
    simpa only [hUSame,haSame,hASame] using hResidual6'
  have hb : b≤18 := by
    rcases hFront with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> decide
  have hQ5 : bounded (Q 5) := by
    intro x hx
    rw [h5] at hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact hb
    · exact hC x hx
  have hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) := by
    simpa only [hMap5] using hQ6
  have hMap5to7 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).reverse 0) 2=
      Q 7++[4] := by
    simpa only [hMap5] using hMap6
  have hMapC : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) (a/10) 0
      ((a+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0)%10) 2=
      U++[4] := by
    simpa only [phase6Residual,paddedScan,hRest] using hResidualSame
  have hLength6 : (Q 6).length=(Q 5).length := by
    rw [hMap5,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  have hLength5 : (Q 5).length=(Q 7).length :=
    hLength6.symm.trans hLength7.symm
  have hn7 : n≤(Q 7).length := by
    rw [←hTake7]
    exact List.length_take_le' n (Q 7)
  have hn5 : n≤(Q 5).length := by
    rw [hLength5]
    exact hn7
  have hTake5 : ((Q 5).take n).length=n := List.length_take_of_le hn5
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).reverse 0) 2=
      (Q 7).take n++((Q 7).drop n++[4]) := by
    rw [hMap5to7,←List.append_assoc,List.take_append_drop]
  have hPrefix := full_padded_prefix_mem (Q 5) [] ((Q 7).take n)
    ((Q 7).drop n++[4]) 1 1 0 0 1 2
    hQ5 hG (by decide) (by decide) (by decide) h5r
    (by rw [hTake7]; exact hn5)
    ⟨Q 5,by simp only [List.nil_append]⟩ hCut
  have hMember5 : (Q 5).take n∈inv ((Q 7).take n) [] 1 0 1 := by
    simpa only [hTake7] using hPrefix
  exact ⟨hParent,U,V,a,A,b,C,hVword,h7,h6,h5,hRow8,hQ5,hC,hCne,
    hMap5,h5f,h5r,hFront,hCf,hRest,hMap5to7,hMapC,hStateV,
    hLength6.symm,hLength7.symm,hTake5,hMember5⟩

theorem returning_phase5_phase13_predecessor_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat)
    (hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B)
    (hn : n≤(Q 13).length) :
    PhaseFiveSevenPredecessorPrefix Q B n := by
  have hParent := returning_phase7_phase13_predecessor_prefix Q h B n hTrace hn
  exact phase5_phase7_predecessor_prefix Q h B n hParent

#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenSameWordPredecessor.phase5_phase7_predecessor_prefix
#print axioms UniformCapLeftTailDynamics.PhaseFiveSevenSameWordPredecessor.returning_phase5_phase13_predecessor_prefix
end PhaseFiveSevenSameWordPredecessor
end UniformCapLeftTailDynamics
