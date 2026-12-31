import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! The two original P13 port correlations share one complete
phase2 continuation. The literal terminal[10] excludes the extra
excess14 arm. The two remaining source heads retain their actual
next low and outer inlets, which differ between ports0 and1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirteenFollowingPhaseTwo

def TerminalFourSevenEightCases (S R : List Nat) (a : Nat) : Prop :=
  ∃ T H, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T a 0) ∧ bounded H ∧
    ((S=(4+5*a)::T ∧ R=8::H ∧ exitCarry T.reverse 0=1 ∧
      Terminal16State (T++[10]) (5*a) ∧ Terminal16State H (1-a) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T a 0) (1-a) 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T a 0).reverse 0) 8=
            H++[16]) ∨
     (S=(5+5*a)::T ∧ R=9::H ∧ exitCarry T.reverse 0=0 ∧
      Terminal16State (T++[10]) (1+5*a) ∧ Terminal16State H (2-a) ∧
      exitCarry H.reverse 1=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T a 0) (1-a) 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T a 0).reverse 0) 8=
            H++[16]))

theorem terminal_four_seven_eight_cases
    (S R : List Nat) (a : Nat) (ha : a≤1)
    (hS : bounded S)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hSr : exitCarry S.reverse 0=a)
    (hSTerminal : Terminal16State (S++[10]) 4)
    (hR : bounded R) (hRr : exitCarry R.reverse 1=0)
    (hRTerminal : Terminal16State R (7+a))
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (7+a+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=R++[16]) :
    TerminalFourSevenEightCases S R a := by
  have hRne : R≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hRr
  have hSne : S≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hZero : R.length=0 := by omega
    exact hRne (List.length_eq_zero.mp hZero)
  obtain ⟨x,T,hSWord⟩ : ∃ x T, S=x::T := by
    cases S with
    | nil => exact False.elim (hSne rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  obtain ⟨y,H,hRWord⟩ : ∃ y H, R=y::H := by
    cases R with
    | nil => exact False.elim (hRne rfl)
    | cons y H => exact ⟨y,H,rfl⟩
  have hT : bounded T := fun z hz => hS z
    (by rw [hSWord]; exact List.mem_cons_of_mem x hz)
  have hH : bounded H := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem y hz)
  let s := exitCarry T.reverse 0
  have hs : s≤1 := exit_bound T.reverse 0 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=a := by
    simpa only [hSWord,List.reverse_cons,exit_append,exitCarry,s] using hSr
  have hTarget : (y+exitCarry H.reverse 1)/10=0 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry] using hRr
  have hYUpper : y≤9 := by omega
  have hYLower : 7+a≤y+1 := by
    have hh := (terminal16_head_bounds R (7+a) hRTerminal).1
    simpa only [hRWord,List.cons_append,List.headD_cons] using hh
  have hXBounds : 4≤x+1 ∧ x≤14 := by
    have hh := terminal16_head_bounds (S++[10]) 4 hSTerminal
    simpa only [hSWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let g := (x+1)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned T ((x+1)/10) 0
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned S 1 0=g::G := by
    simp only [hSWord,aligned_cons,g,G,s]
  have hG : bounded G := fun z hz => hImage z
    (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hHead : g%10+(7+a+(g+u)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hRWord,List.cons_append,List.headD_cons,u] using hh
  have hCases :
      (x=4+5*a ∧ s=1 ∧ y=8) ∨
      (x=5+5*a ∧ s=0 ∧ y=9) ∨
      (a=1 ∧ x=14 ∧ s=1 ∧ y=9) := by
    dsimp only [g] at hHead
    have hBit : a=0 ∨ a=1 := by omega
    rcases hBit with haZero | haOne <;> omega

  have hTail : paddedScan G (g/10) 0 ((g+u)%10) 8=H++[16] := by
    have hh := congrArg List.tail hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hRWord,List.cons_append,List.tail_cons,u] using hh
  have hLiteral : Terminal16State (x::(T++[10])) 4 := by
    simpa only [hSWord,List.cons_append] using hSTerminal
  have hTargetLiteral : Terminal16State (y::H) (7+a) := by
    simpa only [hRWord] using hRTerminal
  rcases hCases with ⟨hx,hsOne,hy⟩ | ⟨hx,hsZero,hy⟩ |
    ⟨haOne,hx,hsOne,hy⟩
  · have hLow : (x+1)/10=a := by omega
    have hGValue : g=10-10*a := by
      dsimp only [g]
      omega
    have hForward : g/10=1-a := by omega
    have hPad : (g+u)%10=u := by omega
    have hSourceBalance : x-4=5*a := by omega
    have hTargetBalance : y-(7+a)=1-a := by omega
    have hSourceTail : Terminal16State (T++[10]) (5*a) := by
      have hh := terminal16_normal_step (T++[10]) 4 x hLiteral
        (by omega) (by omega)
      simpa only [hSourceBalance] using hh
    have hTargetTail : Terminal16State H (1-a) := by
      have hh := terminal16_normal_step H (7+a) y hTargetLiteral
        (by omega) (by omega)
      simpa only [hTargetBalance] using hh
    have hImageTail : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T a 0) := by
      simpa only [G,hLow] using hG
    have hNextMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T a 0) (1-a) 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T a 0).reverse 0) 8=
            H++[16] := by
      rw [hForward,hPad] at hTail
      simpa only [G,hLow,u] using hTail
    exact ⟨T,H,hT,hImageTail,hH,Or.inl
      ⟨by rw [hSWord,hx],by rw [hRWord,hy],hsOne,
        hSourceTail,hTargetTail,hNextMap⟩⟩
  · have hLow : (x+1)/10=a := by omega
    have hGValue : g=11-10*a := by
      dsimp only [g]
      omega
    have hForward : g/10=1-a := by omega
    have hPad : (g+u)%10=1+u := by omega
    have hSourceBalance : x-4=1+5*a := by omega
    have hTargetBalance : y-(7+a)=2-a := by omega
    have hSourceTail : Terminal16State (T++[10]) (1+5*a) := by
      have hh := terminal16_normal_step (T++[10]) 4 x hLiteral
        (by omega) (by omega)
      simpa only [hSourceBalance] using hh
    have hTargetTail : Terminal16State H (2-a) := by
      have hh := terminal16_normal_step H (7+a) y hTargetLiteral
        (by omega) (by omega)
      simpa only [hTargetBalance] using hh
    have hTargetZero : exitCarry H.reverse 1=0 := by omega
    have hImageTail : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T a 0) := by
      simpa only [G,hLow] using hG
    have hNextMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T a 0) (1-a) 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T a 0).reverse 0) 8=
            H++[16] := by
      rw [hForward,hPad] at hTail
      simpa only [G,hLow,u] using hTail
    exact ⟨T,H,hT,hImageTail,hH,Or.inr
      ⟨by rw [hSWord,hx],by rw [hRWord,hy],hsZero,
        hSourceTail,hTargetTail,hTargetZero,hNextMap⟩⟩
  · have hExcess : Terminal16State (14::(T++[10])) 4 := by
      simpa only [hx] using hLiteral
    exact False.elim (phase8_excess_four_positive_zero_impossible
      T hT hExcess hsOne)

#print axioms terminal_four_seven_eight_cases
end B537ThirteenFollowingPhaseTwo
end UniformCapLeftTailDynamics
