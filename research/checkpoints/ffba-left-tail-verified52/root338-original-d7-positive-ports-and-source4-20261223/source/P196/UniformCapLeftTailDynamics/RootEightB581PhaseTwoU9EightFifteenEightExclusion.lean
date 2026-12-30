import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9EightFifteenHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseFourOneTwoExclusion

/-! The original U9 phase2 pair8,15 loses its target8 arm through the
SAME positive source and target tails. The literal source10 and target16
borders and the original low0/high0 outer1/base6 scan are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9ThreeMapHeadCases B581PhaseTwoU9EightFifteenHeadCut
open B581U9PhaseFourOneTwoExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9EightFifteenEightExclusion

theorem phase2_terminal_zero_base_six_positive_target_impossible
    (P A : List Nat)
    (hP : bounded P) (hImage : bounded (aligned P 0 0))
    (hState : Terminal16State (P++[10]) 0)
    (hReverse : exitCarry P.reverse 0=1)
    (hExact : paddedScan (aligned P 0 0) 1 0
      (6+exitCarry (aligned P 0 0).reverse 0) 8=A++[16])
    (hA : bounded A) (hAReverse : exitCarry A.reverse 1=1) : False := by
  cases P with
  | nil =>
    have hBad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hReverse
    omega
  | cons x T =>
    have hx : x≤10 := by
      have hh := (terminal16_head_bounds ((x::T)++[10]) 0 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using hh
    have hT : bounded T := fun a ha => hP a (List.mem_cons_of_mem x ha)
    let s := exitCarry T.reverse 0
    have hs : s≤1 := exit_bound T.reverse 0 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := aligned T (x/10) 0
    have hForm : aligned (x::T) 0 0=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun a ha => hImage a
      (by rw [hForm]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImageCell : exitCarry (aligned (x::T) 0 0).reverse 0=(g+u)/10 := by
      simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
    have hHeadUpper : (g+1)%10+(6+(g+u)/10)≤8 := by
      dsimp only [g]
      omega
    cases A with
    | nil =>
      have hh := congrArg List.length hExact
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hh
      simp only [List.length_append,List.length_cons,List.length_nil] at hh
      omega
    | cons a B =>
      have hB : bounded B := fun b hb => hA b (List.mem_cons_of_mem a hb)
      let v := exitCarry B.reverse 1
      have hv : v≤1 := exit_bound B.reverse 1 (by decide)
        (fun b hb => hB b (List.mem_reverse.mp hb))
      have hTarget : (a+v)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,v] using hAReverse
      have hHead : (g+1)%10+(6+(g+u)/10)=a := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hExact
        rw [hImageCell,hForm,padded_scan_cons] at hh
        simpa only [List.cons_append,List.headD_cons] using hh
      omega

theorem phase2_u9_eight_fifteen_head_zero_six_seven
    (H D Z F E : List Nat)
    (hState : Terminal16State (H++[10]) 7)
    (hMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 0)
    (hExact : paddedScan (aligned H 1 0) 1 0
      (exitCarry (aligned H 1 0).reverse 0) 8=D++[16])
    (hDState : Terminal16State D 1)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) :
    D.headD 0=0 ∨ D.headD 0=6 ∨ D.headD 0=7 := by
  obtain ⟨x,P,d,A,z,V,f,K,s,rD,rZ,rF,hWord,hDWord,hZWord,hFWord,hKNe,
      hCases,hs,hP,hPImage,hPReverse,hPState,hPExact,hThree,hATail,hVTail,
      hKTail⟩ := phase2_u9_eight_fifteen_complete_head_cut
        H D Z F E hState hMap hExact hDMap hZMap hFMap hEState
  have hNotOne : d≠1 := by
    intro hd
    exact phase4_phase6_phase8_u9_one_two_impossible D Z F E
      hDState hDMap hDExact hZMap hZExact hFMap hEState
      (Or.inl (by simpa only [hDWord,List.headD_cons] using hd))
  have hNotEight : d≠8 := by
    intro hd
    have hXS : x=7 ∧ s=1 := by
      unfold U9EightFifteenPhaseTwoHeadCase at hCases
      omega
    obtain ⟨hx,hS⟩ := hXS
    have hRD : rD=1 := by
      unfold U9ThreeMapHeadCase at hThree
      omega
    have hImage0 : bounded (aligned P 0 0) := by
      simpa only [hx,Nat.reduceAdd,Nat.reduceDiv] using hPImage
    have hState0 : Terminal16State (P++[10]) 0 := by
      simpa only [hx,if_neg (by decide : (7:Nat)≠6),Nat.reduceSub] using hPState
    have hReverse0 : exitCarry P.reverse 0=1 := hPReverse.trans hS
    have hImageBit : exitCarry (aligned P 0 0).reverse 0≤1 :=
      exit_bound (aligned P 0 0).reverse 0 (by decide)
        (fun a ha => hImage0 a (List.mem_reverse.mp ha))
    have hExact0 : paddedScan (aligned P 0 0) 1 0
        ((16+exitCarry (aligned P 0 0).reverse 0)%10) 8=A++[16] := by
      simpa only [hx,hS,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hPExact
    have hPad : (16+exitCarry (aligned P 0 0).reverse 0)%10=
        6+exitCarry (aligned P 0 0).reverse 0 := by omega
    rw [hPad] at hExact0
    exact phase2_terminal_zero_base_six_positive_target_impossible P A
      hP hImage0 hState0 hReverse0 hExact0 hATail.source_bounded
      (hATail.source_reverse.trans hRD)
  have hResult : d=0 ∨ d=6 ∨ d=7 := by
    unfold U9EightFifteenPhaseTwoHeadCase at hCases
    omega
  simpa only [hDWord,List.headD_cons] using hResult

#print axioms phase2_terminal_zero_base_six_positive_target_impossible
#print axioms phase2_u9_eight_fifteen_head_zero_six_seven
end B581PhaseTwoU9EightFifteenEightExclusion
end UniformCapLeftTailDynamics
