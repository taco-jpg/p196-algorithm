import P196.UniformCapLeftTailDynamics.RootEightB537ThirdSevenSevenHeadScalar
import P196.UniformCapLeftTailDynamics.RootEightTerminalEightLowZeroLargePadExclusion

/-! The retained raw26 phase5 residual7,7 has only two next source heads.
All three original full maps are hypotheses on the same L/T/J words.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537ThirdSevenSevenHeadScalar TerminalEightLowZeroLargePadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdSevenSevenFirstCut

theorem third_seven_seven_first_cut
    (L T J R : List Nat)
    (hL : bounded L)
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1))
    (hLr : exitCarry L.reverse 1=0)
    (hLTerminal : Terminal16State (L++[10,13]) 1)
    (hMapL : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T)
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0))
    (hTr : exitCarry T.reverse 0=1)
    (hTTerminal : Terminal16State (T++[10]) 5)
    (hMapT : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
        J++[16])
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 0 1))
    (hJr : exitCarry J.reverse 1=1)
    (hJTerminal : Terminal16State (J++[16,16]) 3)
    (hMapJ : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) 1 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 0 1).reverse 1) 4=R)
    (hRLower : 6≤R.headD 0) (hRUpper : R.headD 0≤8) :
    ∃ A D K,
      T=13::D ∧ J=11::K ∧ exitCarry D.reverse 0=1 ∧
      R.headD 0=6+exitCarry K.reverse 1 ∧
      ((L=4::A ∧ exitCarry A.reverse 1=0) ∨
        (L=8::A ∧ exitCarry A.reverse 1=1)) := by
  cases L with
  | nil => simp only [List.reverse_nil,exitCarry] at hLr
  | cons x A =>
    cases T with
    | nil => simp only [List.reverse_nil,exitCarry] at hTr
    | cons t D =>
      cases J with
      | nil =>
        have hb := (terminal16_head_bounds ([]++[16,16]) 3 hJTerminal).2
        simp only [List.nil_append,List.cons_append,List.headD_cons] at hb
        omega
      | cons j K =>
        have hA : bounded A := fun a ha => hL a (List.mem_cons_of_mem x ha)
        have hD : bounded D := fun a ha => hT a (List.mem_cons_of_mem t ha)
        have hK : bounded K := fun a ha => hJ a (List.mem_cons_of_mem j ha)
        let s := exitCarry A.reverse 1
        let v := exitCarry D.reverse 0
        let r := exitCarry K.reverse 1
        have hs : s≤1 := exit_bound A.reverse 1 (by decide)
          (fun a ha => hA a (List.mem_reverse.mp ha))
        have hv : v≤1 := exit_bound D.reverse 0 (by decide)
          (fun a ha => hD a (List.mem_reverse.mp ha))
        have hr : r≤1 := exit_bound K.reverse 1 (by decide)
          (fun a ha => hK a (List.mem_reverse.mp ha))
        have hSourceL : (x+s)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,s] using hLr
        have hSourceT : (t+v)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,v] using hTr
        have hSourceJ : (j+r)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,r] using hJr
        have hTUpper : t≤15 := by
          have hb := (terminal16_head_bounds ((t::D)++[10]) 5 hTTerminal).2
          simpa only [List.cons_append,List.headD_cons] using hb
        have hJUpper : j≤13 := by
          have hb := (terminal16_head_bounds ((j::K)++[16,16]) 3 hJTerminal).2
          simpa only [List.cons_append,List.headD_cons] using hb
        let g := x%10+(x+s)%10
        let a := (t+1)%10+(t+v)%10
        let b := j%10+(j+r)%10
        let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
        let H := N152CarrySeparation.NeutralRunInverse.aligned D ((t+1)/10) 0
        let I := N152CarrySeparation.NeutralRunInverse.aligned K (j/10) 1
        have hAlignL :
            N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
          simp only [aligned_cons,Nat.add_zero,g,G,s]
        have hAlignT :
            N152CarrySeparation.NeutralRunInverse.aligned (t::D) 1 0=a::H := by
          simp only [aligned_cons,a,H,v]
        have hAlignJ :
            N152CarrySeparation.NeutralRunInverse.aligned (j::K) 0 1=b::I := by
          simp only [aligned_cons,Nat.add_zero,b,I,r]
        have hG : bounded G := fun q hq => hLImage q
          (by rw [hAlignL]; exact List.mem_cons_of_mem g hq)
        have hH : bounded H := fun q hq => hTImage q
          (by rw [hAlignT]; exact List.mem_cons_of_mem a hq)
        have hI : bounded I := fun q hq => hJImage q
          (by rw [hAlignJ]; exact List.mem_cons_of_mem b hq)
        let u := exitCarry G.reverse 0
        let w := exitCarry H.reverse 0
        let k := exitCarry I.reverse 1
        have hu : u≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hw : w≤1 := exit_bound H.reverse 0 (by decide)
          (fun q hq => hH q (List.mem_reverse.mp hq))
        have hk : k≤1 := exit_bound I.reverse 1 (by decide)
          (fun q hq => hI q (List.mem_reverse.mp hq))
        have hHeadL : (g+1)%10+(4+(g+u)/10)=t := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapL
          simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,u] using he
        have hHeadT : a%10+(3+(a+w)/10)=j := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapT
          simpa only [hAlignT,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.headD_cons,w] using he
        have hHeadJ : (b+1)%10+(3+(b+k)/10)=R.headD 0 := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapJ
          simpa only [hAlignJ,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,k] using he
        have hCases := third_seven_seven_head_scalar
          x s g u t v a w j r b k (R.headD 0) hs hu hv hw hr hk
          (by omega) hSourceT hTUpper hSourceJ hJUpper rfl rfl rfl
          hHeadL.symm hHeadT.symm hHeadJ.symm hRLower hRUpper
        rcases hCases with ⟨ht13,hvOne,hj11,hRHead,hXCases⟩ |
          ⟨hx9,hsZero,ht14,hvZero,hj12,hrZero,hwZero,hRHead⟩
        · refine ⟨A,D,K,by simp only [ht13],by simp only [hj11],hvOne,hRHead,?_⟩
          rcases hXCases with ⟨hx4,hsZero⟩ | ⟨hx8,hsOne⟩
          · exact Or.inl ⟨by simp only [hx4],hsZero⟩
          · exact Or.inr ⟨by simp only [hx8],hsOne⟩
        · have hAr : exitCarry A.reverse 1=0 := hsZero
          have hDr : exitCarry D.reverse 0=0 := hvZero
          have hNine : Terminal16State (9::(A++[10,13])) 1 := by
            simpa only [hx9,List.cons_append] using hLTerminal
          have hATerminal : Terminal16State (A++[10,13]) 8 :=
            terminal16_normal_step (A++[10,13]) 1 9 hNine (by decide) (by decide)
          have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
            dsimp [G]
            rw [hx9]
            rfl
          have hg18 : g=18 := by
            simp only [g,hx9,hsZero,Nat.reduceAdd,Nat.reduceMod]
          have hPad : (18+u)%10=8+u := by omega
          have hCut : paddedScan G 1 0 (8+u) 2=D := by
            have he := congrArg List.tail hMapL
            simpa only [hAlignL,padded_scan_cons,List.tail_cons,hg18,
              Nat.reduceAdd,Nat.reduceDiv,hPad,u] using he
          have hCutA : paddedScan
              (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
              (8+exitCarry
                (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=D := by
            simpa only [hGWord,u] using hCut
          exact False.elim (terminal_eight_low_zero_large_pad_reverse_zero_impossible
            A [10,13] D 0 2 8 0 (by decide) hAr hATerminal hCutA hDr)

#print axioms third_seven_seven_first_cut
end B537ThirdSevenSevenFirstCut
end UniformCapLeftTailDynamics
