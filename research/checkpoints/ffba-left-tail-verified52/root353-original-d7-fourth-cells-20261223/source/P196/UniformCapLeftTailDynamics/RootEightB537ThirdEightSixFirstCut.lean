import P196.UniformCapLeftTailDynamics.RootEightB537ThirdEightSixHeadScalar
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! Exact first cuts for the retained raw26 phase5 residual8,6.
The actual deficit6/state7 is transferred only through the existing
pending deficit supplier. The complete same-word maps remain inputs.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open B537ThirdEightSixHeadScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdEightSixFirstCut

theorem third_eight_six_first_cut
    (L T J R : List Nat)
    (hL : bounded L)
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1))
    (hLr : exitCarry L.reverse 1=1)
    (hLMarked : Terminal16State (6::(L++[10,13])) 7)
    (hMapL : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T)
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0))
    (hTr : exitCarry T.reverse 0=1)
    (hTTerminal : Terminal16State (T++[10]) 4)
    (hMapT : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
        J++[16])
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJTerminal : Terminal16State (J++[16,16]) 5)
    (hMapJ : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R)
    (hRLower : 6≤R.headD 0) (hRUpper : R.headD 0≤8) :
    Terminal16State (L++[10,13]) 10 ∧
    ∃ A D K,
      ((T=9::D ∧ J=5::K ∧ exitCarry D.reverse 0=1 ∧
        R.headD 0=6+exitCarry K.reverse 1 ∧
        ((L=12::A ∧ exitCarry A.reverse 1=1) ∨
          (L=17::A ∧ exitCarry A.reverse 1=0))) ∨
       (T=10::D ∧ J=6::K ∧ exitCarry D.reverse 0=0 ∧
        exitCarry K.reverse 1=0 ∧ R.headD 0=8 ∧
        ((L=13::A ∧ exitCarry A.reverse 1=0) ∨
          (L=17::A ∧ exitCarry A.reverse 1=1)))) := by
  have hLTerminal : Terminal16State (L++[10,13]) 10 :=
    terminal16_deficit_step (L++[10,13]) 7 (by decide) hLMarked
  refine ⟨hLTerminal,?_⟩
  cases L with
  | nil =>
    have hStart : Terminal16State (10::[13]) 10 := by
      simpa only [List.nil_append] using hLTerminal
    have hNext := terminal16_normal_step [13] 10 10 hStart (by decide) (by decide)
    have hb := (terminal16_head_bounds [13] 0 hNext).2
    simp only [List.cons_append,List.headD_cons] at hb
    omega
  | cons x A =>
    cases T with
    | nil => simp only [List.reverse_nil,exitCarry] at hTr
    | cons t D =>
      cases J with
      | nil => simp only [List.reverse_nil,exitCarry] at hJr
      | cons j K =>
        have hx : x≤18 := hL x List.mem_cons_self
        have hA : bounded A := fun q hq => hL q (List.mem_cons_of_mem x hq)
        have hD : bounded D := fun q hq => hT q (List.mem_cons_of_mem t hq)
        have hK : bounded K := fun q hq => hJ q (List.mem_cons_of_mem j hq)
        let s := exitCarry A.reverse 1
        let v := exitCarry D.reverse 0
        let r := exitCarry K.reverse 1
        have hs : s≤1 := exit_bound A.reverse 1 (by decide)
          (fun q hq => hA q (List.mem_reverse.mp hq))
        have hv : v≤1 := exit_bound D.reverse 0 (by decide)
          (fun q hq => hD q (List.mem_reverse.mp hq))
        have hr : r≤1 := exit_bound K.reverse 1 (by decide)
          (fun q hq => hK q (List.mem_reverse.mp hq))
        have hSourceL : (x+s)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,s] using hLr
        have hSourceT : (t+v)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,v] using hTr
        have hSourceJ : (j+r)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,r] using hJr
        have hTUpper : t≤14 := by
          have hb := (terminal16_head_bounds ((t::D)++[10]) 4 hTTerminal).2
          simpa only [List.cons_append,List.headD_cons] using hb
        have hJLower : 5≤j+1 := by
          have hb := (terminal16_head_bounds ((j::K)++[16,16]) 5 hJTerminal).1
          simpa only [List.cons_append,List.headD_cons] using hb
        let g := x%10+(x+s)%10
        let a := (t+1)%10+(t+v)%10
        let b := (j+1)%10+(j+r)%10
        let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
        let H := N152CarrySeparation.NeutralRunInverse.aligned D ((t+1)/10) 0
        let I := N152CarrySeparation.NeutralRunInverse.aligned K ((j+1)/10) 1
        have hAlignL :
            N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
          simp only [aligned_cons,Nat.add_zero,g,G,s]
        have hAlignT :
            N152CarrySeparation.NeutralRunInverse.aligned (t::D) 1 0=a::H := by
          simp only [aligned_cons,a,H,v]
        have hAlignJ :
            N152CarrySeparation.NeutralRunInverse.aligned (j::K) 1 1=b::I := by
          simp only [aligned_cons,b,I,r]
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
        have hHeadL : (g+1)%10+(3+(g+u)/10)=t := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapL
          simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,u] using he
        have hHeadT : a%10+(5+(a+w)/10)=j := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapT
          simpa only [hAlignT,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.headD_cons,w] using he
        have hHeadJ : b%10+(4+(b+k)/10)=R.headD 0 := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapJ
          simpa only [hAlignJ,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,k] using he
        have hCases := third_eight_six_head_scalar
          x s g u t v a w j r b k (R.headD 0) hx hs hu hv hw hr hk
          hSourceL hSourceT hTUpper hSourceJ hJLower rfl rfl rfl
          hHeadL.symm hHeadT.symm hHeadJ.symm hRLower hRUpper
        refine ⟨A,D,K,?_⟩
        rcases hCases with ⟨ht9,hvOne,hj5,hHead,hXCases⟩ |
          ⟨ht10,hvZero,hj6,hrZero,hHead,hXCases⟩
        · refine Or.inl ⟨by simp only [ht9],by simp only [hj5],hvOne,hHead,?_⟩
          rcases hXCases with ⟨hx12,hsOne⟩ | ⟨hx17,hsZero⟩
          · exact Or.inl ⟨by simp only [hx12],hsOne⟩
          · exact Or.inr ⟨by simp only [hx17],hsZero⟩
        · refine Or.inr
            ⟨by simp only [ht10],by simp only [hj6],hvZero,hrZero,hHead,?_⟩
          rcases hXCases with ⟨hx13,hsZero⟩ | ⟨hx17,hsOne⟩
          · exact Or.inl ⟨by simp only [hx13],hsZero⟩
          · exact Or.inr ⟨by simp only [hx17],hsOne⟩

#print axioms third_eight_six_first_cut
end B537ThirdEightSixFirstCut
end UniformCapLeftTailDynamics
