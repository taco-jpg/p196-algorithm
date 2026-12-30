import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Two exact tails after raw26 source12 force a small phase9 source.
The forbidden excess12/state2 retains literal suffix[10,13].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdTwelveTailSmall

theorem third_twelve_two_map_small_target
    (A D K : List Nat)
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1))
    (hAr : exitCarry A.reverse 1=1)
    (hATerminal : Terminal16State (A++[10,13]) 2)
    (hMapA : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=D)
    (hD : bounded D)
    (hDImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0))
    (hDr : exitCarry D.reverse 0=1)
    (hMapD : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=
        K++[16])
    (hK : bounded K) :
    K≠[] ∧ K.headD 0≤2 ∧ exitCarry K.reverse 1=0 := by
  cases A with
  | nil =>
    have h0 : Terminal16State (10::[13]) 2 := by
      simpa only [List.nil_append] using hATerminal
    have h1 := terminal16_normal_step [13] 2 10 h0 (by decide) (by decide)
    have h2 := terminal16_normal_step [] 8 13 h1 (by decide) (by decide)
    have hb := (terminal16_head_bounds [] 5 h2).2
    simp only [List.nil_append,List.headD_cons] at hb
    omega
  | cons x X =>
    cases D with
    | nil => simp only [List.reverse_nil,exitCarry] at hDr
    | cons d V =>
      cases K with
      | nil =>
        have hl := congrArg List.length hMapD
        rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
        simp only [List.length_cons,List.length_append,List.length_nil] at hl
        omega
      | cons j J =>
        have hX : bounded X := fun q hq => hA q (List.mem_cons_of_mem x hq)
        have hV : bounded V := fun q hq => hD q (List.mem_cons_of_mem d hq)
        have hJ : bounded J := fun q hq => hK q (List.mem_cons_of_mem j hq)
        let s := exitCarry X.reverse 1
        let v := exitCarry V.reverse 0
        have hs : s≤1 := exit_bound X.reverse 1 (by decide)
          (fun q hq => hX q (List.mem_reverse.mp hq))
        have hv : v≤1 := exit_bound V.reverse 0 (by decide)
          (fun q hq => hV q (List.mem_reverse.mp hq))
        have hSourceA : (x+s)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,s] using hAr
        have hSourceD : (d+v)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,v] using hDr
        have hxUpper : x≤12 := by
          have hb := (terminal16_head_bounds ((x::X)++[10,13]) 2 hATerminal).2
          simpa only [List.cons_append,List.headD_cons] using hb
        let g := (x+1)%10+(x+s)%10
        let a := (d+1)%10+(d+v)%10
        let G := N152CarrySeparation.NeutralRunInverse.aligned X ((x+1)/10) 1
        let H := N152CarrySeparation.NeutralRunInverse.aligned V ((d+1)/10) 0
        have hAlignA :
            N152CarrySeparation.NeutralRunInverse.aligned (x::X) 1 1=g::G := by
          simp only [aligned_cons,g,G,s]
        have hAlignD :
            N152CarrySeparation.NeutralRunInverse.aligned (d::V) 1 0=a::H := by
          simp only [aligned_cons,a,H,v]
        have hG : bounded G := fun q hq => hAImage q
          (by rw [hAlignA]; exact List.mem_cons_of_mem g hq)
        have hH : bounded H := fun q hq => hDImage q
          (by rw [hAlignD]; exact List.mem_cons_of_mem a hq)
        let u := exitCarry G.reverse 0
        let w := exitCarry H.reverse 0
        have hu : u≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hw : w≤1 := exit_bound H.reverse 0 (by decide)
          (fun q hq => hH q (List.mem_reverse.mp hq))
        have hHeadA : g%10+(5+(g+u)/10)=d := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapA
          simpa only [hAlignA,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,u] using he
        have hCellCases : (x=11 ∧ s=1 ∧ d=9) ∨
            (x=12 ∧ s=0 ∧ d=10) ∨ (x=12 ∧ s=1 ∧ d=11) := by
          by_cases hx11 : x=11
          · apply Or.inl
            dsimp [g] at hHeadA
            omega
          · by_cases hsZero : s=0
            · apply Or.inr
              apply Or.inl
              dsimp [g] at hHeadA
              omega
            · apply Or.inr
              apply Or.inr
              dsimp [g] at hHeadA
              omega
        have hDCases : d=9 ∨ d=10 := by
          rcases hCellCases with ⟨hx11,hsOne,hd9⟩ |
            ⟨hx12,hsZero,hd10⟩ | ⟨hx12,hsOne,hd11⟩
          · exact Or.inl hd9
          · exact Or.inr hd10
          · have hU : bounded (X++[10,13]) := by
              intro q hq
              rcases List.mem_append.mp hq with hqX | hqP
              · exact hX q hqX
              · have hqCases : q=10 ∨ q=13 := by
                  simpa only [List.mem_cons,List.mem_singleton] using hqP
                rcases hqCases with rfl | rfl <;> decide
            have hMarked : Terminal16State (12::(X++[10,13])) 2 := by
              simpa only [hx12,List.cons_append] using hATerminal
            have hUReverse : exitCarry (X++[10,13]).reverse 1=1 := by
              simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
                List.cons_append,List.nil_append,exit_append,exitCarry,
                Nat.reduceAdd,Nat.reduceDiv] using hsOne
            exact False.elim (terminal16_excess_reverse_impossible
              (X++[10,13]) 2 hMarked hU hUReverse)
        have hHeadD : a%10+(a+w)/10=j := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapD
          simpa only [hAlignD,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.headD_cons,w] using he
        have hjSmall : j≤2 := by
          rcases hDCases with hd9 | hd10
          all_goals
            dsimp [a] at hHeadD
            omega
        have hJBit : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
          (fun q hq => hJ q (List.mem_reverse.mp hq))
        have hKZero : (j+exitCarry J.reverse 1)/10=0 := by omega
        refine ⟨by intro hn; cases hn,?_,?_⟩
        · simpa only [List.headD_cons] using hjSmall
        · simpa only [List.reverse_cons,exit_append,exitCarry] using hKZero

theorem third_twelve_small_source_scan_head_bound
    (K R : List Nat) (hKne : K≠[]) (hHead : K.headD 0≤2)
    (hK : bounded K)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 1))
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 1) 4=R) :
    R.headD 0≤7 := by
  cases K with
  | nil => exact False.elim (hKne rfl)
  | cons j J =>
    have hj : j≤2 := by simpa only [List.headD_cons] using hHead
    have hJ : bounded J := fun q hq => hK q (List.mem_cons_of_mem j hq)
    let r := exitCarry J.reverse 1
    have hr : r≤1 := exit_bound J.reverse 1 (by decide)
      (fun q hq => hJ q (List.mem_reverse.mp hq))
    let b := j%10+(j+r)%10
    let I := N152CarrySeparation.NeutralRunInverse.aligned J (j/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (j::J) 0 1=b::I := by
      simp only [aligned_cons,Nat.add_zero,b,I,r]
    have hI : bounded I := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem b hq)
    let k := exitCarry I.reverse 1
    have hk : k≤1 := exit_bound I.reverse 1 (by decide)
      (fun q hq => hI q (List.mem_reverse.mp hq))
    have hb : b≤5 := by dsimp [b]; omega
    have hFirst : (b+1)%10+(1+(b+k)/10)=R.headD 0 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,k] using he
    omega

#print axioms third_twelve_two_map_small_target
#print axioms third_twelve_small_source_scan_head_bound
end B537ThirdTwelveTailSmall
end UniformCapLeftTailDynamics
