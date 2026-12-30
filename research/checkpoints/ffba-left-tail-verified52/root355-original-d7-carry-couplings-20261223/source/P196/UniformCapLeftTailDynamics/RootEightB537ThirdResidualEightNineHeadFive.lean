import P196.UniformCapLeftTailDynamics.RootEightTerminalSmallPositiveImageHead

/-! The correlated phase6/8/10 third residual forces its phase10 target
head to5. Every map retains its own source and image ports, full word,
outer inlet and literal terminal suffix. No row endpoint is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSmallPositiveImageHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdResidualEightNineHeadFive

theorem third_residual_eight_nine_target_head_five
    (L T J R : List Nat) (hTne : T≠[])
    (hL : bounded L)
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1))
    (hLr : exitCarry L.reverse 1=0)
    (hLTerminal : Terminal16State (L++[10,13]) 2)
    (hMapL : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=T)
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0))
    (hTr : exitCarry T.reverse 0=0)
    (hTTerminal : Terminal16State (T++[10]) 9)
    (hMapT : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 1 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
        J++[16])
    (hJ : bounded J)
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1))
    (hJr : exitCarry J.reverse 1=0)
    (hJTerminal : Terminal16State (J++[16,16]) 5)
    (hMapJ : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R) :
    R.headD 0=5 := by
  cases L with
  | nil => simp only [List.reverse_nil,exitCarry] at hLr
  | cons x A =>
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons t D =>
      cases J with
      | nil => simp only [List.reverse_nil,exitCarry] at hJr
      | cons j K =>
        have hA : bounded A := fun a ha => hL a (List.mem_cons_of_mem x ha)
        have hD : bounded D := fun a ha => hT a (List.mem_cons_of_mem t ha)
        have hK : bounded K := fun a ha => hJ a (List.mem_cons_of_mem j ha)
        let s := exitCarry A.reverse 1
        have hs : s≤1 := exit_bound A.reverse 1 (by decide)
          (fun a ha => hA a (List.mem_reverse.mp ha))
        have hSourceL : (x+s)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,s] using hLr
        have hSourceT : (t+exitCarry D.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
        have hSourceJ : (j+exitCarry K.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
        have ht9 : t≤9 := by omega
        have hj9 : j≤9 := by omega
        have hxLower : 2≤x+1 := by
          have hBound := (terminal16_head_bounds ((x::A)++[10,13]) 2 hLTerminal).1
          simpa only [List.cons_append,List.headD_cons] using hBound
        let g := x%10+(x+s)%10
        let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
        have hAlignL :
            N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
          simp only [aligned_cons,Nat.add_zero,g,G,s]
        have hg : g≤18 := hLImage g (by rw [hAlignL]; exact List.mem_cons_self)
        have hG : bounded G := fun a ha => hLImage a
          (by rw [hAlignL]; exact List.mem_cons_of_mem g ha)
        let u := exitCarry G.reverse 0
        have hu : u≤1 := exit_bound G.reverse 0 (by decide)
          (fun a ha => hG a (List.mem_reverse.mp ha))
        have hHeadL : (g+1)%10+(8+(g+u)/10)=t := by
          have he := congrArg (fun xs : List Nat => xs.headD 0) hMapL
          simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,List.headD_cons,u] using he
        have hgLinear : g=2*x+s := by dsimp [g]; omega
        have hg9 : g=9 := by omega
        have hx4 : x=4 := by dsimp [g] at hg9; omega
        have hsOne : s=1 := by dsimp [g] at hg9; omega
        have hAr : exitCarry A.reverse 1=1 := hsOne
        have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
          dsimp [G]
          rw [hx4]
          rfl
        have hATerminal : Terminal16State (A++[10,13]) 2 := by
          have hFour : Terminal16State (4::(A++[10,13])) 2 := by
            simpa only [hx4,List.cons_append] using hLTerminal
          exact terminal16_normal_step (A++[10,13]) 2 4 hFour (by decide) (by decide)
        have hTCases : t=8 ∨ t=9 := by omega
        rcases hTCases with ht8 | ht9
        · let v := exitCarry D.reverse 0
          have hv : v≤1 := exit_bound D.reverse 0 (by decide)
            (fun a ha => hD a (List.mem_reverse.mp ha))
          let H := N152CarrySeparation.NeutralRunInverse.aligned D 0 0
          have hAlignT :
              N152CarrySeparation.NeutralRunInverse.aligned (t::D) 1 0=(17+v)::H := by
            have hvCases : v=0 ∨ v=1 := by omega
            rcases hvCases with hvCase | hvCase
            all_goals
              simp only [ht8,aligned_cons,v,H,hvCase,
                Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          have hH : bounded H := fun a ha => hTImage a
            (by rw [hAlignT]; exact List.mem_cons_of_mem (17+v) ha)
          let w := exitCarry H.reverse 0
          have hw : w≤1 := exit_bound H.reverse 0 (by decide)
            (fun a ha => hH a (List.mem_reverse.mp ha))
          have hHeadT : (17+v+1)%10+(4+(17+v+w)/10)=j := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapT
            simpa only [hAlignT,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,List.cons_append,List.headD_cons,w] using he
          omega
        · have huOne : u=1 := by omega
          have hGReverse : exitCarry G.reverse 0=1 := huOne
          have hCut : paddedScan G 1 0 0 2=D := by
            have hPeel :
                ((g+1)%10+(8+exitCarry (g::G).reverse 0))::
                  paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=t::D := by
              simpa only [hAlignL,padded_scan_cons,u] using hMapL
            simpa only [hg9,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
              using (List.cons.inj hPeel).2
          have hAne : A≠[] := by
            intro hn
            have hLen : G.length=0 := by
              rw [hGWord,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,hn]
              rfl
            have hNil : G=[] := List.length_eq_zero.mp hLen
            simp only [hNil,List.reverse_nil,exitCarry] at hGReverse
          have hDne : D≠[] := by
            intro hn
            have hl := congrArg List.length hCut
            rw [padded_scan_length] at hl
            simp only [hn,List.length_nil] at hl
            omega
          obtain ⟨d,V,hDShape⟩ := List.exists_cons_of_ne_nil hDne
          have hdZero : d=0 :=
            terminal_small_low_zero_positive_image_head A [10,13] V 2 0 2 d
              hAne (by decide) (by decide) hA
              (by simpa only [hGWord] using hG) hAr
              (by simpa only [hGWord] using hGReverse) hATerminal
              (by simpa only [hGWord,hDShape] using hCut)
          have hDZero : D=0::V := by simpa only [hdZero] using hDShape
          have hV : bounded V := fun a ha => hD a
            (by rw [hDZero]; exact List.mem_cons_of_mem 0 ha)
          let v := exitCarry V.reverse 0
          have hv : v≤1 := exit_bound V.reverse 0 (by decide)
            (fun a ha => hV a (List.mem_reverse.mp ha))
          let H := N152CarrySeparation.NeutralRunInverse.aligned V 0 0
          have hAlignT :
              N152CarrySeparation.NeutralRunInverse.aligned (t::D) 1 0=
                9::(1+v)::H := by
            have hvCases : v=0 ∨ v=1 := by omega
            rcases hvCases with hvCase | hvCase
            all_goals
              simp only [ht9,hDZero,aligned_cons,List.reverse_cons,exit_append,
                exitCarry,v,H,hvCase,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          have hH : bounded H := fun a ha => hTImage a (by
            rw [hAlignT]
            exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem (1+v) ha))
          let w := exitCarry H.reverse 0
          have hw : w≤1 := exit_bound H.reverse 0 (by decide)
            (fun a ha => hH a (List.mem_reverse.mp ha))
          have hHeadT : (9+1)%10+(4+(9+(1+v+w)/10)/10)=j := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapT
            simpa only [hAlignT,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,List.cons_append,List.headD_cons,w] using he
          have hj4 : j=4 := by omega
          have hKBit : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
            (fun a ha => hK a (List.mem_reverse.mp ha))
          have hKReverse : exitCarry K.reverse 1=1 := by
            by_cases hz : exitCarry K.reverse 1=0
            · have hPaddedZero : exitCarry (K++[16,16]).reverse 1=0 := by
                simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
                  List.cons_append,List.nil_append,exit_append,exitCarry,
                  Nat.reduceAdd,Nat.reduceDiv] using hz
              have hDeficit : Terminal16State (4::(K++[16,16])) 5 := by
                simpa only [hj4,List.cons_append] using hJTerminal
              exact False.elim (terminal16_deficit_reverse_zero_impossible
                (K++[16,16]) 5 (by decide) hDeficit hPaddedZero)
            · omega
          let I := N152CarrySeparation.NeutralRunInverse.aligned K 0 1
          have hAlignJ :
              N152CarrySeparation.NeutralRunInverse.aligned (j::K) 1 1=10::I := by
            simp only [hj4,aligned_cons,hKReverse,I,
              Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          have hI : bounded I := fun a ha => hJImage a
            (by rw [hAlignJ]; exact List.mem_cons_of_mem 10 ha)
          let z := exitCarry I.reverse 1
          have hz : z≤1 := exit_bound I.reverse 1 (by decide)
            (fun a ha => hI a (List.mem_reverse.mp ha))
          have hHeadJ : 10%10+(4+(10+z)/10)=R.headD 0 := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapJ
            simpa only [hAlignJ,padded_scan_cons,Nat.add_zero,List.reverse_cons,
              exit_append,exitCarry,List.headD_cons,z] using he
          omega

#print axioms third_residual_eight_nine_target_head_five
end B537ThirdResidualEightNineHeadFive
end UniformCapLeftTailDynamics
