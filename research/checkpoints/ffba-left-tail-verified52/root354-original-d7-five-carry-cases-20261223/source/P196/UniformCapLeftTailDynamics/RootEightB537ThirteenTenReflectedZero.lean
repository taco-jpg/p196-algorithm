import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! In the retained P13/source10 branch, a positive reflected image
after the phase4 source9 forces phase6 and phase8 heads14,14, then
a Q9 tail head at most2. Its original positive aligned-image port
excludes that case. All three maps remain complete.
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
namespace B537ThirteenTenReflectedZero

theorem thirteen_ten_phase4_reflected_zero
    (H W Y U : List Nat)
    (hHr : exitCarry H.reverse 1=0)
    (hHImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 1 1))
    (hPhase4 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1).reverse 1) 4=
          W++[10])
    (hW : bounded W)
    (hWImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 1))
    (hWTerminal : Terminal16State (W++[10,13]) 4)
    (hPhase6 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 0) 2=Y)
    (hY : bounded Y)
    (hYImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0))
    (hPhase8 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0) 1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 0).reverse 0) 8=
        U++[16])
    (hU : bounded U)
    (hUImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1))
    (hUr : exitCarry U.reverse 1=0)
    (hUImageOne : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1=1) :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 1=0 := by
  let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 1
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hHImage z (List.mem_reverse.mp hz))
  by_cases hZero : q=0
  · exact hZero
  · have hOne : q=1 := by omega
    have hWne : W≠[] := by
      intro hn
      have hh := congrArg List.length hPhase4
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hh
      simp only [hn,List.length_cons,List.length_append,List.length_nil] at hh
      omega
    obtain ⟨w,A,hWWord⟩ : ∃ w A, W=w::A := by
      cases W with
      | nil => exact False.elim (hWne rfl)
      | cons w A => exact ⟨w,A,rfl⟩
    have hA : bounded A := fun z hz => hW z
      (by rw [hWWord]; exact List.mem_cons_of_mem w hz)
    have hRAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1=9::G := by
      simp only [aligned_cons,hHr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hWHead : 9+(4+(9+q)/10)=w := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hPhase4
      rw [hRAlign,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,
        hWWord,List.cons_append,List.headD_cons,Nat.add_zero,Nat.reduceMod,q] using hh
    have hw : w=14 := by omega
    let c := exitCarry A.reverse 1
    have hc : c≤1 := exit_bound A.reverse 1 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hATerminal : Terminal16State (14::(A++[10,13])) 4 := by
      simpa only [hWWord,hw,List.cons_append] using hWTerminal
    have hcZero : c=0 := by
      by_cases h : c=0
      · exact h
      · have hcOne : c=1 := by omega
        have hBound : bounded (A++[10,13]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hA z hz
          · have hCases : z=10 ∨ z=13 := by
              simpa only [List.mem_cons,List.mem_singleton] using hz
            rcases hCases with rfl | rfl <;> decide
        have hPort : exitCarry (A++[10,13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.cons_append,List.nil_append,exit_append,exitCarry,
            Nat.reduceAdd,Nat.reduceDiv,c] using hcOne
        exact False.elim (terminal16_excess_reverse_impossible
          (A++[10,13]) 4 hATerminal hBound hPort)
    let I := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hWAlign : N152CarrySeparation.NeutralRunInverse.aligned W 0 1=8::I := by
      simp only [hWWord,hw,aligned_cons,c,hcZero,I,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hI : bounded I := fun z hz => hWImage z
      (by rw [hWAlign]; exact List.mem_cons_of_mem 8 hz)
    let v := exitCarry I.reverse 0
    have hv : v≤1 := exit_bound I.reverse 0 (by decide)
      (fun z hz => hI z (List.mem_reverse.mp hz))
    have hYne : Y≠[] := by
      intro hn
      have hh := congrArg List.length hPhase6
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hh
      simp only [hn,List.length_nil] at hh
      omega
    obtain ⟨y,D,hYWord⟩ : ∃ y D, Y=y::D := by
      cases Y with
      | nil => exact False.elim (hYne rfl)
      | cons y D => exact ⟨y,D,rfl⟩
    have hYHead : (8+1)%10+(5+(8+v)/10)=y := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hPhase6
      rw [hWAlign,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,hYWord,List.headD_cons,v]
        using hh
    have hy : y=14 := by omega
    have hD : bounded D := fun z hz => hY z
      (by rw [hYWord]; exact List.mem_cons_of_mem y hz)
    let s := exitCarry D.reverse 0
    have hs : s≤1 := exit_bound D.reverse 0 (by decide)
      (fun z hz => hD z (List.mem_reverse.mp hz))
    let g := (14+1)%10+(14+s)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
    have hYAlign : N152CarrySeparation.NeutralRunInverse.aligned Y 1 0=g::J := by
      simp only [hYWord,hy,aligned_cons,g,J,s,Nat.reduceAdd,Nat.reduceDiv]
    have hJ : bounded J := fun z hz => hYImage z
      (by rw [hYAlign]; exact List.mem_cons_of_mem g hz)
    let t := exitCarry J.reverse 0
    have ht : t≤1 := exit_bound J.reverse 0 (by decide)
      (fun z hz => hJ z (List.mem_reverse.mp hz))
    have hUne : U≠[] := by
      intro hn
      simp only [hn,List.reverse_nil,exitCarry] at hUr
    obtain ⟨u,F,hUWord⟩ : ∃ u F, U=u::F := by
      cases U with
      | nil => exact False.elim (hUne rfl)
      | cons u F => exact ⟨u,F,rfl⟩
    have hUHead : (g+1)%10+(g+t)/10=u := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hPhase8
      rw [hYAlign,padded_scan_cons] at hh
      simpa only [List.reverse_cons,exit_append,exitCarry,
        hUWord,List.cons_append,List.headD_cons,t] using hh
    have hu : u≤2 := by
      dsimp only [g] at hUHead
      omega
    have hF : bounded F := fun z hz => hU z
      (by rw [hUWord]; exact List.mem_cons_of_mem u hz)
    let r := exitCarry F.reverse 1
    have hr : r≤1 := exit_bound F.reverse 1 (by decide)
      (fun z hz => hF z (List.mem_reverse.mp hz))
    let a := (u+1)%10+(u+r)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned F ((u+1)/10) 1
    have hUAlign : N152CarrySeparation.NeutralRunInverse.aligned U 1 1=a::K := by
      simp only [hUWord,aligned_cons,a,K,r]
    have hK : bounded K := fun z hz => hUImage z
      (by rw [hUAlign]; exact List.mem_cons_of_mem a hz)
    have hKBit : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
      (fun z hz => hK z (List.mem_reverse.mp hz))
    have hImageCell : (a+exitCarry K.reverse 1)/10=1 := by
      simpa only [hUAlign,List.reverse_cons,exit_append,exitCarry] using hUImageOne
    have hSmall : a≤6 := by
      dsimp only [a]
      omega
    exact False.elim (by omega)

#print axioms thirteen_ten_phase4_reflected_zero
end B537ThirteenTenReflectedZero
end UniformCapLeftTailDynamics
