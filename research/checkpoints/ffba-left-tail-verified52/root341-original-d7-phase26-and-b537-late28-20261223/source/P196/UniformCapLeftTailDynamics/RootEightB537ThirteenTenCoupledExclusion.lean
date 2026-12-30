import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenTen

/-! The retained next5/8 alternatives both force phase4 heads13,18.
The SAME phase6 map then forces heads13,15+e, and the SAME phase8
map forces Q9 heads9,10+2e+d. Its original reverse1=0 port
excludes the second head. No right border or port is discarded.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537ThirteenTenFiveEight
open B537OriginalSecondOpeningThirteenTen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirteenTenCoupledExclusion

theorem thirteen_ten_coupled_impossible
    (P H W Y U : List Nat)
    (hData : ThirteenTenCoupledData P H W Y U) : False := by
  have hHHead : ∃ b J, (b=4 ∨ b=9) ∧ H=b::J ∧ exitCarry J.reverse 1=0 := by
    obtain ⟨A,J,hA,hAImage,hJ,hCases⟩ := hData.following
    rcases hCases with
      ⟨hPWord,hHWord,hAr,hATerminal,hJTerminal,hJImage,hJr,hJImageZero,hMap⟩ |
      ⟨hPWord,hHWord,hAr,hATerminal,hJTerminal,hJImage,hJr,hJImageZero,hMap⟩
    · exact ⟨4,J,Or.inl rfl,hHWord,hJr⟩
    · exact ⟨9,J,Or.inr rfl,hHWord,hJr⟩
  obtain ⟨b,J,hB,hHWord,hJr⟩ := hHHead
  let G := N152CarrySeparation.NeutralRunInverse.aligned J ((b+1)/10) 1
  have hNine : (b+1)%10+b%10=9 := by
    rcases hB with hB | hB <;>
      simp only [hB,Nat.reduceAdd,Nat.reduceMod]
  have hHAlign : N152CarrySeparation.NeutralRunInverse.aligned H 1 1=9::G := by
    simp only [hHWord,aligned_cons,hJr,Nat.add_zero,hNine,G]
  have hG : bounded G := fun z hz => hData.h_image_bounded z
    (by rw [hHAlign]; exact List.mem_cons_of_mem 9 hz)
  have hImageCell : (9+exitCarry G.reverse 1)/10=0 := by
    simpa only [hHAlign,List.reverse_cons,exit_append,exitCarry]
      using hData.h_image_zero
  have hGZero : exitCarry G.reverse 1=0 := by omega
  have hRAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (9::H) 1 1=9::9::G := by
    simp only [aligned_cons,hData.h_reverse,hHAlign,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hScan4 : 13::18::paddedScan G 0 1 9 4=W++[10] := by
    simpa only [hRAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hGZero,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hData.phase4
  have hWLength : 2≤W.length := by
    have hh := congrArg List.length hScan4
    rw [List.length_cons,List.length_cons,padded_scan_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨w0,w1,F,hWShape⟩ : ∃ w0 w1 F, W=w0::w1::F := by
    cases W with
    | nil =>
      simp only [List.length_nil] at hWLength
      omega
    | cons w0 W1 =>
      cases W1 with
      | nil =>
        simp only [List.length_cons,List.length_nil] at hWLength
        omega
      | cons w1 F => exact ⟨w0,w1,F,rfl⟩
  have hw0 : w0=13 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hScan4
    simpa only [hWShape,List.cons_append,List.headD_cons] using hh.symm
  have hw1 : w1=18 := by
    have hh := congrArg (fun L : List Nat => L.tail.headD 0) hScan4
    simpa only [hWShape,List.cons_append,List.tail_cons,List.headD_cons] using hh.symm
  have hWWord : W=13::18::F := by rw [hWShape,hw0,hw1]
  have hF : bounded F := fun z hz => hData.w_bounded z
    (by rw [hWWord]; exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem 18 hz))
  let e := exitCarry F.reverse 1
  have he : e≤1 := exit_bound F.reverse 1 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have h18Port : exitCarry (18::F).reverse 1=1 := by
    have hh : (18+e)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,e] using hh
  let q := (18+1)%10+(18+e)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned F 1 1
  have hWAlign : N152CarrySeparation.NeutralRunInverse.aligned W 0 1=7::q::I := by
    simp only [hWWord,aligned_cons,h18Port,e,q,I,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hI : bounded I := fun z hz => hData.w_image_bounded z
    (by rw [hWAlign]; exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem q hz))
  let v := exitCarry I.reverse 0
  have hv : v≤1 := exit_bound I.reverse 0 (by decide)
    (fun z hz => hI z (List.mem_reverse.mp hz))
  have hQValue : q=17+e := by
    dsimp only [q]
    omega
  have hQCarry : (q+v)/10=1 := by omega
  have hQHead : q%10+8=15+e := by omega
  let D := paddedScan I (q/10) 0 ((q+v)%10) 2
  have hYBefore : 13::(q%10+8)::D=Y := by
    simpa only [hWAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      v,hQCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,D]
      using hData.phase6
  have hYWord : Y=13::(15+e)::D := by
    simpa only [hQHead] using hYBefore.symm
  have hD : bounded D := fun z hz => hData.y_bounded z
    (by rw [hYWord]; exact List.mem_cons_of_mem 13 (List.mem_cons_of_mem (15+e) hz))
  let d := exitCarry D.reverse 0
  have hd : d≤1 := exit_bound D.reverse 0 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  have hYTailPort : exitCarry ((15+e)::D).reverse 0=1 := by
    have hh : (15+e+d)/10=1 := by omega
    simpa only [List.reverse_cons,exit_append,exitCarry,d] using hh
  let g := (15+e+1)%10+(15+e+d)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
  have hYLow : (15+e+1)/10=1 := by omega
  have hYAlign : N152CarrySeparation.NeutralRunInverse.aligned Y 1 0=8::g::K := by
    simp only [hYWord,aligned_cons,hYTailPort,g,K,d,hYLow,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hK : bounded K := fun z hz => hData.y_image_bounded z
    (by rw [hYAlign]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem g hz))
  let k := exitCarry K.reverse 0
  have hk : k≤1 := exit_bound K.reverse 0 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hGValue : g=11+2*e+d := by
    dsimp only [g]
    omega
  have hGCarry : (g+k)/10=1 := by omega
  have hGHead : g%10+9=10+2*e+d := by omega
  have hScan8 :
      9::(g%10+9)::paddedScan K (g/10) 0 ((g+k)%10) 8=U++[16] := by
    simpa only [hYAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      k,hGCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hData.phase8
  have hUne : U≠[] := by
    intro hn
    have hh := hData.u_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
  obtain ⟨u,V,hUShape⟩ : ∃ u V, U=u::V := by
    cases U with
    | nil => exact False.elim (hUne rfl)
    | cons u V => exact ⟨u,V,rfl⟩
  have hu : u=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hScan8
    simpa only [hUShape,List.cons_append,List.headD_cons] using hh.symm
  have hVCell : (9+exitCarry V.reverse 1)/10=0 := by
    simpa only [hUShape,hu,List.reverse_cons,exit_append,exitCarry]
      using hData.u_reverse
  have hVr : exitCarry V.reverse 1=0 := by omega
  have hVne : V≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hVr
  obtain ⟨z,N,hVShape⟩ : ∃ z N, V=z::N := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons z N => exact ⟨z,N,rfl⟩
  have hVHeadPort : (z+exitCarry N.reverse 1)/10=0 := by
    simpa only [hVShape,List.reverse_cons,exit_append,exitCarry] using hVr
  have hz : z≤9 := by omega
  have hSecond : g%10+9=z := by
    have hh := congrArg (fun L : List Nat => L.tail.headD 0) hScan8
    simpa only [hUShape,hVShape,List.cons_append,List.tail_cons,List.headD_cons] using hh
  omega

#print axioms thirteen_ten_coupled_impossible
end B537ThirteenTenCoupledExclusion
end UniformCapLeftTailDynamics
