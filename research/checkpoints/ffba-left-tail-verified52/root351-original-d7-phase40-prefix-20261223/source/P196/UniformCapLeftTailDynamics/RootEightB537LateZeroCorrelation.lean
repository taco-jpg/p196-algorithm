import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPrefixAlgebra

/-! The SAME B537 late0 phase20/22/24 maps and original Q25 cover
force the actual Q21 residual reverse1 port to zero. The two
remaining Q23/Q25 correlations retain the independent image port
at the aligned9 boundary and all complete residual maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourB537ForwardSources B537LateZeroPrefixAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateZeroCorrelation

structure B537LateZeroData (S A P X : List Nat) : Prop where
  s_tail_bounded : bounded (S.drop 9)
  s_image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (S.drop 9) 0 0)
  a_prefix : A.take 9=b537ZeroAPrefix (exitCarry (S.drop 9).reverse 0)
  a_tail_bounded : bounded (A.drop 9)
  a_image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (A.drop 9) 1 1)
  a_tail_reverse : exitCarry (A.drop 9).reverse 1=0
  a_tail_nonempty : A.drop 9≠[]
  p_tail_bounded : bounded (P.drop 8)
  p_image_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (P.drop 8) 0 1)
  p_tail_nonempty : P.drop 8≠[]
  phase20 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (S.drop 9) 0 0) 1 0
    (5+exitCarry (S.drop 9).reverse 0+
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (S.drop 9) 0 0).reverse 0) 8=
      A.drop 9++[16]
  correlations :
    ((exitCarry (S.drop 9).reverse 0=0 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (A.drop 9) 1 1).reverse 1=1 ∧
      exitCarry (P.drop 8).reverse 1=0 ∧
      P.take 8=b537ZeroPPrefix 5 ∧ X.take 8=b537ZeroXPrefix 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (A.drop 9) 1 1)
        1 1 0 4=P.drop 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (P.drop 8) 0 1)
        1 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (P.drop 8) 0 1).reverse 0)
        2=X.drop 8++[4]) ∨
     (exitCarry (S.drop 9).reverse 0=1 ∧
      exitCarry (P.drop 8).reverse 1=1 ∧
      P.take 8=b537ZeroPPrefix 7 ∧ X.take 8=b537ZeroXPrefix 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (A.drop 9) 1 1)
        1 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (A.drop 9) 1 1).reverse 1)
        4=P.drop 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (P.drop 8) 0 1)
        1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (P.drop 8) 0 1).reverse 0)
        2=X.drop 8++[4]))

theorem b537_zero_late_correlation
    (S A P X : List Nat)
    (hS : bounded S) (hA : bounded A) (hP : bounded P)
    (hSImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hPImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hS9 : S.take 9=b537SPrefix 0)
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0)
      8=A++[16])
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1)
      4=10::P)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0)
      2=X++[4])
    (hCover : B537OriginalPhase25PrefixCover X) :
    B537LateZeroData S A P X := by
  let R := S.drop 9
  let r := exitCarry R.reverse 0
  let G := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hSWord : S=b537SPrefix 0++R := by
    simpa only [hS9,R] using (List.take_append_drop 9 S).symm
  have hR : bounded R := fun z hz => hS z
    (by rw [hSWord]; exact List.mem_append.mpr (Or.inr hz))
  have hr : r≤1 := exit_bound R.reverse 0 (by decide)
    (fun z hz => hR z (List.mem_reverse.mp hz))
  have hSForward : exitCarry (b537SPrefix 0) 1=0 := by rfl
  have hSAlign :
      N152CarrySeparation.NeutralRunInverse.aligned S 1 0=b537ZeroSImage r++G := by
    rw [hSWord,aligned_append,hSForward,zero_s_alignment r hr]
  have hG : bounded G := fun z hz => hSImage z
    (by rw [hSAlign]; exact List.mem_append.mpr (Or.inr hz))
  have hGbit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have h20Expanded : b537ZeroAPrefix r++
      paddedScan G 1 0 (5+r+exitCarry G.reverse 0) 8=A++[16] := by
    simpa only [hSAlign,zero_phase20_expansion G r hr hGbit] using h20
  have hASize : 9≤A.length := by
    have hh := congrArg List.length h20Expanded
    rw [List.length_append,padded_scan_length,List.length_append] at hh
    change 9+(G.length+1)=A.length+1 at hh
    omega
  have hA9 : A.take 9=b537ZeroAPrefix r := by
    have hh := congrArg (fun L : List Nat => L.take 9) h20Expanded
    rw [List.take_append_of_le_length hASize] at hh
    simpa only [b537ZeroAPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let T := A.drop 9
  let t := exitCarry T.reverse 1
  let I := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hAWord : A=b537ZeroAPrefix r++T := by
    simpa only [hA9,T] using (List.take_append_drop 9 A).symm
  have h20Tail : paddedScan G 1 0 (5+r+exitCarry G.reverse 0) 8=T++[16] := by
    have hh := h20Expanded
    rw [hAWord,List.append_assoc] at hh
    exact List.append_cancel_left hh
  have hT : bounded T := fun z hz => hA z
    (by rw [hAWord]; exact List.mem_append.mpr (Or.inr hz))
  have ht : t≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hAForward : exitCarry (b537ZeroAPrefix r) 0=1 := by
    have hBits : r=0 ∨ r=1 := by omega
    rcases hBits with hZero | hOne
    · rw [hZero]
      rfl
    · rw [hOne]
      rfl
  have hAAlign :
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1=b537ZeroAImage r t++I := by
    rw [hAWord,aligned_append,hAForward,zero_a_alignment r t hr ht]
  have hI : bounded I := fun z hz => hAImage z
    (by rw [hAAlign]; exact List.mem_append.mpr (Or.inr hz))
  let u := exitCarry I.reverse 1
  have hu : u≤1 := exit_bound I.reverse 1 (by decide)
    (fun z hz => hI z (List.mem_reverse.mp hz))
  let z := 4+2*r+t+(9+2*r+t+u)/10
  have hz4 : 4≤z := by dsimp only [z]; omega
  have hz8 : z≤8 := by dsimp only [z]; omega
  have h22Expanded :
      10::(b537ZeroPPrefix z++
        paddedScan I 1 1 ((9+2*r+t+u)%10) 4)=10::P := by
    simpa only [hAAlign,zero_phase22_expansion I r t hr ht hu,z,u] using h22
  have hPFrom : P=b537ZeroPPrefix z++
      paddedScan I 1 1 ((9+2*r+t+u)%10) 4 :=
    (List.cons.inj h22Expanded).2.symm
  have hP8 : P.take 8=b537ZeroPPrefix z := by
    rw [hPFrom]
    simp only [b537ZeroPPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero]
  let V := P.drop 8
  let v := exitCarry V.reverse 1
  let K := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
  have hPWord : P=b537ZeroPPrefix z++V := by
    simpa only [hP8,V] using (List.take_append_drop 8 P).symm
  have h22Tail : paddedScan I 1 1 ((9+2*r+t+u)%10) 4=V :=
    List.append_cancel_left (hPFrom.symm.trans hPWord)
  have hV : bounded V := fun a ha => hP a
    (by rw [hPWord]; exact List.mem_append.mpr (Or.inr ha))
  have hv : v≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hVNe : V≠[] := by
    intro hn
    have hh := congrArg List.length h22Tail
    rw [padded_scan_length,hn,List.length_nil] at hh
    omega
  have hPForward : exitCarry (b537ZeroPPrefix z) 1=0 := by
    have hh : (z+1)/10=0 := by omega
    simpa only [b537ZeroPPrefix,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hh
  have hPAlign :
      N152CarrySeparation.NeutralRunInverse.aligned P 1 1=b537ZeroPImage z v++K := by
    rw [hPWord,aligned_append,hPForward,zero_p_alignment z v hz4 hz8 hv]
  have hK : bounded K := fun a ha => hPImage a
    (by rw [hPAlign]; exact List.mem_append.mpr (Or.inr ha))
  let w := exitCarry K.reverse 0
  have hw : w≤1 := exit_bound K.reverse 0 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  let q := 2*z+1+v
  have hqLow : 9≤q := by dsimp only [q]; omega
  have hqHigh : q≤18 := by dsimp only [q]; omega
  let e := q%10+1+(q+w)/10
  have h24Form :
      paddedScan ([15,6,15,3,2,0,1,q]++K) 0 0
        (1+exitCarry ([15,6,15,3,2,0,1,q]++K).reverse 0) 2=X++[4] := by
    simpa only [hPAlign,b537ZeroPImage,q] using h24
  have h24Expanded : b537ZeroXPrefix e++
      paddedScan K (q/10) 0 ((q+w)%10) 2=X++[4] := by
    simpa only [e,w] using
      (zero_phase24_expansion K q hqHigh hw).symm.trans h24Form
  have hXSize : 8≤X.length := by
    have hh := congrArg List.length h24Expanded
    rw [List.length_append,padded_scan_length,List.length_append] at hh
    change 8+(K.length+1)=X.length+1 at hh
    omega
  have hX8 : X.take 8=b537ZeroXPrefix e := by
    have hh := congrArg (fun L : List Nat => L.take 8) h24Expanded
    rw [List.take_append_of_le_length hXSize] at hh
    simpa only [b537ZeroXPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  have hXWord : X=b537ZeroXPrefix e++X.drop 8 := by
    simpa only [hX8] using (List.take_append_drop 8 X).symm
  have h24Tail : paddedScan K (q/10) 0 ((q+w)%10) 2=X.drop 8++[4] := by
    have hh := h24Expanded
    rw [hXWord,List.append_assoc] at hh
    exact List.append_cancel_left hh
  have hAllowed : e=3 ∨ e=8 := by
    have hh := hCover
    rw [hXWord] at hh
    simpa [B537OriginalPhase25PrefixCover,b537ZeroXPrefix] using hh
  have hFinal : t=0 ∧
      ((r=0 ∧ u=1 ∧ v=0 ∧ P.take 8=b537ZeroPPrefix 5 ∧
        X.take 8=b537ZeroXPrefix 3 ∧ paddedScan I 1 1 0 4=V ∧
        paddedScan K 1 0 (1+w) 2=X.drop 8++[4]) ∨
       (r=1 ∧ v=1 ∧ P.take 8=b537ZeroPPrefix 7 ∧
        X.take 8=b537ZeroXPrefix 8 ∧ paddedScan I 1 1 (1+u) 4=V ∧
        paddedScan K 1 0 (6+w) 2=X.drop 8++[4])) := by
    rcases hAllowed with heThree | heEight
    · have hqEleven : q=11 := by dsimp only [e] at heThree; omega
      have hzFive : z=5 := by dsimp only [q] at hqEleven; omega
      have hvZero : v=0 := by dsimp only [q] at hqEleven; omega
      have hPorts : r=0 ∧ t=0 ∧ u=1 := by
        dsimp only [z] at hzFive
        omega
      have hPad22 : (9+2*r+t+u)%10=0 := by omega
      have hPad24 : (q+w)%10=1+w := by omega
      have hForward24 : q/10=1 := by omega
      exact ⟨hPorts.2.1,Or.inl
        ⟨hPorts.1,hPorts.2.2,hvZero,
          by simpa only [hzFive] using hP8,
          by simpa only [heThree] using hX8,
          by simpa only [hPad22] using h22Tail,
          by simpa only [hForward24,hPad24] using h24Tail⟩⟩
    · have hqSixteen : q=16 := by dsimp only [e] at heEight; omega
      have hzSeven : z=7 := by dsimp only [q] at hqSixteen; omega
      have hvOne : v=1 := by dsimp only [q] at hqSixteen; omega
      have hPorts : r=1 ∧ t=0 := by
        dsimp only [z] at hzSeven
        omega
      have hPad22 : (9+2*r+t+u)%10=1+u := by omega
      have hPad24 : (q+w)%10=6+w := by omega
      have hForward24 : q/10=1 := by omega
      exact ⟨hPorts.2,Or.inr
        ⟨hPorts.1,hvOne,
          by simpa only [hzSeven] using hP8,
          by simpa only [heEight] using hX8,
          by simpa only [hPad22] using h22Tail,
          by simpa only [hForward24,hPad24] using h24Tail⟩⟩
  have hTNe : T≠[] := by
    intro hn
    have hh : exitCarry T.reverse 1=0 := hFinal.1
    simp only [hn,List.reverse_nil,exitCarry] at hh
  exact
    { s_tail_bounded := hR
      s_image_bounded := hG
      a_prefix := hA9
      a_tail_bounded := hT
      a_image_bounded := hI
      a_tail_reverse := hFinal.1
      a_tail_nonempty := hTNe
      p_tail_bounded := hV
      p_image_bounded := hK
      p_tail_nonempty := hVNe
      phase20 := h20Tail
      correlations := hFinal.2 }

#print axioms b537_zero_late_correlation
end B537LateZeroCorrelation
end UniformCapLeftTailDynamics
