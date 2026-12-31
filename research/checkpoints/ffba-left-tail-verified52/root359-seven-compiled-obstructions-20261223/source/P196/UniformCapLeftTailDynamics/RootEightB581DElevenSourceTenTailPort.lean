import P196.UniformCapLeftTailDynamics.RootEightAlignedLowOnePositiveReverseHead

/-! The same complete phase44/46 maps forbid the positive following
reverse0 port after source10 at literal terminal state8. The target
reverse1 port is retained independently. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open AlignedLowOnePositiveReverseHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DElevenSourceTenTailPort

theorem phase44_phase46_state_eight_head_ten_tail_reverse_zero
    (S P Z : List Nat)
    (hS : bounded S) (hP : bounded P) (hZ : bounded Z)
    (hImage44 : bounded (aligned S 1 0))
    (hImage46 : bounded (aligned P 1 1))
    (hState : Terminal16State (S++[4,10]) 8)
    (hTen : S.headD 0=10)
    (hZReverse : exitCarry Z.reverse 1=1)
    (h44 : paddedScan (aligned S 1 0) 0 0
      (3+exitCarry (aligned S 1 0).reverse 0) 8=P++[16])
    (h46 : paddedScan (aligned P 1 1) 0 1
      (6+exitCarry (aligned P 1 1).reverse 1) 4=Z) :
    exitCarry S.tail.reverse 0=0 := by
  obtain ⟨T,hSWord⟩ : ∃ T, S=10::T := by
    cases S with
    | nil =>
      have hBad : (0:Nat)=10 := hTen
      omega
    | cons x T =>
      have hx : x=10 := hTen
      exact ⟨T,congrArg (fun y : Nat => y::T) hx⟩
  have hT : bounded T := fun y hy => hS y
    (by rw [hSWord]; exact List.mem_cons_of_mem 10 hy)
  have hTBit : exitCarry T.reverse 0≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun y hy => hT y (List.mem_reverse.mp hy))
  have hTail : S.tail=T := by simp only [hSWord,List.tail_cons]
  by_cases hTZero : exitCarry T.reverse 0=0
  · simpa only [hTail] using hTZero
  · have hTOne : exitCarry T.reverse 0=1 := by omega
    have hTNe : T≠[] := by
      intro hn
      have hh := hTOne
      simp only [hn,List.reverse_nil,exitCarry] at hh
      omega
    have hTState : Terminal16State (T++[4,10]) 2 := by
      have hh : Terminal16State (10::(T++[4,10])) 8 := by
        simpa only [hSWord,List.cons_append] using hState
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (T++[4,10]) 8 10 hh (by decide) (by decide)
    obtain ⟨x,A,hTWord⟩ : ∃ x A, T=x::A := by
      cases T with
      | nil => exact False.elim (hTNe rfl)
      | cons x A => exact ⟨x,A,rfl⟩
    have hxUpper : x≤12 := by
      have hh := (terminal16_head_bounds (T++[4,10]) 2 hTState).2
      simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hHeadUpper : T.headD 0≤12 := by
      simpa only [hTWord,List.headD_cons] using hxUpper
    have hImage44Word : aligned S 1 0=2::aligned T 1 0 := by
      simp only [hSWord,aligned_cons,hTOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hTImage : bounded (aligned T 1 0) := fun y hy => hImage44 y
      (by rw [hImage44Word]; exact List.mem_cons_of_mem 2 hy)
    have hTImageBit : exitCarry (aligned T 1 0).reverse 0≤1 :=
      exit_bound (aligned T 1 0).reverse 0 (by decide)
        (fun y hy => hTImage y (List.mem_reverse.mp hy))
    have hTImageZero : exitCarry (aligned T 1 0).reverse 0=0 := by
      by_cases hz : exitCarry (aligned T 1 0).reverse 0=0
      · exact hz
      · have ho : exitCarry (aligned T 1 0).reverse 0=1 := by omega
        have hl := aligned_low_one_double_positive_head_lower
          T hT hTImage hTOne ho
        omega
    have hPNe : P≠[] := by
      intro hn
      have hl := congrArg List.length h44
      simp only [padded_scan_length,aligned_length,hSWord,hn,
        List.length_append,List.length_cons,List.length_nil] at hl
      omega
    obtain ⟨p,V,hPWord⟩ : ∃ p V, P=p::V := by
      cases P with
      | nil => exact False.elim (hPNe rfl)
      | cons p V => exact ⟨p,V,rfl⟩
    have hp : p=5 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h44
      simpa only [hImage44Word,hPWord,padded_scan_cons,List.cons_append,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry,hTImageZero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
    subst p
    have hV : bounded V := fun y hy => hP y
      (by rw [hPWord]; exact List.mem_cons_of_mem 5 hy)
    have hTail44 : paddedScan (aligned T 1 0) 0 0 2 8=V++[16] := by
      have hh := congrArg List.tail h44
      simpa only [hImage44Word,hPWord,padded_scan_cons,List.cons_append,
        List.tail_cons,hTImageZero,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod]
        using hh
    have hVNe : V≠[] := by
      intro hn
      have hl := congrArg List.length hTail44
      simp only [padded_scan_length,aligned_length,hTWord,hn,
        List.length_append,List.length_cons,List.length_nil] at hl
      omega
    obtain ⟨v,W,hVWord⟩ : ∃ v W, V=v::W := by
      cases V with
      | nil => exact False.elim (hVNe rfl)
      | cons v W => exact ⟨v,W,rfl⟩
    have hA : bounded A := fun y hy => hT y
      (by rw [hTWord]; exact List.mem_cons_of_mem x hy)
    let a := exitCarry A.reverse 0
    have ha : a≤1 := exit_bound A.reverse 0 (by decide)
      (fun y hy => hA y (List.mem_reverse.mp hy))
    have hSourceCell : (x+a)/10=1 := by
      simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,a] using hTOne
    let g := (x+1)%10+(x+a)%10
    let G := aligned A ((x+1)/10) 0
    have hImageTWord : aligned T 1 0=g::G := by
      simp only [hTWord,aligned_cons,g,G,a]
    have hg : g≤6 := by
      dsimp only [g]
      clear h44 h46 hTail44
      omega
    have hvHead : v=g%10+2 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hTail44
      simpa only [hImageTWord,hVWord,padded_scan_cons,Nat.add_zero,
        List.cons_append,List.headD_cons] using hh.symm
    have hvUpper : v≤8 := by omega
    have hW : bounded W := fun y hy => hV y
      (by rw [hVWord]; exact List.mem_cons_of_mem v hy)
    have hWBit : exitCarry W.reverse 1≤1 :=
      exit_bound W.reverse 1 (by decide)
        (fun y hy => hW y (List.mem_reverse.mp hy))
    have hVZero : exitCarry V.reverse 1=0 := by
      have hq : (v+exitCarry W.reverse 1)/10=0 := by omega
      simpa only [hVWord,List.reverse_cons,exit_append,exitCarry] using hq
    have hImage46Word : aligned P 1 1=11::aligned V 0 1 := by
      simp only [hPWord,aligned_cons,hVZero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hVImage : bounded (aligned V 0 1) := fun y hy => hImage46 y
      (by rw [hImage46Word]; exact List.mem_cons_of_mem 11 hy)
    have hVImageBit : exitCarry (aligned V 0 1).reverse 1≤1 :=
      exit_bound (aligned V 0 1).reverse 1 (by decide)
        (fun y hy => hVImage y (List.mem_reverse.mp hy))
    have hImage46Reverse : exitCarry (aligned P 1 1).reverse 1=1 := by
      have hq : (11+exitCarry (aligned V 0 1).reverse 1)/10=1 := by omega
      simpa only [hImage46Word,List.reverse_cons,exit_append,exitCarry] using hq
    have hZNe : Z≠[] := by
      intro hn
      have hl := congrArg List.length h46
      simp only [padded_scan_length,aligned_length,hn,List.length_nil] at hl
      omega
    obtain ⟨z,K,hZWord⟩ : ∃ z K, Z=z::K := by
      cases Z with
      | nil => exact False.elim (hZNe rfl)
      | cons z K => exact ⟨z,K,rfl⟩
    have hz : z=8 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h46
      rw [hImage46Reverse,hImage46Word,padded_scan_cons] at hh
      simpa only [hZWord,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
    have hK : bounded K := fun y hy => hZ y
      (by rw [hZWord]; exact List.mem_cons_of_mem z hy)
    have hKBit : exitCarry K.reverse 1≤1 :=
      exit_bound K.reverse 1 (by decide)
        (fun y hy => hK y (List.mem_reverse.mp hy))
    have hTargetCell : (8+exitCarry K.reverse 1)/10=1 := by
      simpa only [hZWord,hz,List.reverse_cons,exit_append,exitCarry] using hZReverse
    omega

#print axioms phase44_phase46_state_eight_head_ten_tail_reverse_zero
end B581DElevenSourceTenTailPort
end UniformCapLeftTailDynamics
