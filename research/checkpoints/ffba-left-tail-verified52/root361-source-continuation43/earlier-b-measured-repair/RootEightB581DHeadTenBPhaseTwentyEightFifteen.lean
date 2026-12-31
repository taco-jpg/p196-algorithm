import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Earlier phase24/28 coupling for the common q21=1 B row.
The phase23 carry t23 is distinct from the earlier phase20 carry.
The accepted aligned normal-step supplies both phase28 predecessor equations.
All complete maps and literal terminal borders remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadTenBPhaseTwentyEightFifteen

private theorem normal_ten_row (t23 r25 x s k : Nat)
    (ht : t23≤1) (hr : r25≤1) (hs : s≤1) (hk : k≤1)
    (hx : x=6+2*t23+r25)
    (hEq : 2*x+0+s=3+9*k+20*0) :
    t23=0 ∧ r25=0 ∧ x=6 ∧ s=0 := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem normal_fifteen_row (t23 r25 x s k : Nat)
    (ht : t23≤1) (hr : r25≤1) (hs : s≤1) (hk : k≤1)
    (hx : x=6+2*t23+r25)
    (hEq : 2*x+0+s=8+9*k+20*0) :
    t23=1 ∧ r25=0 ∧ x=8 ∧ s=1 := by
  rcases (by omega : k=0 ∨ k=1) with rfl | rfl
  · omega
  · have htOne : t23=1 := by omega
    have hrZero : r25=0 := by omega
    exact ⟨htOne,hrZero,by omega,by omega⟩

/-- The q21=1 phase24 map cannot have both following source/target ports zero
when its SAME source head is at least9. No terminal-state assumption is needed. -/
theorem phase24_lower_nine_zero_ports_impossible
    (U R : List Nat)
    (hLower : 9≤U.headD 0)
    (hImage : bounded (aligned U 0 1))
    (hUReverse : exitCarry U.reverse 1=0)
    (hRReverse : exitCarry R.reverse 0=0)
    (hMap : paddedScan (aligned U 0 1) 1 0
      (2+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]) : False := by
  have hUNe : U≠[] := by
    intro hNil
    have hh : (9 : Nat)≤0 := by
      simpa only [hNil,List.headD_nil] using hLower
    omega
  obtain ⟨x,E,hUWord⟩ := List.exists_cons_of_ne_nil hUNe
  have hxLower : 9≤x := by
    simpa only [hUWord,List.headD_cons] using hLower
  have hQuot : (x+exitCarry E.reverse 1)/10=0 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry] using hUReverse
  have hxNine : x=9 := by omega
  have hEZero : exitCarry E.reverse 1=0 := by omega
  have hImageWord : aligned U 0 1=18::aligned E 0 1 := by
    simp only [hUWord,aligned_cons,hxNine,hEZero,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hG : bounded (aligned E 0 1) := fun n hn =>
    hImage n (by rw [hImageWord]; exact List.mem_cons_of_mem 18 hn)
  have hu : exitCarry (aligned E 0 1).reverse 0≤1 :=
    exit_bound (aligned E 0 1).reverse 0 (by decide)
      (fun n hn => hG n (List.mem_reverse.mp hn))
  have hImageReverse : exitCarry (aligned U 0 1).reverse 0=1 := by
    have hh : (18+exitCarry (aligned E 0 1).reverse 0)/10=1 := by omega
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry] using hh
  have hHead : (12 : Nat)=(R++[4]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    rw [hImageReverse,hImageWord,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh
  cases R with
  | nil =>
    change (12 : Nat)=4 at hHead
    omega
  | cons y F =>
    have hy : y=12 := by
      simpa only [List.cons_append,List.headD_cons] using hHead.symm
    have hRPort : (y+exitCarry F.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hRReverse
    omega

structure PhaseTwentyEightFifteenData
    (U R W T : List Nat) (t23 r25 : Nat) : Prop where
  bounded23 : bounded U
  bounded25 : bounded R
  bounded27 : bounded W
  bounded29 : bounded T
  source23_lower : 9≤U.headD 0
  image24_bounded : bounded (aligned U 0 1)
  image28_bounded : bounded (aligned W 0 1)
  phase23_reverse : exitCarry U.reverse 1=t23
  phase25_reverse : exitCarry R.reverse 0=r25
  phase27_reverse : exitCarry W.reverse 1=0
  phase24_map : paddedScan (aligned U 0 1) 1 0
    (2+t23+exitCarry (aligned U 0 1).reverse 0) 2=R++[4]
  phase28_map : paddedScan (aligned W 0 1) 1 1
    (6+exitCarry (aligned W 0 1).reverse 1) 4=T++[10]
  phase27_state : Terminal16State (W++[16,16]) 5
  phase29_state : Terminal16State (T++[10,13]) 7
  phase23_one : t23=1
  phase25_zero : r25=0
  word27 : W=8::W.tail
  following27_reverse : exitCarry W.tail.reverse 1=1
  following27_bounded : bounded W.tail
  following27_state : Terminal16State (W.tail++[16,16]) 3
  following27_nonempty : W.tail≠[]
  word29 : T=15::T.tail
  following29_nonempty : T.tail≠[]
  image28_word : aligned W 0 1=17::aligned W.tail 0 1
  image28_reverse : exitCarry (aligned W 0 1).reverse 1=1
  following28_image_bounded : bounded (aligned W.tail 0 1)
  following28_frame : AlignedPaddedState W.tail (T.tail++[10]) 0 1 1 8 4 1
  following28_map : paddedScan (aligned W.tail 0 1) 1 1
    (7+exitCarry (aligned W.tail 0 1).reverse 1) 4=T.tail++[10]

/-- The SAME phase24 map eliminates the phase28 target-ten predecessor.
The selected target-fifteen arm retains both complete maps, literal states,
the accepted normal frame, and the complete residual phase28 map. -/
theorem phase24_phase28_b_fifteen
    (U R W T : List Nat) (t23 r25 : Nat)
    (hU : bounded U) (hR : bounded R)
    (hW : bounded W) (hT : bounded T)
    (ht23 : t23≤1) (hr25 : r25≤1)
    (hLower : 9≤U.headD 0)
    (hImage24 : bounded (aligned U 0 1))
    (hImage28 : bounded (aligned W 0 1))
    (hUr : exitCarry U.reverse 1=t23)
    (hRr : exitCarry R.reverse 0=r25)
    (hWr : exitCarry W.reverse 1=0)
    (hWShape : W=(6+2*t23+r25)::W.tail)
    (hWState : Terminal16State (W++[16,16]) 5)
    (hMap24 : paddedScan (aligned U 0 1) 1 0
      (2+t23+exitCarry (aligned U 0 1).reverse 0) 2=R++[4])
    (hMap28 : paddedScan (aligned W 0 1) 1 1
      (6+exitCarry (aligned W 0 1).reverse 1) 4=T++[10])
    (hTarget : T=10::T.tail ∨ T=15::T.tail) :
    PhaseTwentyEightFifteenData U R W T t23 r25 := by
  have hBorderNe : T.tail++[10]≠[] := by
    intro hh
    have hn := congrArg List.length hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hTState : Terminal16State (T++[10,13]) 7 := by
    have hh := padded_terminal16_state
      (aligned W 0 1) (T++[10]) 1 1
      (6+exitCarry (aligned W 0 1).reverse 1) 4 7
      hImage28 (by decide) (by decide) (by decide)
      (by omega) hMap28.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  rcases hTarget with hTen | hFifteen
  · have hFrame : AlignedPaddedState W ((7+3)::(T.tail++[10]))
        0 1 1 7 4 0 := by
      refine ⟨hW,hImage28,by decide,by decide,by decide,hWr,by decide,?_⟩
      refine ⟨1,6+exitCarry (aligned W 0 1).reverse 1,by decide,?_,?_⟩
      · omega
      · have hh := hMap28.trans (congrArg (fun X : List Nat => X++[10]) hTen)
        simpa only [Nat.reduceAdd,List.cons_append] using hh
    obtain ⟨x,S,s,k,hWord,hx,hs,hk,hEq,hNormal⟩ :=
      aligned_padded_normal_step W (T.tail++[10]) 0 1 1 7 4 0 3
        hFrame hBorderNe (by decide) (by decide)
    have hxShape : x=6+2*t23+r25 := by
      have hh := congrArg (fun X : List Nat => X.headD 0)
        (hWord.symm.trans hWShape)
      simpa only [List.headD_cons] using hh
    have hRow := normal_ten_row t23 r25 x s k ht23 hr25 hs hk hxShape hEq
    have hMapZero : paddedScan (aligned U 0 1) 1 0
        (2+exitCarry (aligned U 0 1).reverse 0) 2=R++[4] := by
      simpa only [hRow.1,Nat.add_zero] using hMap24
    exact False.elim (phase24_lower_nine_zero_ports_impossible U R
      hLower hImage24 (hUr.trans hRow.1) (hRr.trans hRow.2.1) hMapZero)
  · have hFrame : AlignedPaddedState W ((7+8)::(T.tail++[10]))
        0 1 1 7 4 0 := by
      refine ⟨hW,hImage28,by decide,by decide,by decide,hWr,by decide,?_⟩
      refine ⟨1,6+exitCarry (aligned W 0 1).reverse 1,by decide,?_,?_⟩
      · omega
      · have hh := hMap28.trans
          (congrArg (fun X : List Nat => X++[10]) hFifteen)
        simpa only [Nat.reduceAdd,List.cons_append] using hh
    obtain ⟨x,S,s,k,hWord,hx,hs,hk,hEq,hNormal⟩ :=
      aligned_padded_normal_step W (T.tail++[10]) 0 1 1 7 4 0 8
        hFrame hBorderNe (by decide) (by decide)
    have hxShape : x=6+2*t23+r25 := by
      have hh := congrArg (fun X : List Nat => X.headD 0)
        (hWord.symm.trans hWShape)
      simpa only [List.headD_cons] using hh
    have hRow := normal_fifteen_row t23 r25 x s k ht23 hr25 hs hk hxShape hEq
    have hWWord : W=8::S := by simpa only [hRow.2.2.1] using hWord
    have hWTail : W.tail=S := by simp only [hWWord,List.tail_cons]
    have hS : bounded S := hNormal.source_bounded
    have hG : bounded (aligned S 0 1) := hNormal.image_bounded
    have hSReverse : exitCarry S.reverse 1=1 :=
      hNormal.source_reverse.trans hRow.2.2.2
    have hSState : Terminal16State (S++[16,16]) 3 := by
      have hh : Terminal16State (8::(S++[16,16])) 5 := by
        simpa only [hWWord,List.cons_append] using hWState
      simpa only [Nat.reduceSub] using
        terminal16_normal_step (S++[16,16]) 5 8 hh (by decide) (by decide)

    have hSNe : S≠[] := by
      intro hNil
      have hh : (16 : Nat)≤13 := by
        simpa only [hNil,List.nil_append,List.cons_append,List.headD_cons,
          Nat.reduceAdd] using
          (terminal16_head_bounds (S++[16,16]) 3 hSState).2
      omega
    have hTTailNe : T.tail≠[] := by
      intro hNil
      have hLengths := congrArg List.length hMap28
      simp only [padded_scan_length,aligned_length,List.length_append,
        List.length_cons,List.length_nil] at hLengths
      have hWLength := congrArg List.length hWWord
      simp only [List.length_cons] at hWLength
      have hTLength := congrArg List.length hFifteen
      simp only [List.length_cons,hNil,List.length_nil] at hTLength
      have hSLength : S.length=0 := by omega
      exact hSNe (List.length_eq_zero.mp hSLength)
    have hImageWord : aligned W 0 1=17::aligned S 0 1 := by
      simp only [hWWord,aligned_cons,hSReverse,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hu : exitCarry (aligned S 0 1).reverse 1≤1 :=
      exit_bound (aligned S 0 1).reverse 1 (by decide)
        (fun y hy => hG y (List.mem_reverse.mp hy))
    have hImageReverse : exitCarry (aligned W 0 1).reverse 1=1 := by
      have hh : (17+exitCarry (aligned S 0 1).reverse 1)/10=1 := by omega
      simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry] using hh
    have hResidual : paddedScan (aligned S 0 1) 1 1
        (7+exitCarry (aligned S 0 1).reverse 1) 4=T.tail++[10] := by
      have hh := hMap28.trans
        (congrArg (fun X : List Nat => X++[10]) hFifteen)
      rw [hImageReverse,hImageWord,padded_scan_cons] at hh
      have hTail := congrArg List.tail hh
      change paddedScan (aligned S 0 1) 1 1
        ((17+exitCarry (aligned S 0 1).reverse 1)%10) 4=T.tail++[10] at hTail
      have hMod : (17+exitCarry (aligned S 0 1).reverse 1)%10=
          7+exitCarry (aligned S 0 1).reverse 1 := by omega
      simpa only [hMod] using hTail
    refine
      { bounded23 := hU
        bounded25 := hR
        bounded27 := hW
        bounded29 := hT
        source23_lower := hLower
        image24_bounded := hImage24
        image28_bounded := hImage28
        phase23_reverse := hUr
        phase25_reverse := hRr
        phase27_reverse := hWr
        phase24_map := hMap24
        phase28_map := hMap28
        phase27_state := hWState
        phase29_state := hTState
        phase23_one := hRow.1
        phase25_zero := hRow.2.1
        word27 := ?_
        following27_reverse := ?_
        following27_bounded := ?_
        following27_state := ?_
        following27_nonempty := ?_
        word29 := hFifteen
        following29_nonempty := hTTailNe
        image28_word := ?_
        image28_reverse := hImageReverse
        following28_image_bounded := ?_
        following28_frame := ?_
        following28_map := ?_ }
    · simpa only [hWTail] using hWWord
    · simpa only [hWTail] using hSReverse
    · simpa only [hWTail] using hS
    · simpa only [hWTail] using hSState
    · simpa only [hWTail] using hSNe
    · simpa only [hWTail] using hImageWord
    · simpa only [hWTail] using hG
    · simpa only [hWTail,hRow.2.2.2] using hNormal
    · simpa only [hWTail] using hResidual

#print axioms phase24_lower_nine_zero_ports_impossible
#print axioms phase24_phase28_b_fifteen
end B581DHeadTenBPhaseTwentyEightFifteen
end UniformCapLeftTailDynamics
