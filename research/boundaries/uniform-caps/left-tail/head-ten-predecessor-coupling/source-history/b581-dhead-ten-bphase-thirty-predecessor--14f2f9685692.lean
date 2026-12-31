import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The B-row phase32 cut and its SAME phase30 predecessor.
The accepted aligned normal-step supplies the predecessor equation.
All complete maps, literal borders and independent image carries remain.
SOURCE_ONLY_NOT_COMPILED. -/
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
namespace B581DHeadTenBPhaseThirtyPredecessor

private theorem phase32_state_eight_first_cell
    (x r u b v : Nat) (hx : 7≤x) (hr : r≤1) (hu : u≤1)
    (hSource : (x+r)/10=0)
    (hHead : ((x+1)%10+(x+r)%10+1)%10+
      (3+(((x+1)%10+(x+r)%10+u)/10))=b)
    (hTarget : (b+v)/10=0) :
    x=9 ∧ r=0 := by
  have hCases : x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hCases with h7 | h8 | h9
  · subst x
    omega
  · subst x
    omega
  · exact ⟨h9,by omega⟩

private theorem phase30_normal_rows
    (x s k : Nat) (hs : s≤1) (hk : k≤1)
    (h : 2*x+0+s=1+9*k+20*1) :
    (x=10 ∧ s=1) ∨ (x=15 ∧ s=0) := by
  have hCases : k=0 ∨ k=1 := by omega
  rcases hCases with h0 | h1
  · exact Or.inl (by constructor <;> omega)
  · exact Or.inr (by constructor <;> omega)

/-- This source9 is the actual next cell after W31's literal second16.
It is not the unrelated phase43 source9 branch. -/
theorem phase32_state_eight_zero_source_nine
    (A B : List Nat)
    (hA : bounded A) (hB : bounded B)
    (hImage : bounded (aligned A 1 0))
    (hState : Terminal16State (A++[10]) 8)
    (hAr : exitCarry A.reverse 0=0)
    (hBr : exitCarry B.reverse 1=0)
    (hMap : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=B++[16]) :
    A≠[] ∧ B≠[] ∧ A=9::A.tail ∧
      exitCarry A.tail.reverse 0=0 ∧
      bounded A.tail ∧ Terminal16State (A.tail++[10]) 1 := by
  have hBNe : B≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hBr
    exact (by decide : ¬(1 : Nat)=0) hBad
  have hANe : A≠[] := by
    intro hNil
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,hNil,List.length_nil,
      List.length_append,List.length_cons] at hh
    have hBLength : B.length=0 := by omega
    exact hBNe (List.length_eq_zero.mp hBLength)
  obtain ⟨x,E,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  obtain ⟨b,J,hBWord⟩ := List.exists_cons_of_ne_nil hBNe
  have hE : bounded E := fun y hy => hA y
    (by rw [hAWord]; exact List.mem_cons_of_mem x hy)
  have hJ : bounded J := fun y hy => hB y
    (by rw [hBWord]; exact List.mem_cons_of_mem b hy)
  let r := exitCarry E.reverse 0
  have hr : r≤1 := exit_bound E.reverse 0 (by decide)
    (fun y hy => hE y (List.mem_reverse.mp hy))
  let g := (x+1)%10+(x+r)%10
  let G := aligned E ((x+1)/10) 0
  have hImageWord : aligned A 1 0=g::G := by
    simp only [hAWord,aligned_cons,g,G,r]
  have hG : bounded G := fun y hy => hImage y
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  let v := exitCarry J.reverse 1
  have hSource : (x+r)/10=0 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,r] using hAr
  have hTarget : (b+v)/10=0 := by
    simpa only [hBWord,List.reverse_cons,exit_append,exitCarry,v] using hBr
  have hImageReverse :
      exitCarry (aligned A 1 0).reverse 0=(g+u)/10 := by
    simp only [hImageWord,List.reverse_cons,exit_append,exitCarry,u]
  have hLower := (terminal16_head_bounds (A++[10]) 8 hState).1
  have hx : 7≤x := by
    have hh : 8≤x+1 := by
      simpa only [hAWord,List.cons_append,List.headD_cons] using hLower
    omega
  have hHead : (g+1)%10+(3+(g+u)/10)=b := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    rw [hImageReverse,hImageWord,padded_scan_cons,hBWord] at hh
    simpa only [List.cons_append,List.headD_cons,u] using hh
  have hNine := phase32_state_eight_first_cell x r u b v hx hr hu
    hSource (by simpa only [g] using hHead) hTarget
  have hWord : A=9::E := by simpa only [hNine.1] using hAWord
  have hEReverse : exitCarry E.reverse 0=0 := hNine.2
  have hEState : Terminal16State (E++[10]) 1 := by
    have hh : Terminal16State (9::(E++[10])) 8 := by
      simpa only [hWord,List.cons_append] using hState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (E++[10]) 8 9 hh (by decide) (by decide)
  refine ⟨hANe,hBNe,?_,?_,?_,?_⟩
  · simpa only [hWord,List.tail_cons]
  · simpa only [hWord,List.tail_cons] using hEReverse
  · simpa only [hWord,List.tail_cons] using hE
  · simpa only [hWord,List.tail_cons] using hEState

structure PhaseThirtyNineTargetData (T A : List Nat) : Prop where
  source_bounded : bounded T
  image_bounded : bounded (aligned T 0 1)
  source_nonempty : T≠[]
  target_word : A=9::A.tail
  target_tail_nonempty : A.tail≠[]
  source_reverse : exitCarry T.reverse 1=1
  source_state : Terminal16State (T++[10,13]) 7
  complete_map : paddedScan (aligned T 0 1) 1 0
    (7+exitCarry (aligned T 0 1).reverse 0) 2=A
  source_tail_bounded : bounded T.tail
  image_tail_bounded : bounded (aligned T.tail 1 1)
  normal_state : AlignedPaddedState T.tail A.tail 1 1 0 1 2
    (exitCarry T.tail.reverse 1)
  alternatives :
    (T=10::T.tail ∧ exitCarry T.tail.reverse 1=1 ∧
      exitCarry (aligned T 0 1).reverse 0=0 ∧
      aligned T 0 1=1::aligned T.tail 1 1 ∧
      Terminal16State (T.tail++[10,13]) 3 ∧
      paddedScan (aligned T.tail 1 1) 0 0
        (1+exitCarry (aligned T.tail 1 1).reverse 0) 2=A.tail) ∨
    (T=15::T.tail ∧ exitCarry T.tail.reverse 1=0 ∧
      exitCarry (aligned T 0 1).reverse 0=1 ∧
      aligned T 0 1=10::aligned T.tail 1 1 ∧
      Terminal16State (T.tail++[10,13]) 8 ∧
      paddedScan (aligned T.tail 1 1) 1 0
        (exitCarry (aligned T.tail 1 1).reverse 0) 2=A.tail)


/-- The original phase30 map into a literal nine. The output tail is
proved nonempty from the full map; the source tail remains arbitrary. -/
theorem phase30_nine_target_predecessor
    (T E : List Nat)
    (hT : bounded T) (hImage : bounded (aligned T 0 1))
    (hTr : exitCarry T.reverse 1=1)
    (hState : Terminal16State (T++[10,13]) 7)
    (hMap : paddedScan (aligned T 0 1) 1 0
      (7+exitCarry (aligned T 0 1).reverse 0) 2=9::E) :
    PhaseThirtyNineTargetData T (9::E) := by
  have hTNe : T≠[] := by
    intro hNil
    subst T
    have hh := congrArg (fun X : List Nat => X.headD 0) hMap
    change (10 : Nat)=9 at hh
    omega
  have hENe : E≠[] := by
    intro hNil
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_cons,
      hNil,List.length_nil] at hh
    have hTLength : T.length=0 := by omega
    exact hTNe (List.length_eq_zero.mp hTLength)
  have hAligned : AlignedPaddedState T ((8+1)::E) 0 1 0 8 2 1 := by
    refine ⟨hT,hImage,by decide,by decide,by decide,hTr,by decide,?_⟩
    refine ⟨1,7+exitCarry (aligned T 0 1).reverse 0,by decide,?_,?_⟩
    · omega
    · simpa only [Nat.reduceAdd] using hMap
  obtain ⟨x,N,s,k,hTWord,hx,hs,hk,hEq,hNormal⟩ :=
    aligned_padded_normal_step T E 0 1 0 8 2 1 1
      hAligned hENe (by decide) (by decide)
  have hNTail : T.tail=N := by simp only [hTWord,List.tail_cons]
  have hN : bounded N := hNormal.source_bounded
  have hG : bounded (aligned N 1 1) := hNormal.image_bounded
  have hS : exitCarry N.reverse 1=s := hNormal.source_reverse
  have hu : exitCarry (aligned N 1 1).reverse 0≤1 :=
    exit_bound (aligned N 1 1).reverse 0 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
  refine
    { source_bounded := hT
      image_bounded := hImage
      source_nonempty := hTNe
      target_word := rfl
      target_tail_nonempty := hENe
      source_reverse := hTr
      source_state := hState
      complete_map := hMap
      source_tail_bounded := ?_
      image_tail_bounded := ?_
      normal_state := ?_
      alternatives := ?_ }
  · simpa only [hNTail] using hN
  · simpa only [hNTail] using hG
  · simpa only [hNTail,List.tail_cons,hS] using hNormal
  · rcases phase30_normal_rows x s k hs hk hEq with hTen | hFifteen
    · have hWord : T=10::N := by simpa only [hTen.1] using hTWord
      have hNReverse : exitCarry N.reverse 1=1 := hS.trans hTen.2
      have hImageWord : aligned T 0 1=1::aligned N 1 1 := by
        simp only [hWord,aligned_cons,hNReverse,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hImageReverse : exitCarry (aligned T 0 1).reverse 0=0 := by
        have hh : (1+exitCarry (aligned N 1 1).reverse 0)/10=0 := by omega
        simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry] using hh
      have hNState : Terminal16State (N++[10,13]) 3 := by
        have hh : Terminal16State (10::(N++[10,13])) 7 := by
          simpa only [hWord,List.cons_append] using hState
        simpa only [Nat.reduceSub] using
          terminal16_normal_step (N++[10,13]) 7 10 hh (by decide) (by decide)
      have hResidual :
          paddedScan (aligned N 1 1) 0 0
            (1+exitCarry (aligned N 1 1).reverse 0) 2=E := by
        have hh := hMap
        rw [hImageReverse,hImageWord,padded_scan_cons] at hh
        have ht := congrArg List.tail hh
        change paddedScan (aligned N 1 1) 0 0
          ((1+exitCarry (aligned N 1 1).reverse 0)%10) 2=E at ht
        have hm : (1+exitCarry (aligned N 1 1).reverse 0)%10=
            1+exitCarry (aligned N 1 1).reverse 0 :=
          Nat.mod_eq_of_lt (by omega)
        simpa only [hm] using ht
      apply Or.inl
      simpa only [hNTail,List.tail_cons] using
        (show T=10::N ∧ exitCarry N.reverse 1=1 ∧
          exitCarry (aligned T 0 1).reverse 0=0 ∧
          aligned T 0 1=1::aligned N 1 1 ∧
          Terminal16State (N++[10,13]) 3 ∧
          paddedScan (aligned N 1 1) 0 0
            (1+exitCarry (aligned N 1 1).reverse 0) 2=E from
          ⟨hWord,hNReverse,hImageReverse,hImageWord,hNState,hResidual⟩)
    · have hWord : T=15::N := by simpa only [hFifteen.1] using hTWord
      have hNReverse : exitCarry N.reverse 1=0 := hS.trans hFifteen.2
      have hImageWord : aligned T 0 1=10::aligned N 1 1 := by
        simp only [hWord,aligned_cons,hNReverse,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      have hImageReverse : exitCarry (aligned T 0 1).reverse 0=1 := by
        have hh : (10+exitCarry (aligned N 1 1).reverse 0)/10=1 := by omega
        simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry] using hh
      have hNState : Terminal16State (N++[10,13]) 8 := by
        have hh : Terminal16State (15::(N++[10,13])) 7 := by
          simpa only [hWord,List.cons_append] using hState
        simpa only [Nat.reduceSub] using
          terminal16_normal_step (N++[10,13]) 7 15 hh (by decide) (by decide)
      have hResidual :
          paddedScan (aligned N 1 1) 1 0
            (exitCarry (aligned N 1 1).reverse 0) 2=E := by
        have hh := hMap
        rw [hImageReverse,hImageWord,padded_scan_cons] at hh
        have ht := congrArg List.tail hh
        change paddedScan (aligned N 1 1) 1 0
          ((10+exitCarry (aligned N 1 1).reverse 0)%10) 2=E at ht
        have hm : (10+exitCarry (aligned N 1 1).reverse 0)%10=
            exitCarry (aligned N 1 1).reverse 0 := by omega
        simpa only [hm] using ht
      apply Or.inr
      simpa only [hNTail,List.tail_cons] using
        (show T=15::N ∧ exitCarry N.reverse 1=0 ∧
          exitCarry (aligned T 0 1).reverse 0=1 ∧
          aligned T 0 1=10::aligned N 1 1 ∧
          Terminal16State (N++[10,13]) 8 ∧
          paddedScan (aligned N 1 1) 1 0
            (exitCarry (aligned N 1 1).reverse 0) 2=E from
          ⟨hWord,hNReverse,hImageReverse,hImageWord,hNState,hResidual⟩)

/-- A SAME-word phase30/32 attachment. Both phase30 alternatives and all
original complete maps and states remain in the result. -/
theorem same_phase30_phase32_b_predecessor
    (T A B : List Nat)
    (hT : bounded T) (hA : bounded A) (hB : bounded B)
    (hImage30 : bounded (aligned T 0 1))
    (hImage32 : bounded (aligned A 1 0))
    (hTState : Terminal16State (T++[10,13]) 7)
    (hAState : Terminal16State (A++[10]) 8)
    (hTr : exitCarry T.reverse 1=1)
    (hAr : exitCarry A.reverse 0=0)
    (hBr : exitCarry B.reverse 1=0)
    (hMap30 : paddedScan (aligned T 0 1) 1 0
      (7+exitCarry (aligned T 0 1).reverse 0) 2=A)
    (hMap32 : paddedScan (aligned A 1 0) 1 0
      (3+exitCarry (aligned A 1 0).reverse 0) 8=B++[16]) :
    (A≠[] ∧ B≠[] ∧ A=9::A.tail ∧
      exitCarry A.tail.reverse 0=0 ∧ bounded A.tail ∧
      Terminal16State (A.tail++[10]) 1) ∧
    PhaseThirtyNineTargetData T A := by
  have hCut := phase32_state_eight_zero_source_nine A B
    hA hB hImage32 hAState hAr hBr hMap32
  have hMap : paddedScan (aligned T 0 1) 1 0
      (7+exitCarry (aligned T 0 1).reverse 0) 2=9::A.tail :=
    hMap30.trans hCut.2.2.1
  have hPredecessor := phase30_nine_target_predecessor T A.tail
    hT hImage30 hTr hTState hMap
  refine ⟨hCut,?_⟩
  exact Eq.mpr (congrArg (PhaseThirtyNineTargetData T) hCut.2.2.1) hPredecessor

#print axioms phase32_state_eight_zero_source_nine
#print axioms phase30_nine_target_predecessor
#print axioms same_phase30_phase32_b_predecessor
end B581DHeadTenBPhaseThirtyPredecessor
end UniformCapLeftTailDynamics
