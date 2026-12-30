import P196.UniformCapLeftTailDynamics.RootEightTerminalTenAppendedTenReverseZero

/-! The actual zero reflected image after the P13/source10 branch
leaves source5 with positive following port, or source8 with zero
following port. The source5/zero-port deficit is removed by the
existing literal-[10] exclusion. Both complete phase2 tails remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open TerminalTenAppendedTenReverseZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirteenTenFiveEight

def ThirteenTenFollowingCases (P H : List Nat) : Prop :=
  ∃ A J, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) ∧ bounded J ∧
    ((P=5::A ∧ H=4::J ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 10 ∧ Terminal16State J 3 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) ∧
      exitCarry J.reverse 1=0 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 0 1).reverse 1=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0) 8=
            J++[16]) ∨
     (P=8::A ∧ H=9::J ∧ exitCarry A.reverse 0=0 ∧
      Terminal16State (A++[10]) 2 ∧ Terminal16State J 8 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=0 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0) 8=
            J++[16]))

theorem thirteen_ten_five_eight_cases
    (P H : List Nat)
    (hP : bounded P)
    (hPImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 0))
    (hPr : exitCarry P.reverse 0=0)
    (hPTerminal : Terminal16State (P++[10]) 6)
    (hH : bounded H)
    (hHImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 1 1))
    (hHr : exitCarry H.reverse 1=0)
    (hHTerminal : Terminal16State H 1)
    (hHImageZero : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 1=0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 0) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 0).reverse 0) 8=H++[16]) :
    ThirteenTenFollowingCases P H := by
  have hHne : H≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hHr
  have hPne : P≠[] := by
    intro hn
    have hh := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hLength : H.length=0 := by omega
    exact hHne (List.length_eq_zero.mp hLength)
  obtain ⟨x,A,hPWord⟩ : ∃ x A, P=x::A := by
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨y,J,hHWord⟩ : ∃ y J, H=y::J := by
    cases H with
    | nil => exact False.elim (hHne rfl)
    | cons y J => exact ⟨y,J,rfl⟩
  have hA : bounded A := fun z hz => hP z
    (by rw [hPWord]; exact List.mem_cons_of_mem x hz)
  have hJ : bounded J := fun z hz => hH z
    (by rw [hHWord]; exact List.mem_cons_of_mem y hz)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let v := exitCarry J.reverse 1
  have hv : v≤1 := exit_bound J.reverse 1 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=0 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,s] using hPr
  have hTarget : (y+v)/10=0 := by
    simpa only [hHWord,List.reverse_cons,exit_append,exitCarry,v] using hHr
  have hLower : 6≤x+1 := by
    have hh := (terminal16_head_bounds (P++[10]) 6 hPTerminal).1
    simpa only [hPWord,List.cons_append,List.headD_cons] using hh
  let g := (x+1)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 0
  have hPAlign : N152CarrySeparation.NeutralRunInverse.aligned P 1 0=g::G := by
    simp only [hPWord,aligned_cons,g,G,s]
  have hG : bounded G := fun z hz => hPImage z
    (by rw [hPAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hHead : g%10+(1+(g+u)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hPAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,
      hHWord,List.cons_append,List.headD_cons,u] using hh
  let q := (y+1)%10+(y+v)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned J ((y+1)/10) 1
  have hHAlign : N152CarrySeparation.NeutralRunInverse.aligned H 1 1=q::K := by
    simp only [hHWord,aligned_cons,q,K,v]
  have hK : bounded K := fun z hz => hHImage z
    (by rw [hHAlign]; exact List.mem_cons_of_mem q hz)
  let w := exitCarry K.reverse 1
  have hw : w≤1 := exit_bound K.reverse 1 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hImageCell : (q+w)/10=0 := by
    simpa only [hHAlign,List.reverse_cons,exit_append,exitCarry,w] using hHImageZero
  have hCases :
      (x=5 ∧ s=0 ∧ y=3) ∨
      (x=5 ∧ s=1 ∧ y=4 ∧ v=0 ∧ w=0) ∨
      (x=8 ∧ s=0 ∧ y=9 ∧ v=0 ∧ w=0) := by
    dsimp only [g] at hHead
    dsimp only [q] at hImageCell
    omega
  have hSourceLiteral : Terminal16State (x::(A++[10])) 6 := by
    simpa only [hPWord,List.cons_append] using hPTerminal
  have hTargetLiteral : Terminal16State (y::J) 1 := by
    simpa only [hHWord] using hHTerminal
  have hTail : paddedScan G (g/10) 0 ((g+u)%10) 8=J++[16] := by
    have hh := congrArg List.tail hMap
    rw [hPAlign,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hHWord,List.cons_append,List.tail_cons,u] using hh
  rcases hCases with ⟨hx,hsZero,hy⟩ |
    ⟨hx,hsOne,hy,hvZero,hwZero⟩ | ⟨hx,hsZero,hy,hvZero,hwZero⟩
  · have hDeficit : Terminal16State ((6-1)::(A++[10])) 6 := by
      simpa only [hx,Nat.reduceSub] using hSourceLiteral
    exact False.elim (terminal16_deficit_appended_ten_reverse_zero_impossible
      A 6 (by decide) hDeficit hsZero)
  · have hDeficit : Terminal16State ((6-1)::(A++[10])) 6 := by
      simpa only [hx,Nat.reduceSub] using hSourceLiteral
    have hSourceTail : Terminal16State (A++[10]) 10 :=
      terminal16_deficit_step (A++[10]) 6 (by decide) hDeficit
    have hTargetTail : Terminal16State J 3 :=
      terminal16_normal_step J 1 4 (by simpa only [hy] using hTargetLiteral)
        (by decide) (by decide)
    have hLow : (x+1)/10=0 := by omega
    have hg : g=12 := by
      dsimp only [g]
      omega
    have hPad : (g+u)%10=2+u := by omega
    have hForward : g/10=1 := by omega
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) := by
      simpa only [G,hLow] using hG
    have hJImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) := by
      simpa only [K,hy,Nat.reduceAdd,Nat.reduceDiv] using hK
    have hJImageZero : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned J 0 1).reverse 1=0 := by
      simpa only [w,K,hy,Nat.reduceAdd,Nat.reduceDiv] using hwZero
    have hNext : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0) 8=
            J++[16] := by
      rw [hForward,hPad] at hTail
      simpa only [G,hLow,u] using hTail
    exact ⟨A,J,hA,hAImage,hJ,Or.inl
      ⟨by rw [hPWord,hx],by rw [hHWord,hy],hsOne,hSourceTail,hTargetTail,
        hJImage,hvZero,hJImageZero,hNext⟩⟩
  · have hSourceTail : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 6 8
        (by simpa only [hx] using hSourceLiteral) (by decide) (by decide)
    have hTargetTail : Terminal16State J 8 :=
      terminal16_normal_step J 1 9 (by simpa only [hy] using hTargetLiteral)
        (by decide) (by decide)
    have hLow : (x+1)/10=0 := by omega
    have hg : g=17 := by
      dsimp only [g]
      omega
    have hPad : (g+u)%10=7+u := by omega
    have hForward : g/10=1 := by omega
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) := by
      simpa only [G,hLow] using hG
    have hJImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) := by
      simpa only [K,hy,Nat.reduceAdd,Nat.reduceDiv] using hK
    have hJImageZero : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1=0 := by
      simpa only [w,K,hy,Nat.reduceAdd,Nat.reduceDiv] using hwZero
    have hNext : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0) 8=
            J++[16] := by
      rw [hForward,hPad] at hTail
      simpa only [G,hLow,u] using hTail
    exact ⟨A,J,hA,hAImage,hJ,Or.inr
      ⟨by rw [hPWord,hx],by rw [hHWord,hy],hsZero,hSourceTail,hTargetTail,
        hJImage,hvZero,hJImageZero,hNext⟩⟩

#print axioms thirteen_ten_five_eight_cases
end B537ThirteenTenFiveEight
end UniformCapLeftTailDynamics
