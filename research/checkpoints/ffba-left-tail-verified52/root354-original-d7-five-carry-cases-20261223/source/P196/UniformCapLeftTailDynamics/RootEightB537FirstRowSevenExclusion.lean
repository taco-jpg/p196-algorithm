import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroResidualSources
import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan

/-! The first zero endpoint has literal source terminal state7.
At source head7, the retained small phase17 head selects the positive
following-port row. Its SAME phase12 tail has state0 and base6, so the
existing positive-source/positive-target obstruction applies directly.
The literal [10,13] and [4] borders remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open ZeroStatePositiveReverseScan
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537FirstRowSevenExclusion

theorem b537_first_row_seven_impossible
    (R C T E : List Nat)
    (hHeads : B537ZeroResidualHeads R C T E)
    (hR : bounded R) (hC : bounded C)
    (hImage : bounded (aligned R 1 1))
    (hTerminal : Terminal16State (R++[10,13]) 7)
    (hHead : R.headD 0=7) (hSmall : E.headD 0≤7)
    (hMap : paddedScan (aligned R 1 1) 0 0 0 2=C++[4]) : False := by
  have hFixed :
      exitCarry R.tail.reverse 1=1 ∧ C.headD 0=6 ∧
      exitCarry C.tail.reverse 0=1 := by
    have hCases := hHeads.2.2.2.2
    rcases hCases with h6|h7a|h7b|h8a|h8b
    · have hx := h6.1
      exact False.elim (by omega)
    · obtain ⟨_,_,_,_,_,_,he⟩ := h7a
      exact False.elim (by omega)
    · obtain ⟨_,hs,hy,hv,_,_,_,_⟩ := h7b
      exact ⟨hs,hy,hv⟩
    · have hx := h8a.1
      exact False.elim (by omega)
    · have hx := h8b.1
      exact False.elim (by omega)
  obtain ⟨hs,hy,hv⟩ := hFixed
  obtain ⟨A,hRWord⟩ : ∃ A : List Nat, R=7::A := by
    cases hWord : R with
    | nil =>
        simp only [hWord,List.headD_nil] at hHead
        omega
    | cons r A =>
        have hr : r=7 := by
          simpa only [hWord,List.headD_cons] using hHead
        exact ⟨A,by simpa only [hr] using hWord⟩
  obtain ⟨D,hCWord⟩ : ∃ D : List Nat, C=6::D := by
    cases hWord : C with
    | nil =>
        simp only [hWord,List.headD_nil] at hy
        omega
    | cons c D =>
        have hc : c=6 := by
          simpa only [hWord,List.headD_cons] using hy
        exact ⟨D,by simpa only [hc] using hWord⟩
  have hA : bounded A := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem 7 hx)
  have hD : bounded D := fun x hx => hC x
    (by rw [hCWord]; exact List.mem_cons_of_mem 6 hx)
  have hAReverse : exitCarry A.reverse 1=1 := by
    simpa only [hRWord,List.tail_cons] using hs
  have hDReverse : exitCarry D.reverse 0=1 := by
    simpa only [hCWord,List.tail_cons] using hv
  have hInitial : Terminal16State (7::(A++[10,13])) 7 := by
    simpa only [hRWord,List.cons_append] using hTerminal
  have hAState : Terminal16State (A++[10,13]) 0 :=
    terminal16_normal_step (A++[10,13]) 7 7 hInitial (by decide) (by decide)
  have hForm : aligned R 1 1=16::aligned A 0 1 := by
    simp only [hRWord,aligned_cons,hAReverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hImageA : bounded (aligned A 0 1) := fun x hx => hImage x
    (by rw [hForm]; exact List.mem_cons_of_mem 16 hx)
  have hImageBit : exitCarry (aligned A 0 1).reverse 0≤1 :=
    exit_bound (aligned A 0 1).reverse 0 (by decide)
      (fun x hx => hImageA x (List.mem_reverse.mp hx))
  have hPad :
      (16+exitCarry (aligned A 0 1).reverse 0)%10=
        6+exitCarry (aligned A 0 1).reverse 0 := by omega
  have hCut : paddedScan (aligned A 0 1) 1 0
      (6+exitCarry (aligned A 0 1).reverse 0) 2=D++[4] := by
    have hh := hMap
    rw [hForm,padded_scan_cons] at hh
    have hc : 6::paddedScan (aligned A 0 1) 1 0
        (6+exitCarry (aligned A 0 1).reverse 0) 2=6::(D++[4]) := by
      simpa only [hCWord,List.cons_append,hPad,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.add_zero] using hh
    exact (List.cons.inj hc).2
  have hDNe : D≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hDReverse
    omega
  have hANe : A≠[] := by
    intro hn
    have hh := congrArg List.length hCut
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hh
    have hDLength : D.length=0 := by omega
    exact hDNe (List.length_eq_zero_iff.mp hDLength)
  exact terminal_zero_positive_reverse_padded_impossible
    A D [10,13] [4] 0 0 6 2 hA hD hImageA hANe hDNe
    (by decide) (by decide) (by decide) hAState hAReverse hDReverse hCut

#print axioms b537_first_row_seven_impossible
end B537FirstRowSevenExclusion
end UniformCapLeftTailDynamics
