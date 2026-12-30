import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact exceptional +10 cell of an aligned padded map.
The aligned head is9, its outer inlet is0, and the following image
reverse carry is1. The complete next map has outer inlet0 and pad0.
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
namespace AlignedPaddedTenBoundary

theorem aligned_padded_ten_step
    (X Z : List Nat) (l h j b t r : Nat)
    (hState : AlignedPaddedState X ((b+10)::Z) l h j b t r)
    (hZ : Z≠[]) :
    ∃ x T s,
      X=x::T ∧ x≤18 ∧ s≤1 ∧ bounded T ∧
      exitCarry T.reverse h=s ∧ (x+s)/10=r ∧
      (x+l)%10+(x+s)%10=9 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) h) ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) h).reverse j=1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) h)
        0 j 0 t=Z := by
  obtain ⟨i,p,hi,hBalance,hMap⟩ := hState.scan
  have hXne : X≠[] := by
    intro hn
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hn,List.length_nil,List.length_cons] at hLength
    have hZero : Z.length=0 := by omega
    exact hZ (List.length_eq_zero.mp hZero)
  obtain ⟨x,T,hShape⟩ : ∃ x T, X=x::T := by
    cases X with
    | nil => exact False.elim (hXne rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  have hx : x≤18 := hState.source_bounded x
    (by rw [hShape]; exact List.mem_cons_self)
  have hT : bounded T := fun a ha => hState.source_bounded a
    (by rw [hShape]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry T.reverse h
  have hs : s≤1 := exit_bound T.reverse h hState.high_bit
    (fun a ha => hT a (List.mem_reverse.mp ha))
  let g := (x+l)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) h
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X l h=g::G := by
    simp only [hShape,aligned_cons,g,G,s]
  have hg : g≤18 := hState.image_bounded g
    (by rw [hAlign]; exact List.mem_cons_self)
  have hG : bounded G := fun a ha => hState.image_bounded a
    (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse j
  have hu : u≤1 := exit_bound G.reverse j hState.reflected_bit
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=r := by
    simpa only [hShape,List.reverse_cons,exit_append,exitCarry,s]
      using hState.source_reverse
  have hBalance' : p+i=b+(g+u)/10 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hBalance
  have hPeel :
      ((g+i)%10+p)::paddedScan G ((g+i)/10) j ((g+u)%10) t=(b+10)::Z := by
    simpa only [hAlign,padded_scan_cons,u] using hMap
  have hHead := (List.cons.inj hPeel).1
  have hg9 : g=9 := by omega
  have hiZero : i=0 := by omega
  have huOne : u=1 := by omega
  have hCut : paddedScan G 0 j 0 t=Z := by
    simpa only [hg9,hiZero,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using (List.cons.inj hPeel).2
  exact ⟨x,T,s,hShape,hx,hs,hT,rfl,hSource,hg9,hG,huOne,hCut⟩

#print axioms aligned_padded_ten_step
end AlignedPaddedTenBoundary
end UniformCapLeftTailDynamics
