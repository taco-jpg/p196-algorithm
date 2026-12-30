import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenB581ForwardSources

/-! Complete phase16 residual transport for the original B581 prefix.
The two reverse ports belong to the SAME source/image words. The old
phase16/18 data is retained whole. No later phase24 premise is required.
This is a necessary refinement, not a complete B581 exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenEighteenB581ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenB581ResidualOppositeCarries

theorem aligned_one_one_reverse_zero_positive_head
    (W : List Nat)
    (hReverse : exitCarry W.reverse 1=0) :
    ∃ g H, N152CarrySeparation.NeutralRunInverse.aligned W 1 1=g::H ∧ 1<=g := by
  cases W with
  | nil =>
    change (1 : Nat)=0 at hReverse
    cases hReverse
  | cons w R =>
    let r := exitCarry R.reverse 1
    let g := (w+1)%10+(w+r)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned R ((w+1)/10) 1
    have hExit : (w+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hReverse
    have hSum : w+r<10 := by omega
    have hw : w<=9 := by omega
    have hMod : (w+r)%10=w+r := by omega
    have hPositive : 1<=g := by
      by_cases hNine : w=9
      · have hZero : r=0 := by omega
        simpa only [g,hNine,hZero,Nat.reduceAdd,Nat.reduceMod]
          using (by decide : (1 : Nat)<=9)
      · have hSmall : w+1<10 := by omega
        have hFirst : (w+1)%10=w+1 := by omega
        dsimp only [g]
        rw [hFirst,hMod]
        omega
    refine ⟨g,H,?_,hPositive⟩
    simp only [aligned_cons,g,H,r]

theorem aligned_reverse_zero_scan_nine_reverse_one
    (W V : List Nat) (hV : bounded V)
    (hSource : exitCarry W.reverse 1=0)
    (hImage : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 1=0)
    (hMap : V=paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 1 9 4) :
    exitCarry V.reverse 1=1 := by
  obtain ⟨g,H,hG,hPositive⟩ :=
    aligned_one_one_reverse_zero_positive_head W hSource
  have hExit : (g+exitCarry H.reverse 1)/10=0 := by
    simpa only [hG,List.reverse_cons,exit_append,exitCarry] using hImage
  have hg : g<=9 := by omega
  have hMod : g%10=g := by omega
  let J := paddedScan H (g/10) 1 ((g+exitCarry H.reverse 1)%10) 4
  have hVSplit : V=(g+9)::J := by
    simpa only [hG,padded_scan_cons,Nat.add_zero,hMod,J] using hMap
  have hJ : bounded J := by
    intro x hx
    apply hV x
    rw [hVSplit]
    exact List.mem_cons.mpr (Or.inr hx)
  have hJExit : exitCarry J.reverse 1<=1 :=
    exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hReverse :
      exitCarry V.reverse 1=(g+9+exitCarry J.reverse 1)/10 := by
    rw [hVSplit]
    simp only [List.reverse_cons,exit_append,exitCarry]
  rw [hReverse]
  omega

private theorem b581_fixed_phase16_complete_residual
    (H : List Nat) (hH : exitCarry H.reverse 1<=1) :
    (paddedScan (b581DImage++H) 0 1
      (3+exitCarry (b581DImage++H).reverse 1) 4).drop 9=
      paddedScan H 0 1 ((9+exitCarry H.reverse 1)%10) 4 := by
  have hBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hBits with hs | hs <;>
    simp only [b581DImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.drop]

theorem b581_phase16_complete_residual
    (B E : List Nat) (hB9 : B.take 9=b581Prefix)
    (hSource : exitCarry (B.drop 9).reverse 1=0)
    (hImage : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1<=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E) :
    E.drop 9=paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) 0 1
      ((9+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1)%10) 4 := by
  have hSplitB : B=b581Prefix++B.drop 9 := by
    rw [←hB9,List.take_append_drop]
  have hForward : exitCarry b581Prefix 1=1 := by rfl
  have hFixed :
      N152CarrySeparation.NeutralRunInverse.aligned b581Prefix 1 0=b581DImage := by
    rfl
  have hSplitImage :
      N152CarrySeparation.NeutralRunInverse.aligned B 1 1=
        b581DImage++
          N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1 := by
    calc
      N152CarrySeparation.NeutralRunInverse.aligned B 1 1=
          N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++B.drop 9) 1 1 :=
        congrArg (fun X : List Nat =>
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1) hSplitB
      _=b581DImage++
          N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1 := by
        rw [aligned_append,hSource,hForward,hFixed]
  have hResidual := b581_fixed_phase16_complete_residual
    (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) hImage
  have hMapImage : paddedScan
      (b581DImage++N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) 0 1
      (3+exitCarry
        (b581DImage++N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1) 4=
      E := by
    simpa only [hSplitImage] using hMap
  rw [hMapImage] at hResidual
  exact hResidual

structure B581PhaseSixteenOppositeData (B E S : List Nat) : Prop where
  earlier : B581PhaseSixteenEighteenData B E S
  phase16_residual_map :
    E.drop 9=paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) 0 1
      ((9+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1)%10) 4
  opposite_residual_carries :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1+
      exitCarry (E.drop 9).reverse 1=1
  phase19_prefix :
    S.take 9=[13,5,13,12,5,0,5,13,
      11+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1]

theorem b581_complete_phase16_opposite_carries
    (B E S : List Nat) (hE : bounded E)
    (hB9 : B.take 9=b581Prefix)
    (hEarlier : B581PhaseSixteenEighteenData B E S) :
    B581PhaseSixteenOppositeData B E S := by
  let z := exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1
  let e := exitCarry (E.drop 9).reverse 1
  have hTailE : bounded (E.drop 9) := by
    intro x hx
    apply hE x
    rw [←List.take_append_drop 9 E]
    exact List.mem_append.mpr (Or.inr hx)
  have hResidual := b581_phase16_complete_residual B E hB9
    hEarlier.source_residual_reverse hEarlier.image_residual_reverse_bit
    hEarlier.phase16_map
  have hZero : z=0 → e=1 := by
    intro hz
    have hZeroImage : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1=0 := hz
    have hMapNine : E.drop 9=paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1) 0 1 9 4 := by
      simpa only [hZeroImage,Nat.reduceAdd,Nat.reduceMod] using hResidual
    exact aligned_reverse_zero_scan_nine_reverse_one (B.drop 9) (E.drop 9)
      hTailE hEarlier.source_residual_reverse hZeroImage hMapNine
  have hOne : z=1 → e=0 := hEarlier.image_one_forces_phase17_residual_zero
  have hz : z<=1 := hEarlier.image_residual_reverse_bit
  have hOpposite : z+e=1 := by
    have hBits : z=0 ∨ z=1 := by omega
    rcases hBits with h0 | h1
    · have he := hZero h0
      omega
    · have he := hOne h1
      omega
  have hLast : 10+2*z+e=11+z := by omega
  have hS : S.take 9=[13,5,13,12,5,0,5,13,11+z] := by
    have hOld := hEarlier.phase19_prefix
    change S.take 9=b581SPrefix z e at hOld
    simpa only [b581SPrefix,hLast] using hOld
  exact
    { earlier := hEarlier
      phase16_residual_map := hResidual
      opposite_residual_carries := hOpposite
      phase19_prefix := hS }

#print axioms aligned_one_one_reverse_zero_positive_head
#print axioms aligned_reverse_zero_scan_nine_reverse_one
#print axioms b581_fixed_phase16_complete_residual
#print axioms b581_phase16_complete_residual
#print axioms b581_complete_phase16_opposite_carries
end PhaseSixteenB581ResidualOppositeCarries
end UniformCapLeftTailDynamics
