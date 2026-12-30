import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScanScalar
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Shared arbitrary-length obstruction for B537 raw3 and B581 Q9 word10.
The whole terminal witness, complete padded map, both suffix words,
and the two reflected inlets remain independent and literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ZeroStatePositiveReverseScanScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ZeroStatePositiveReverseScan

theorem bounded_head_positive_reverse_padded_impossible
    (X Y V : List Nat) (j k p t : Nat)
    (hX : bounded X) (hY : bounded Y)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hXne : X≠[]) (hYne : Y≠[])
    (hj : j≤1) (hk : k≤1) (hp : p≤6)
    (hHead : X.headD 0≤10)
    (hSource : exitCarry X.reverse 1=1)
    (hTarget : exitCarry Y.reverse k=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 j
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse j) t=
      Y++V) : False := by
  cases X with
  | nil => exact hXne rfl
  | cons x A =>
    cases Y with
    | nil => exact hYne rfl
    | cons y B =>
      have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
      have hB : bounded B := fun b hb => hY b (List.mem_cons_of_mem y hb)
      let s := exitCarry A.reverse 1
      have hs : s≤1 := exit_bound A.reverse 1 (by decide)
        (fun a ha => hA a (List.mem_reverse.mp ha))
      let g := x%10+(x+s)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
      have hForm :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
        simpa only [g,G,s,Nat.add_zero] using aligned_cons x A 0 1
      have hG : bounded G := by
        intro a ha
        apply hImage a
        rw [hForm]
        exact List.mem_cons_of_mem g ha
      let v := exitCarry G.reverse j
      have hv : v≤1 := exit_bound G.reverse j hj
        (fun a ha => hG a (List.mem_reverse.mp ha))
      let z := exitCarry B.reverse k
      have hz : z≤1 := exit_bound B.reverse k hk
        (fun b hb => hB b (List.mem_reverse.mp hb))
      have hx : x≤10 := by
        simpa only [List.headD_cons] using hHead
      have hSourceCell : (x+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
      have hTargetCell : (y+z)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,z] using hTarget
      have hImageReverse :
          exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1).reverse j=
              (g+v)/10 := by
        simp only [hForm,List.reverse_cons,exit_append,exitCarry,v]
      have hOutput : y=(g+1)%10+(p+(g+v)/10) := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hMap
        simpa only [hImageReverse,hForm,padded_scan_cons,
          List.cons_append,List.headD_cons] using hh.symm
      have hy := positive_reverse_scan_head_le x s g v p y
        hx hs hv hSourceCell rfl hOutput
      omega

theorem terminal_zero_positive_reverse_padded_impossible
    (X Y Z V : List Nat) (j k p t : Nat)
    (hX : bounded X) (hY : bounded Y)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hXne : X≠[]) (hYne : Y≠[])
    (hj : j≤1) (hk : k≤1) (hp : p≤6)
    (hState : Terminal16State (X++Z) 0)
    (hSource : exitCarry X.reverse 1=1)
    (hTarget : exitCarry Y.reverse k=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 j
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse j) t=
      Y++V) : False := by
  have hBound := (terminal16_head_bounds (X++Z) 0 hState).2
  have hHead : X.headD 0≤10 := by
    cases X with
    | nil => exact False.elim (hXne rfl)
    | cons x A =>
      simpa only [List.cons_append,List.headD_cons,Nat.zero_add] using hBound
  exact bounded_head_positive_reverse_padded_impossible X Y V j k p t
    hX hY hImage hXne hYne hj hk hp hHead hSource hTarget hMap

#print axioms bounded_head_positive_reverse_padded_impossible
#print axioms terminal_zero_positive_reverse_padded_impossible
end ZeroStatePositiveReverseScan
end UniformCapLeftTailDynamics
