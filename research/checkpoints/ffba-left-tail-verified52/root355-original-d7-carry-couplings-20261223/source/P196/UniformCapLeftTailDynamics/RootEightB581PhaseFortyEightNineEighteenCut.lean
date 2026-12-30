import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Complete phase48 zero-port head rigidity.
The source and aligned-image reverse ports have distinct inlets.
The fixed pad9 and literal output border4 remain in the full map.
No orbit, image-bound, or target-nonempty premise is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace B581PhaseFortyEightNineEighteenCut

theorem phase48_zero_ports_nine_eighteen
    (Z I H : List Nat)
    (hZ : bounded Z) (hH : bounded H)
    (hZne : Z≠[]) (hI : I=aligned Z 1 1)
    (hSource : exitCarry Z.reverse 1=0)
    (hImage : exitCarry I.reverse 0=0)
    (hLower : 7≤Z.headD 0)
    (hMap : paddedScan I 0 0 9 2=H++[4]) :
    Z.headD 0=9 ∧ exitCarry Z.tail.reverse 1=0 ∧
    I.headD 0=9 ∧ exitCarry I.tail.reverse 0=0 ∧
    H.headD 0=18 ∧ exitCarry H.reverse 0=1 := by
  cases Z with
  | nil => exact False.elim (hZne rfl)
  | cons z A =>
    have hA : bounded A := fun a ha => hZ a (List.mem_cons_of_mem z ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hzLower : 7≤z := by
      simpa only [List.headD_cons] using hLower
    have hSourceCell : (z+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    have hSourceSmall : z+s<10 := by omega
    let g := (z+1)%10+(z+s)%10
    let G := aligned A ((z+1)/10) 1
    have hForm : aligned (z::A) 1 1=g::G := by
      simpa only [g,G,s] using aligned_cons z A 1 1
    have hIForm : I=g::G := hI.trans hForm
    let u := exitCarry G.reverse 0
    have hImageCell : (g+u)/10=0 := by
      simpa only [hIForm,List.reverse_cons,exit_append,exitCarry,u] using hImage
    have hImageSmall : g+u<10 := by omega
    have hz9 : z=9 := by
      by_cases hz : z=9
      · exact hz
      · have hz8 : z≤8 := by omega
        have hmForward : (z+1)%10=z+1 := by omega
        have hmSource : (z+s)%10=z+s := by omega
        have hgLower : 15≤g := by
          dsimp only [g]
          rw [hmForward,hmSource]
          omega
        omega
    have hs0 : s=0 := by omega
    have hg9 : g=9 := by
      simp only [g,hz9,hs0,Nat.reduceAdd,Nat.reduceMod]
    have hu0 : u=0 := by omega
    cases H with
    | nil =>
      have hLength := congrArg List.length hMap
      rw [padded_scan_length] at hLength
      simp only [hIForm,List.length_cons,List.nil_append,List.length_nil] at hLength
      omega
    | cons h B =>
      have hB : bounded B := fun b hb => hH b (List.mem_cons_of_mem h hb)
      have hh := congrArg (fun V : List Nat => V.headD 0) hMap
      rw [hIForm,padded_scan_cons] at hh
      have hh18 : h=18 := by
        simpa only [hg9,List.cons_append,List.headD_cons,
          Nat.reduceAdd,Nat.reduceMod] using hh.symm
      let v := exitCarry B.reverse 0
      have hv : v≤1 := exit_bound B.reverse 0 (by decide)
        (fun b hb => hB b (List.mem_reverse.mp hb))
      have hTargetCell : (h+v)/10=1 := by omega
      have hTarget : exitCarry (h::B).reverse 0=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,v] using hTargetCell
      refine ⟨?_,?_,?_,?_,?_,hTarget⟩
      · simpa only [List.headD_cons] using hz9
      · simpa only [List.tail_cons,s] using hs0
      · simpa only [hIForm,List.headD_cons] using hg9
      · simpa only [hIForm,List.tail_cons,u] using hu0
      · simpa only [List.headD_cons] using hh18

#print axioms phase48_zero_ports_nine_eighteen
end B581PhaseFortyEightNineEighteenCut
end UniformCapLeftTailDynamics
