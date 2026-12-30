import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact three-map tail consequence after the raw26 phase5 source13.
Source/image ports and all three physical terminal pads remain separate.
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
namespace B537ThirdThirteenTailHeadNine

private theorem third_thirteen_tail_scalar
    (x s g u d v a w j r b k z : Nat)
    (hs : s≤1) (hu : u≤1) (hv : v≤1)
    (hw : w≤1) (hr : r≤1) (hk : k≤1)
    (hX : x+s≤9) (hD : d+v≤9) (hJ : j+r≤9)
    (hxLower : 3≤x+1) (hz : z≤9)
    (hg : g=(x+1)%10+(x+s)%10)
    (ha : a=(d+1)%10+(d+v)%10)
    (hb : b=j%10+(j+r)%10)
    (hMapA : d=g%10+(6+(g+u)/10))
    (hMapD : j=a%10+(1+(a+w)/10))
    (hMapK : z=(b+1)%10+(3+(b+k)/10)) :
    z=9 := by
  have hdLower : 7≤d := by omega
  have hjLower : 7≤j := by omega
  have hj7 : j=7 := by omega
  have hrZero : r=0 := by omega
  omega

theorem third_thirteen_tail_target_head_nine
    (A D K R : List Nat)
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1))
    (hAr : exitCarry A.reverse 1=0)
    (hATerminal : Terminal16State (A++[10,13]) 3)
    (hMapA : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
      (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=D)
    (hD : bounded D)
    (hDImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0))
    (hDr : exitCarry D.reverse 0=0)
    (hMapD : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=
        K++[16])
    (hK : bounded K)
    (hKImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 0 1))
    (hKr : exitCarry K.reverse 1=0)
    (hMapK : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 1) 4=R)
    (hRr : exitCarry R.reverse 1=0) :
    R.headD 0=9 := by
  cases A with
  | nil => simp only [List.reverse_nil,exitCarry] at hAr
  | cons x X =>
    cases D with
    | nil =>
      have hl := congrArg List.length hMapA
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
      simp only [List.length_cons,List.length_nil] at hl
      omega
    | cons d V =>
      cases K with
      | nil => simp only [List.reverse_nil,exitCarry] at hKr
      | cons j J =>
        cases R with
        | nil => simp only [List.reverse_nil,exitCarry] at hRr
        | cons z Z =>
          have hX : bounded X := fun q hq => hA q (List.mem_cons_of_mem x hq)
          have hV : bounded V := fun q hq => hD q (List.mem_cons_of_mem d hq)
          have hJ : bounded J := fun q hq => hK q (List.mem_cons_of_mem j hq)
          let s := exitCarry X.reverse 1
          let v := exitCarry V.reverse 0
          let r := exitCarry J.reverse 1
          have hs : s≤1 := exit_bound X.reverse 1 (by decide)
            (fun q hq => hX q (List.mem_reverse.mp hq))
          have hv : v≤1 := exit_bound V.reverse 0 (by decide)
            (fun q hq => hV q (List.mem_reverse.mp hq))
          have hr : r≤1 := exit_bound J.reverse 1 (by decide)
            (fun q hq => hJ q (List.mem_reverse.mp hq))
          have hSourceA : (x+s)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry,s] using hAr
          have hSourceD : (d+v)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry,v] using hDr
          have hSourceK : (j+r)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry,r] using hKr
          have hSourceR : (z+exitCarry Z.reverse 1)/10=0 := by
            simpa only [List.reverse_cons,exit_append,exitCarry] using hRr
          have hxLower : 3≤x+1 := by
            have hb := (terminal16_head_bounds ((x::X)++[10,13]) 3 hATerminal).1
            simpa only [List.cons_append,List.headD_cons] using hb
          let g := (x+1)%10+(x+s)%10
          let a := (d+1)%10+(d+v)%10
          let b := j%10+(j+r)%10
          let G := N152CarrySeparation.NeutralRunInverse.aligned X ((x+1)/10) 1
          let H := N152CarrySeparation.NeutralRunInverse.aligned V ((d+1)/10) 0
          let I := N152CarrySeparation.NeutralRunInverse.aligned J (j/10) 1
          have hAlignA :
              N152CarrySeparation.NeutralRunInverse.aligned (x::X) 1 1=g::G := by
            simp only [aligned_cons,g,G,s]
          have hAlignD :
              N152CarrySeparation.NeutralRunInverse.aligned (d::V) 1 0=a::H := by
            simp only [aligned_cons,a,H,v]
          have hAlignK :
              N152CarrySeparation.NeutralRunInverse.aligned (j::J) 0 1=b::I := by
            simp only [aligned_cons,Nat.add_zero,b,I,r]
          have hG : bounded G := fun q hq => hAImage q
            (by rw [hAlignA]; exact List.mem_cons_of_mem g hq)
          have hH : bounded H := fun q hq => hDImage q
            (by rw [hAlignD]; exact List.mem_cons_of_mem a hq)
          have hI : bounded I := fun q hq => hKImage q
            (by rw [hAlignK]; exact List.mem_cons_of_mem b hq)
          let u := exitCarry G.reverse 0
          let w := exitCarry H.reverse 0
          let k := exitCarry I.reverse 1
          have hu : u≤1 := exit_bound G.reverse 0 (by decide)
            (fun q hq => hG q (List.mem_reverse.mp hq))
          have hw : w≤1 := exit_bound H.reverse 0 (by decide)
            (fun q hq => hH q (List.mem_reverse.mp hq))
          have hk : k≤1 := exit_bound I.reverse 1 (by decide)
            (fun q hq => hI q (List.mem_reverse.mp hq))
          have hHeadA : g%10+(6+(g+u)/10)=d := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapA
            simpa only [hAlignA,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
              exitCarry,List.headD_cons,u] using he
          have hHeadD : a%10+(1+(a+w)/10)=j := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapD
            simpa only [hAlignD,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
              exitCarry,List.cons_append,List.headD_cons,w] using he
          have hHeadK : (b+1)%10+(3+(b+k)/10)=z := by
            have he := congrArg (fun xs : List Nat => xs.headD 0) hMapK
            simpa only [hAlignK,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,List.headD_cons,k] using he
          have hz := third_thirteen_tail_scalar x s g u d v a w j r b k z
            hs hu hv hw hr hk (by omega) (by omega) (by omega) hxLower (by omega)
            rfl rfl rfl hHeadA.symm hHeadD.symm hHeadK.symm
          simpa only [List.headD_cons] using hz

#print axioms third_thirteen_tail_scalar
#print axioms third_thirteen_tail_target_head_nine
end B537ThirdThirteenTailHeadNine
end UniformCapLeftTailDynamics
