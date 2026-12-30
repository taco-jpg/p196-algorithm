import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyFourB537ForwardSources

/-! Exact fixed-prefix algebra for the retained B537 late0 word.
The complete unbounded suffix remains in every equality. The
phase22 aligned9 boundary keeps its own image reverse carry.
These are direct scan expansions, not inverse evaluations.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixteenTwentyFourB537ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateZeroPrefixAlgebra

def b537ZeroSImage (r : Nat) : List Nat :=
  [7,12,7,14,11,13,17,8,15+r]
def b537ZeroAPrefix (r : Nat) : List Nat :=
  [7,10,10,12,7,6,12,16,14+r]
def b537ZeroAImage (r t : Nat) : List Nat :=
  [15,1,2,5,15,13,5,14,9+2*r+t]
def b537ZeroPPrefix (z : Nat) : List Nat :=
  [7,3,7,11,10,9,10,z]
def b537ZeroPImage (z v : Nat) : List Nat :=
  [15,6,15,3,2,0,1,2*z+1+v]
def b537ZeroXPrefix (e : Nat) : List Nat :=
  [7,12,12,9,5,2,1,e]

theorem zero_s_alignment (r : Nat) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned (b537SPrefix 0) 1 r=
      b537ZeroSImage r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem zero_phase20_expansion (G : List Nat) (r : Nat)
    (hr : r≤1) (hG : exitCarry G.reverse 0≤1) :
    paddedScan (b537ZeroSImage r++G) 0 0
      (exitCarry (b537ZeroSImage r++G).reverse 0) 8=
      b537ZeroAPrefix r++
        paddedScan G 1 0 (5+r+exitCarry G.reverse 0) 8 := by
  have hR : r=0 ∨ r=1 := by omega
  have hU : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
  rcases hR with rfl | rfl <;> rcases hU with hU | hU <;>
    simp only [b537ZeroSImage,b537ZeroAPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hU,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

theorem zero_a_alignment (r t : Nat) (hr : r≤1) (ht : t≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned (b537ZeroAPrefix r) 0 t=
      b537ZeroAImage r t := by
  have hR : r=0 ∨ r=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  rcases hR with rfl | rfl <;> rcases hT with rfl | rfl <;> rfl

theorem zero_phase22_expansion (G : List Nat) (r t : Nat)
    (hr : r≤1) (ht : t≤1) (hG : exitCarry G.reverse 1≤1) :
    paddedScan (b537ZeroAImage r t++G) 0 1
      (4+exitCarry (b537ZeroAImage r t++G).reverse 1) 4=
      10::(b537ZeroPPrefix
        (4+2*r+t+(9+2*r+t+exitCarry G.reverse 1)/10)++
        paddedScan G 1 1 ((9+2*r+t+exitCarry G.reverse 1)%10) 4) := by
  have hR : r=0 ∨ r=1 := by omega
  have hT : t=0 ∨ t=1 := by omega
  have hU : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
  rcases hR with rfl | rfl <;> rcases hT with rfl | rfl <;>
    rcases hU with hU | hU <;>
    simp only [b537ZeroAImage,b537ZeroPPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hU,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

theorem zero_p_alignment (z v : Nat) (hz4 : 4≤z) (hz8 : z≤8) (hv : v≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned (b537ZeroPPrefix z) 1 v=
      b537ZeroPImage z v := by
  have hZ : z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 := by omega
  have hV : v=0 ∨ v=1 := by omega
  rcases hZ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hV with rfl | rfl <;> rfl

theorem zero_phase24_expansion (G : List Nat) (q : Nat)
    (hq : q≤18) (hG : exitCarry G.reverse 0≤1) :
    paddedScan ([15,6,15,3,2,0,1,q]++G) 0 0
      (1+exitCarry ([15,6,15,3,2,0,1,q]++G).reverse 0) 2=
      b537ZeroXPrefix (q%10+1+(q+exitCarry G.reverse 0)/10)++
        paddedScan G (q/10) 0 ((q+exitCarry G.reverse 0)%10) 2 := by
  have hCarry : (q+exitCarry G.reverse 0)/10≤1 := by omega
  have hBits : (q+exitCarry G.reverse 0)/10=0 ∨
      (q+exitCarry G.reverse 0)/10=1 := by omega
  rcases hBits with hBit | hBit <;>
    simp only [b537ZeroXPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hBit,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
      Nat.add_assoc]

#print axioms zero_s_alignment
#print axioms zero_phase20_expansion
#print axioms zero_a_alignment
#print axioms zero_phase22_expansion
#print axioms zero_p_alignment
#print axioms zero_phase24_expansion
end B537LateZeroPrefixAlgebra
end UniformCapLeftTailDynamics
