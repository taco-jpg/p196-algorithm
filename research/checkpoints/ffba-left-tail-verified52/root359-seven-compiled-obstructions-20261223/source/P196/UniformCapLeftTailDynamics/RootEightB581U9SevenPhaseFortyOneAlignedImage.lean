import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.SevenFrameLiteralBridge

/-! Exact raw phase41 five-cell alignment.
The arbitrary complete suffix T and its reflected inlet1 are unchanged.
All five source, reflected and forward carries remain separately bounded.
No lower bound, length condition or original-orbit premise is required.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseFortyOneAlignedImage

theorem phase41_five_prefix_aligned_image
    (T : List Nat) (r s : Nat)
    (hT : bounded T) (hr : r≤18) (hs : s≤18) :
    let u := exitCarry T.reverse 1
    let e := (s+u)/10
    let f := (r+e)/10
    let l := r/10
    let k := (s+l)/10
    u≤1 ∧ e≤1 ∧ f≤1 ∧ l≤1 ∧ k≤1 ∧
      aligned ([10,7,6,r,s]++T) 1 1=
        [1,15,12+f,r%10+(r+e)%10,(s+l)%10+(s+u)%10]++
          aligned T k 1 := by
  dsimp only
  have hU : exitCarry T.reverse 1≤1 :=
    exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
  have hE : (s+exitCarry T.reverse 1)/10≤1 := by omega
  have hF : (r+(s+exitCarry T.reverse 1)/10)/10≤1 := by omega
  have hL : r/10≤1 := by omega
  have hK : (s+r/10)/10≤1 := by omega
  refine ⟨hU,hE,hF,hL,hK,?_⟩

  have hReverseS :
      exitCarry (s::T).reverse 1=(s+exitCarry T.reverse 1)/10 := by
    simp only [List.reverse_cons, exit_append, exitCarry]
  have hReverseR :
      exitCarry (r::s::T).reverse 1=
        (r+(s+exitCarry T.reverse 1)/10)/10 := by
    simp only [List.reverse_cons, exit_append, exitCarry]
  have hReverseSix : exitCarry (6::r::s::T).reverse 1=0 := by
    rw [List.reverse_cons, exit_append]
    change (6+exitCarry (r::s::T).reverse 1)/10=0
    rw [hReverseR]
    omega
  have hReverseSeven : exitCarry (7::6::r::s::T).reverse 1=0 := by
    rw [List.reverse_cons, exit_append]
    change (7+exitCarry (6::r::s::T).reverse 1)/10=0
    simp only [hReverseSix, Nat.reduceAdd, Nat.reduceDiv]
  have hThirdHead :
      6+(6+(r+(s+exitCarry T.reverse 1)/10)/10)%10=
        12+(r+(s+exitCarry T.reverse 1)/10)/10 := by omega

  have hCut1 :
      aligned (10::7::6::r::s::T) 1 1=
        1::aligned (7::6::r::s::T) 1 1 := by
    simpa only [hReverseSeven, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 10 (7::6::r::s::T) 1 1)
  have hCut2 :
      aligned (7::6::r::s::T) 1 1=
        15::aligned (6::r::s::T) 0 1 := by
    simpa only [hReverseSix, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv] using
      (aligned_cons 7 (6::r::s::T) 1 1)
  have hCut3 :
      aligned (6::r::s::T) 0 1=
        (12+(r+(s+exitCarry T.reverse 1)/10)/10)::
          aligned (r::s::T) 0 1 := by
    simpa only [hReverseR, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv,
      hThirdHead] using (aligned_cons 6 (r::s::T) 0 1)
  have hCut4 :
      aligned (r::s::T) 0 1=
        (r%10+(r+(s+exitCarry T.reverse 1)/10)%10)::
          aligned (s::T) (r/10) 1 := by
    simpa only [Nat.add_zero, hReverseS] using (aligned_cons r (s::T) 0 1)

  change aligned (10::7::6::r::s::T) 1 1=
    1::15::(12+(r+(s+exitCarry T.reverse 1)/10)/10)::
      (r%10+(r+(s+exitCarry T.reverse 1)/10)%10)::
      ((s+r/10)%10+(s+exitCarry T.reverse 1)%10)::
        aligned T ((s+r/10)/10) 1
  rw [hCut1, hCut2, hCut3, hCut4, aligned_cons]

#print axioms phase41_five_prefix_aligned_image
end B581U9SevenPhaseFortyOneAlignedImage
end UniformCapLeftTailDynamics
