import P196.UniformCapGluing.RightPhaseThirtyThirdEight
import P196.UniformCapGluing.RightPhaseThirtyOnePrefix8149
import P196.UniformCapGluing.RightPhaseThirtySixPrefix2269

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

This explicit composition applies the actual phase36/37 suffix latch
to the original phase30-third8 branch with actual K32=0 and K37=1.
The original pending C8 prefix and predecessor modules remain visible
imports. It excludes phase38 third coefficient13 only; other C8 cases
remain open. All three support copies receive zero new credit.
-/
namespace N76RightPhaseThirtyThirdEightZeroOneThirteenCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
open N76RightSpatialFifthCoherence N76RightLowJointProjection
open N76RightPhaseThirtyThirdEight N76RightPhaseThirtyOnePrefix8149
open N76RightPhaseThirtySixPrefix2269
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_low_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    lowJointValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=
      (coeff Z n,coeff Z (n+1)) := by
  obtain ⟨hu,hv⟩ := accepted_aligned_pair f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at hu
  apply Prod.ext
  · exact hu
  · exact hv

private theorem split_three (V : List Nat) (hv : 3<=V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::V.drop 3 := by
  match V with
  | a::b::c::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv

/-- Original C8 with actual zero32/one37 excludes phase38 third13.
The local carry hypotheses are the exits of the original suffixes. -/
theorem right228_phase23_small_eight_zero32_one37_third38_ne_thirteen
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a23 : coeff (R 23) 0=10) (b23 : coeff (R 23) 1=13)
    (c23 : coeff (R 23) 2≤8) (c30eight : coeff (R 30) 2=8)
    (zero32 : exitCarry ((R 32).drop 3).reverse (tableFrame 32).highIn=0)
    (one37 : exitCarry ((R 37).drop 3).reverse (tableFrame 37).highIn=1) :
    coeff (R 38) 2≠13 := by
  intro c38
  have hw3 : ∀ p : Fin 228,3≤(R p).length := by
    intro p
    exact Nat.le_trans (by decide) (hw p)
  obtain ⟨_,_,a31,b31,c31,k31,a32,b32,c32⟩ :=
    right228_phase23_small_phase30_eight_inward_exact
      R h hw a23 b23 c23 c30eight
  have predecessor :=
    right228_phase31_prefix8149_carry_refinement R h hw a31 b31 c31 k31
  dsimp only at predecessor
  obtain ⟨_,_,_,_,branches⟩ := predecessor
  have c36six : coeff (R 36) 2=6 := by
    rcases branches with left|right
    · obtain ⟨_,_,_,_,_,six,_⟩ := left
      simpa only [one37,Nat.reduceAdd] using six
    · have one32 := right.1
      omega
  have flow :=
    N76RightPhaseThirtyTwoPrefix1789.right228_phase32_prefix1789_carry_refinement
      R h hw3 a32 b32 c32
  dsimp only at flow
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a36,b36,_,_,_,a37,b37,c37,_⟩ := flow
  have c37eight : coeff (R 37) 2=8 := by
    simpa only [c36six,Nat.reduceAdd] using c37
  let T : List Nat := (R 37).drop 3
  have row37 := split_three (R 37) (hw3 (37 : Fin 228))
  rw [a37,b37,c37eight] at row37
  change R 37=4::4::8::T at row37
  have edge37 := h 37 (by decide)
  change Accept (rightFrame (tableFrame 37) 0 4 8)
    ([4,4]++R 37) ([8,8]++R 38) at edge37
  rw [row37] at edge37
  have width38 : 4≤(R (38 : Nat)).length := hw (38 : Fin 228)
  have long38 : 3<([8,8]++R (38 : Nat)).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have out37 := actual_low_value (tableFrame 37) [4,4,4] T
    ([8,8]++R 38) 4 8 0 4 8 2 rfl rfl long38 edge37
  have second37 := congrArg Prod.snd out37
  change N76RightLowPairProjection.lowPairValue 4 8 0
    (exitCarry T.reverse 0)=coeff (R 38) 1 at second37
  have tail37 : exitCarry T.reverse 0=1 := one37
  simp only [N76RightLowPairProjection.lowPairValue,tail37,Nat.add_zero,
    Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod] at second37
  have b38 : coeff (R 38) 1=17 := second37.symm
  exact right228_phase36_prefix226_phase38_1713_impossible
    R h hw a36 b36 c36six b38 c38

end N76RightPhaseThirtyThirdEightZeroOneThirteenCut
#print axioms N76RightPhaseThirtyThirdEightZeroOneThirteenCut.right228_phase23_small_eight_zero32_one37_third38_ne_thirteen
