import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact complete-map cut for the remaining Q9 prefix ending6,11.
Both reflected carries remain distinct. The endpoint is forced by the
SAME ten-cell Q11 word, not projected from an unannotated list.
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
namespace B581Q9SixElevenCut

def q9SixElevenPrefix : List Nat := [11,4,7,13,14,9,6,5,6,11]
def q9SixElevenImage (r : Nat) : List Nat := [3,9,15,7,9,9,13,10,13,2+r]
def q11SecondSurvivor : List Nat := [9,13,5,13,17,9,3,5,5,6]

theorem six_eleven_fixed_aligned (r : Nat) (hr : r≤1) :
    aligned q9SixElevenPrefix 1 r=q9SixElevenImage r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem six_eleven_fixed_phase10
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 1≤1) :
    paddedScan (q9SixElevenImage r++H) 0 1
      (6+exitCarry (q9SixElevenImage r++H).reverse 1) 4=
      [9,13,5,13,17,9,3,5,5,6+r]++
        paddedScan H 0 1 (2+r+exitCarry H.reverse 1) 4 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hHBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hHBits with hs | hs <;>
    simp only [q9SixElevenImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem six_eleven_same_phase10_cut
    (K C : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1))
    (hMap : paddedScan (aligned (q9SixElevenPrefix++K) 1 1) 0 1
      (6+exitCarry (aligned (q9SixElevenPrefix++K) 1 1).reverse 1) 4=C++[10])
    (hC10 : C.take 10=q11SecondSurvivor) :
    exitCarry K.reverse 1=0 ∧
      paddedScan (aligned K 1 1) 0 1
        (2+exitCarry (aligned K 1 1).reverse 1) 4=C.drop 10++[10] := by
  let r := exitCarry K.reverse 1
  let H := aligned K 1 1
  have hr : r≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hForward : exitCarry q9SixElevenPrefix 1=1 := by rfl
  have hImage : aligned (q9SixElevenPrefix++K) 1 1=
      q9SixElevenImage r++H := by
    rw [aligned_append,hForward,six_eleven_fixed_aligned r hr]
  have hMapImage : paddedScan (q9SixElevenImage r++H) 0 1
      (6+exitCarry (q9SixElevenImage r++H).reverse 1) 4=C++[10] := by
    simpa only [hImage] using hMap
  have hNormalized := six_eleven_fixed_phase10 H r hr hu
  rw [hMapImage] at hNormalized
  have hCsplit : C=q11SecondSurvivor++C.drop 10 := by
    rw [←hC10,List.take_append_drop]
  rw [hCsplit] at hNormalized
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hNormalized
  have hScalar : 6=6+r := by
    simpa only [q11SecondSurvivor,List.append_assoc,List.cons_append,
      List.nil_append,List.drop,List.headD_cons] using hLast
  have hrZero : r=0 := by omega
  have hCut := congrArg (fun X : List Nat => X.drop 10) hNormalized
  have hResidual : C.drop 10++[10]=
      paddedScan H 0 1 (2+exitCarry H.reverse 1) 4 := by
    simpa only [q11SecondSurvivor,List.append_assoc,List.cons_append,
      List.nil_append,List.drop,hrZero,Nat.add_zero] using hCut
  exact ⟨hrZero,hResidual.symm⟩

theorem six_eleven_terminal_state_six
    (K : List Nat)
    (hState : Terminal16State ((q9SixElevenPrefix++K)++[16,16]) 8) :
    Terminal16State (K++[16,16]) 6 := by
  have h0 : Terminal16State
      (11::4::7::13::14::9::6::5::6::11::(K++[16,16])) 8 := by
    simpa only [q9SixElevenPrefix,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  have h1 := terminal16_normal_step
    (4::7::13::14::9::6::5::6::11::(K++[16,16])) 8 11 h0 (by decide) (by decide)
  have h2 := terminal16_normal_step
    (7::13::14::9::6::5::6::11::(K++[16,16])) 3 4 h1 (by decide) (by decide)
  have h3 := terminal16_normal_step
    (13::14::9::6::5::6::11::(K++[16,16])) 1 7 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step
    (14::9::6::5::6::11::(K++[16,16])) 6 13 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step
    (9::6::5::6::11::(K++[16,16])) 7 14 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step
    (6::5::6::11::(K++[16,16])) 7 9 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step
    (5::6::11::(K++[16,16])) 2 6 h6 (by decide) (by decide)
  have h8 := terminal16_normal_step
    (6::11::(K++[16,16])) 4 5 h7 (by decide) (by decide)
  have h9 := terminal16_normal_step
    (11::(K++[16,16])) 1 6 h8 (by decide) (by decide)
  exact terminal16_normal_step (K++[16,16]) 5 11 h9 (by decide) (by decide)

#print axioms six_eleven_fixed_aligned
#print axioms six_eleven_fixed_phase10
#print axioms six_eleven_same_phase10_cut
#print axioms six_eleven_terminal_state_six
end B581Q9SixElevenCut
end UniformCapLeftTailDynamics
