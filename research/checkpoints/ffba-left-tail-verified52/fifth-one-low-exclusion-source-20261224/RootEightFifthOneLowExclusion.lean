import P196.UniformCapLeftTailDynamics.RootEightFifthOnePhaseElevenPins
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenNineZeroExclusion
import P196.UniformCapLeftTailDynamics.RootEightWidthSix

/-! Reuse the same actual low-arm prefix and the late obstruction.
The explicit seventh coefficient and original return remain unchanged. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N76UniformCapGluing N76UniformCapAccounting N76UniformLeftTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal FifthOneLowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem returning_left_root_eight_fifth_one_low_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (Q 4)=5) : False := by
  obtain ⟨_,_,hlate,L,_,_,_,_,_,_,_,hw11,hk11⟩ :=
    returning_left_root_eight_fifth_one_low_phase11_prefix Q h P p hroot hlow4
  dsimp only [LowLateTrace] at hlate
  rcases hlate with ⟨_,_,_,_,_,_,_,hw9,hz9,hx9,hk9,_,_⟩
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,hx11,hz11,_⟩ :=
    returning_phase9_five_zero_outlet11_one Q h hw hw9 hz9 hx9 hk9
  exact returning_phase11_nine_zero_fifteen_one_rejected
    Q h hw hw11 hz11 hx11 hk11

theorem checked_left_root_eight_fifth_one_low_rejected
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (p : Nat)
    (hroot : rowFn rows 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (rowFn rows 4)=5) : False :=
  returning_left_root_eight_fifth_one_low_rejected (rowFn rows)
    (returning_left_of_checked 0 rows h) P p hroot hlow4


theorem returning_left_root_eight_fifth_one_seventeen_low_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (hroot : Q 0=R++[17,1,0,8,6,2])
    (hlow4 : tail3 (Q 4)=5) : False := by
  by_cases hnil : R=[]
  · have hr : Q 0=rootEightWidthSixCandidate (0 : Fin 2) := by
      change Q 0=[17,1,0,8,6,2]
      simpa only [hnil,List.nil_append] using hroot
    exact returning_left_root_eight_width_six_candidate_rejected (0 : Fin 2) Q h hr
  · have hsplit := opening_split_last R hnil
    have hroot7 : Q 0=R.dropLast++[R.getLastD 0,17,1,0,8,6,2] := by
      calc
        Q 0=(R.dropLast++[R.getLastD 0])++[17,1,0,8,6,2] :=
          hroot.trans (congrArg (fun A : List Nat => A++[17,1,0,8,6,2]) hsplit)
        _ = R.dropLast++[R.getLastD 0,17,1,0,8,6,2] :=
          List.append_assoc R.dropLast [R.getLastD 0] [17,1,0,8,6,2]
    exact returning_left_root_eight_fifth_one_low_rejected
      Q h R.dropLast (R.getLastD 0) hroot7 hlow4

theorem checked_left_root_eight_fifth_one_seventeen_low_rejected
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (R : List Nat) (hroot : rowFn rows 0=R++[17,1,0,8,6,2])
    (hlow4 : tail3 (rowFn rows 4)=5) : False :=
  returning_left_root_eight_fifth_one_seventeen_low_rejected (rowFn rows)
    (returning_left_of_checked 0 rows h) R hroot hlow4

#print axioms returning_left_root_eight_fifth_one_seventeen_low_rejected
#print axioms checked_left_root_eight_fifth_one_seventeen_low_rejected

#print axioms returning_left_root_eight_fifth_one_low_rejected
#print axioms checked_left_root_eight_fifth_one_low_rejected
end UniformCapLeftTailDynamics
