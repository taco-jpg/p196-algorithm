import Std
import Lean.Elab.Tactic.Omega

/-! Exact scalar interface for the common row107 phase12 head restriction.
The source-tail, image-tail, target-tail, and target-image-tail carries
are independent. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveSmallHeadScalar

def PhaseTwelveSurvivingHeadCase (x s y : Nat) : Prop :=
  (x=4 ∧ ((s=0 ∧ y=14) ∨ (s=1 ∧ (y=15 ∨ y=16)))) ∨
  (x=6 ∧ s=0 ∧ y=9) ∨
  (x=8 ∧ s=1 ∧ y=14) ∨
  (x=9 ∧ s=0 ∧ y=15)

theorem phase12_small_head_cases
    (x s v i p y t w : Nat)
    (hs : s≤1) (hv : v≤1) (hi : i≤1)
    (ht : t≤1) (hw : w≤1) (hy : y≤16)
    (hSource : (x+s)/10=0)
    (hBalance : p+i=6+(x%10+(x+s)%10+v)/10)
    (hHead : y=(x%10+(x+s)%10+i)%10+p)
    (hTarget : (y+t)/10=1)
    (hTargetImage : (y%10+(y+t)%10+w)/10=1) :
    (x=1 ∧ s=1 ∧ y=9) ∨ PhaseTwelveSurvivingHeadCase x s y := by
  have hxMod : x%10=x := by omega
  have hxsMod : (x+s)%10=x+s := by omega
  simp only [hxMod,hxsMod] at hBalance hHead
  by_cases hOne : x=1
  · exact Or.inl ⟨hOne,by omega,by omega⟩
  · apply Or.inr
    unfold PhaseTwelveSurvivingHeadCase
    omega

#print axioms phase12_small_head_cases
end B581Row107PhaseTwelveSmallHeadScalar
end UniformCapLeftTailDynamics
