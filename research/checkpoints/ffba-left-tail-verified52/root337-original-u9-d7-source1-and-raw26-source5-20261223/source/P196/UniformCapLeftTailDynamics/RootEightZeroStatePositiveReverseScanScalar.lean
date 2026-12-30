import Std
import Lean.Elab.Tactic.Omega

/-! Shared source-zero, positive-reflected-port head bound.
The image tail carry is independent of the source tail carry.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ZeroStatePositiveReverseScanScalar

theorem positive_reverse_scan_head_le
    (x s g v p y : Nat)
    (hx : x≤10) (hs : s≤1) (hv : v≤1)
    (hReverse : (x+s)/10=1)
    (hImage : g=x%10+(x+s)%10)
    (hHead : y=(g+1)%10+(p+(g+v)/10)) :
    y≤p+2 := by
  have hxCases : x=9 ∨ x=10 := by omega
  rcases hxCases with rfl | rfl
  · have hs1 : s=1 := by omega
    have hg9 : g=9 := by
      simpa only [hs1,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hQuot : (9+v)/10≤1 := by omega
    have hy : y=p+(9+v)/10 := by
      simpa only [hg9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hHead
    omega
  · have hMod : (10+s)%10=s := by omega
    have hg : g=s := by
      simpa only [Nat.reduceMod,hMod,Nat.zero_add] using hImage
    have hQuot : (g+v)/10=0 := Nat.div_eq_of_lt (by omega)
    have hDigit : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    rw [hQuot,hDigit] at hHead
    omega

#print axioms positive_reverse_scan_head_le
end ZeroStatePositiveReverseScanScalar
end UniformCapLeftTailDynamics
