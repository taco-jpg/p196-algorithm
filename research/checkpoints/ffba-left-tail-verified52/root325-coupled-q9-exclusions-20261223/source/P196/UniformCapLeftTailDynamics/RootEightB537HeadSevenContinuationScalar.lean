import Std
import Lean.Elab.Tactic.Omega

/-! Exact scalar bounds excluding the two E-head7 continuations.
Each source and image tail carry remains an independent argument.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537HeadSevenContinuationScalar

theorem positive_reverse_zero_low_image_le_seventeen
    (x s g : Nat) (hx : x≤18) (hs : s≤1)
    (hReverse : (x+s)/10=1)
    (hImage : g=x%10+(x+s)%10) : g≤17 := by
  have hx9 : 9≤x := by omega
  by_cases hNine : x=9
  · have hs1 : s=1 := by omega
    have hg9 : g=9 := by
      simpa only [hNine,hs1,Nat.reduceAdd,Nat.reduceMod] using hImage
    omega
  · have hx10 : 10≤x := by omega
    have hm1 : x%10=x-10 := by omega
    have hm2 : (x+s)%10=x+s-10 := by omega
    rw [hm1,hm2] at hImage
    omega

theorem small_image_scan_head_le
    (g u p y : Nat) (hg : g≤17) (hu : u≤1)
    (hHead : y=(g+1)%10+(p+(g+u)/10)) : y≤p+9 := by
  by_cases hLow : g≤8
  · have hf : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    have hr : (g+u)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hf,hr] at hHead
    omega
  · by_cases hNine : g=9
    · have hf : (g+1)%10=0 := by omega
      have hr : (g+u)/10≤1 := by omega
      rw [hf] at hHead
      omega
    · have hg10 : 10≤g := by omega
      have hf : (g+1)%10=g-9 := by omega
      have hr : (g+u)/10=1 := by omega
      rw [hf,hr] at hHead
      omega

theorem head_four_small_positive_tail_le_eight
    (y s k v b : Nat)
    (hy : y≤13) (hs : s≤1) (hv : v≤1)
    (hSource : (y+s)/10=1)
    (hImage : k=y%10+(y+s)%10)
    (hHead : b=(k+1)%10+(k+v)/10) : b≤8 := by
  have hy9 : 9≤y := by omega
  by_cases hNine : y=9
  · have hs1 : s=1 := by omega
    have hk9 : k=9 := by
      simpa only [hNine,hs1,Nat.reduceAdd,Nat.reduceMod] using hImage
    have hb : b=(9+v)/10 := by
      simpa only [hk9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hHead
    have hSmall : (9+v)/10≤1 := by omega
    omega
  · have hy10 : 10≤y := by omega
    have hm1 : y%10=y-10 := by omega
    have hm2 : (y+s)%10=y+s-10 := by omega
    have hk7 : k≤7 := by rw [hm1,hm2] at hImage; omega
    have hf : (k+1)%10=k+1 := Nat.mod_eq_of_lt (by omega)
    have hr : (k+v)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hf,hr] at hHead
    omega

theorem head_seven_large_zero_tail_ge_eleven
    (y s k v b : Nat)
    (hy : 7≤y) (hs : s≤1) (hv : v≤1)
    (hSource : (y+s)/10=0)
    (hImage : k=y%10+(y+s)%10)
    (hHead : b=(k+1)%10+(5+(k+v)/10)) : 11≤b := by
  have hy9 : y≤9 := by omega
  have hm1 : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hm2 : (y+s)%10=y+s := Nat.mod_eq_of_lt (by omega)
  have hk : 14≤k ∧ k≤18 := by rw [hm1,hm2] at hImage; omega
  have hf : (k+1)%10=k-9 := by omega
  have hr : (k+v)/10=1 := by omega
  rw [hf,hr] at hHead
  omega

#print axioms positive_reverse_zero_low_image_le_seventeen
#print axioms small_image_scan_head_le
#print axioms head_four_small_positive_tail_le_eight
#print axioms head_seven_large_zero_tail_ge_eleven
end B537HeadSevenContinuationScalar
end UniformCapLeftTailDynamics
