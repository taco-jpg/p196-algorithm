import IndependentGapRankRelay
import P196.Foundations.SafeComponent

namespace Fusion196.SmallRankScalarRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def M (k : Nat) := 10^(k+4)-1

theorem M_pos (k : Nat) : 0<M k := by
  have h : 10000≤10^(k+4) :=
    Nat.pow_le_pow_right (by decide : 0<10) (show 4≤k+4 by omega)
  unfold M
  omega

theorem scalar_rev (k d u v : Nat) (hd : 0<d) (hd4 : d≤4)
    (hu : 0<u) (hu4 : u<10000) (hl : 10^(d-1)≤u-1) (hh : u-1<10^d)
    (hv : 10^d-paddedReverse d (u-1)=v) :
    reverse10 (M k*u)=M k*v := by
  have hsum : d+(k+4-d)=k+4 := by omega
  have hpow : 10000≤10^(k+4) :=
    Nat.pow_le_pow_right (by decide : 0<10) (show 4≤k+4 by omega)
  have h := Fusion196.IndependentGapRankRelay.reverse_factor d (k+4-d) u
    hd hu (by rw [hsum]; omega) hl hh
  rw [hsum,hv] at h
  exact h

theorem raw (k : Nat) :
    reverse10 (M k*9)=M k*2 ∧
    reverse10 (M k*11)=M k*99 ∧
    reverse10 (M k*99)=M k*11 ∧
    reverse10 (M k*110)=M k*99 ∧
    reverse10 (M k*81)=M k*92 ∧
    reverse10 (M k*173)=M k*729 ∧
    reverse10 (M k*902)=M k*891 ∧
    reverse10 (M k*891)=M k*902 ∧
    reverse10 (M k*1793)=M k*7029 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply scalar_rev k 1 9 2 <;> decide +kernel
  · apply scalar_rev k 2 11 99 <;> decide +kernel
  · apply scalar_rev k 2 99 11 <;> decide +kernel
  · apply scalar_rev k 3 110 99 <;> decide +kernel
  · apply scalar_rev k 2 81 92 <;> decide +kernel
  · apply scalar_rev k 3 173 729 <;> decide +kernel
  · apply scalar_rev k 3 902 891 <;> decide +kernel
  · apply scalar_rev k 3 891 902 <;> decide +kernel
  · apply scalar_rev k 4 1793 7029 <;> decide +kernel

theorem step_from_rev (k u v w : Nat) (hr : reverse10 (M k*u)=M k*v)
    (hw : u+v=w) : step (M k*u)=M k*w := by
  rw [step,hr,←Nat.mul_add,hw]

theorem safe_from_rev (k u v : Nat) (hr : reverse10 (M k*u)=M k*v)
    (hne : u≠v) : ¬Palindrome (M k*u) := by
  intro hp
  unfold Palindrome at hp
  rw [hr] at hp
  have he := Nat.eq_of_mul_eq_mul_left (M_pos k) hp
  omega

theorem safe_edges (k : Nat) :
    step (M k*9)=M k*11 ∧ step (M k*11)=M k*110 ∧
    step (M k*99)=M k*110 ∧ step (M k*81)=M k*173 ∧
    step (M k*173)=M k*902 ∧ step (M k*902)=M k*1793 ∧
    step (M k*891)=M k*1793 ∧
    ¬Palindrome (M k*9) ∧ ¬Palindrome (M k*11) ∧
    ¬Palindrome (M k*99) ∧ ¬Palindrome (M k*110) ∧
    ¬Palindrome (M k*81) ∧ ¬Palindrome (M k*173) ∧
    ¬Palindrome (M k*902) ∧ ¬Palindrome (M k*891) ∧
    ¬Palindrome (M k*1793) := by
  rcases raw k with ⟨h9,h11,h99,h110,h81,h173,h902,h891,h1793⟩
  exact ⟨step_from_rev k 9 2 11 h9 (by decide),
    step_from_rev k 11 99 110 h11 (by decide),
    step_from_rev k 99 11 110 h99 (by decide),
    step_from_rev k 81 92 173 h81 (by decide),
    step_from_rev k 173 729 902 h173 (by decide),
    step_from_rev k 902 891 1793 h902 (by decide),
    step_from_rev k 891 902 1793 h891 (by decide),
    safe_from_rev k 9 2 h9 (by decide),
    safe_from_rev k 11 99 h11 (by decide),
    safe_from_rev k 99 11 h99 (by decide),
    safe_from_rev k 110 99 h110 (by decide),
    safe_from_rev k 81 92 h81 (by decide),
    safe_from_rev k 173 729 h173 (by decide),
    safe_from_rev k 902 891 h902 (by decide),
    safe_from_rev k 891 902 h891 (by decide),
    safe_from_rev k 1793 7029 h1793 (by decide)⟩

theorem connected (k : Nat) :
    SafeComponent.Connected step Palindrome (M k*9) (M k*99) ∧
    SafeComponent.Connected step Palindrome (M k*81) (M k*891) := by
  rcases safe_edges k with ⟨h1,h2,h3,h4,h5,h6,h7,s1,s2,s3,_,s4,s5,s6,s7,_⟩
  constructor
  · have h : SafeComponent.Connected step Palindrome (M k*9) (M k*11) := by
      rw [←h1]
      exact .forward .refl s1
    have hy : SafeComponent.Connected step Palindrome (M k*9) (M k*110) := by
      rw [←h2]
      exact .forward h s2
    apply SafeComponent.Connected.backward _ s3
    rwa [h3]
  · have h : SafeComponent.Connected step Palindrome (M k*81) (M k*173) := by
      rw [←h4]
      exact .forward .refl s4
    have h' : SafeComponent.Connected step Palindrome (M k*81) (M k*902) := by
      rw [←h5]
      exact .forward h s5
    have hy : SafeComponent.Connected step Palindrome (M k*81) (M k*1793) := by
      rw [←h6]
      exact .forward h' s6
    apply SafeComponent.Connected.backward _ s7
    rwa [h7]

#print axioms raw
#print axioms safe_edges
#print axioms connected
end Fusion196.SmallRankScalarRelay
