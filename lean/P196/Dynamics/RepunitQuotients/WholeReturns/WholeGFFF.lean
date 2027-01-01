import P196.Dynamics.RepunitQuotients.WholeReturns.WholeGGFFF

namespace Fusion196.WholeGFFF
open Lychrel196 Fusion196.WholeGGFFF X07GuardBridge
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def S (m k : Nat) := k+R m k
def T (m k : Nat) := S m k+R m (S m k)
def V (m k : Nat) := T m k-10^m
def U (m k : Nat) := V m k+R m (V m k)
def nextK (m k : Nat) := U m k+R m (U m k)+1
def val (m k : Nat) := C m 1 k 0

theorem return_block (m k : Nat) (hk:k<10^m) (hs:S m k<10^m)
    (ht:10^m≤T m k) (hu:U m k<10^m) :
    nextK m k<10^(m+1) ∧
    orbit (val m k) 4=val (m+1) (nextK m k) ∧
    (S m k≠R m (S m k) → U m k≠R m (U m k) →
      ∀ j,j<4→¬Palindrome (orbit (val m k) j)) := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hv:V m k<10^m := by
    have hr:=paddedReverse_lt m (S m k)
    unfold V T
    omega
  have kn:nextK m k<10^(m+1) := by
    have hr:=paddedReverse_lt m (U m k)
    unfold nextK
    rw [Nat.pow_succ]
    omega
  have e1:step (C m 1 k 0)=C m 1 (S m k) 1 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hk (by decide)]
    unfold C S
    omega
  have e2:step (C m 1 (S m k) 1)=C m 3 (V m k) 2 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hs (by decide)]
    have hV:V m k+10^m=T m k:=Nat.sub_add_cancel ht
    change V m k+10^m=S m k+R m (S m k) at hV
    unfold C
    omega
  have e3:step (C m 3 (V m k) 2)=C m 5 (U m k) 5 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hv (by decide)]
    unfold C U
    omega
  have e4:step (C m 5 (U m k) 5)=C (m+1) 1 (nextK m k) 0 := by
    rw [step_C _ _ _ _ (by decide) (by decide) hu (by decide)]
    unfold C nextK
    rw [Nat.pow_succ]
    omega
  refine ⟨kn,?_,?_⟩
  · unfold val
    change step (step (step (step (C m 1 k 0))))=_
    rw [e1,e2,e3,e4]
  · intro hS hU j hj
    have b0:=nonpal_C m 1 k 0 (by decide) (by decide) hk (by decide) (by decide)
    have b2:=nonpal_C m 3 (V m k) 2 (by decide) (by decide) hv (by decide) (by decide)
    have b1:¬Palindrome (C m 1 (S m k) 1) := by
      intro h
      unfold Palindrome at h
      rw [reverse_C _ _ _ _ (by decide) (by decide) hs (by decide)] at h
      unfold C at h
      omega
    have b3:¬Palindrome (C m 5 (U m k) 5) := by
      intro h
      unfold Palindrome at h
      rw [reverse_C _ _ _ _ (by decide) (by decide) hu (by decide)] at h
      unfold C at h
      omega
    have hj':j=0∨j=1∨j=2∨j=3:=by omega
    rcases hj' with rfl|rfl|rfl|rfl
    · exact b0
    · change ¬Palindrome (step (C m 1 k 0))
      rw [e1];exact b1
    · change ¬Palindrome (step (step (C m 1 k 0)))
      rw [e1,e2];exact b2
    · change ¬Palindrome (step (step (step (C m 1 k 0))))
      rw [e1,e2,e3];exact b3

theorem existence_of_K_path (m : Nat) (k : Nat→Nat)
    (hk:∀t,k t<10^(m+t))
    (hs:∀t,S (m+t) (k t)<10^(m+t))
    (ht:∀t,10^(m+t)≤T (m+t) (k t))
    (hu:∀t,U (m+t) (k t)<10^(m+t))
    (hS:∀t,S (m+t) (k t)≠R (m+t) (S (m+t) (k t)))
    (hU:∀t,U (m+t) (k t)≠R (m+t) (U (m+t) (k t)))
    (hR:∀t,k (t+1)=nextK (m+t) (k t)) :
    DecimalLychrelExistence := by
  have he:∀t,orbit (val m (k 0)) (4*t)=val (m+t) (k t):=by
    intro t
    induction t with
    | zero => simp [orbit]
    | succ t ih =>
      rw [show 4*(t+1)=4*t+4 by omega,orbit_add_local,ih]
      have z:=(return_block (m+t) (k t) (hk t) (hs t) (ht t) (hu t)).2.1
      rw [z,←hR t,Nat.add_assoc]
  refine ⟨val m (k 0),?_⟩
  intro j
  rw [show j=4*(j/4)+j%4 by omega,orbit_add_local,he]
  exact (return_block _ _ (hk (j/4)) (hs (j/4)) (ht (j/4)) (hu (j/4))).2.2
    (hS (j/4)) (hU (j/4)) _ (Nat.mod_lt _ (by decide))

#print axioms Fusion196.WholeGFFF.return_block
#print axioms Fusion196.WholeGFFF.existence_of_K_path
end Fusion196.WholeGFFF
