import P196.Dynamics.RepunitQuotients.MovingCuts.Complement

namespace Fusion196.MovingCutVariableSign
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.MovingCutComplement
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def S (m K : Nat) : Nat := K+R m K+1
def nextCore (m K g l l' : Nat) : Nat :=
  if l=l' then S m K+9*g*10^m else nextK m K

theorem inner_next_any (m l l' K g : Nat)
    (hl:l≤1) (hl':l'≤1) (hg:g≤1)
    (hguard:S m K<10^m) :
    innerResidue m l K+10^m*(9*l*g)=
      actualInner (m+g) l' (nextCore m K g l l') := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have h0:l=0∨l=1:=by omega
  have h1:l'=0∨l'=1:=by omega
  have h2:g=0∨g=1:=by omega
  unfold S at hguard
  rcases h0 with rfl|rfl <;> rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
    simp only [innerResidue,actualInner,nextCore,nextK,S,Nat.pow_succ,Nat.add_zero,
      Nat.sub_zero,Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,
      if_true,if_false,show ¬(1:Nat)=0 by decide,show ¬(0:Nat)=1 by decide] <;> omega

theorem normalized_step_any (k m a z K a' z' l l' g : Nat)
    (hk:0<k) (ha:a<10^k) (hal:10^(k-1)≤a)
    (hz:z<10^k) (hK:K<10^m) (hguard:S m K<10^m)
    (hl:l≤1) (hl':l'≤1) (hg:g≤1)
    (hlo:z+R k a=z'+10^k*l)
    (hhi:a+R k z+(1-l)=10^g*a'+9*l*g) :
    step (num k m a (actualInner m l K) z)=
      num k (m+g) a' (actualInner (m+g) l' (nextCore m K g l l')) z' := by
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hw:actualInner m l K<10^m:=by unfold actualInner; split <;> omega
  have h:=step_carries k m a (actualInner m l K) z a'
    (innerResidue m l K) z' l (1-l) g (9*l*g)
    hk ha hal hw hz hlo (inner_carry m l K hl hK hguard) hhi
  simpa only [inner_next_any m l l' K g hl hl' hg hguard] using h

def pair (m a K b : Nat) : Nat := b+10*(K+10^m*a)

theorem reverse_pair (m a K b : Nat) (ha:a<10) (hb:b<10) (hK:K<10^m) :
    R (m+2) (pair m a K b)=pair m b (R m K) a := by
  have hmul := Nat.mul_le_mul_left (10^m) (show a≤9 by omega)
  have hinner:K+10^m*a<10^(m+1):=by rw [Nat.pow_succ];omega
  have r:=reverse_blocks 1 (m+1) b (K+10^m*a) (by simpa using hb) hinner
  rw [reverse_blocks m 1 K a hK (by simpa using ha),reverse_one,
    Nat.mod_eq_of_lt ha,reverse_one,Nat.mod_eq_of_lt hb] at r
  rw [show 1+(m+1)=m+2 by omega,Nat.pow_succ] at r
  simpa [pair,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using r

theorem pair_sum_guard (m a K b : Nat)
    (ha:a<10) (hb:b<10) (hK:K<10^m) (hab:a+b=9) :
    S (m+2) (pair m a K b)=10*(9*10^m+S m K) := by
  unfold S
  rw [reverse_pair m a K b ha hb hK]
  unfold pair
  have hh:=congrArg (fun n=>10^m*n) hab
  simp only [Nat.mul_add] at hh
  simp only [Nat.mul_add]
  omega

theorem peel_guard (m a K b : Nat)
    (ha:a<10) (hb:b<10) (hK:K<10^m) (hab:a+b=9) :
    S (m+2) (pair m a K b)<10^(m+2) ↔ S m K<10^m := by
  rw [pair_sum_guard m a K b ha hb hK hab,Nat.pow_add]
  simp only [show (10:Nat)^2=100 by decide,Nat.mul_add,Nat.mul_comm (10^m) 100]
  omega

theorem peel_next (m a K b g l l' : Nat)
    (ha:a<10) (hb:b<10) (hK:K<10^m) (hab:a+b=9)
    (hguard:S m K<10^m) (hg:g≤1) :
    nextCore (m+2) (pair m a K b) g l l' =
      if l=l' then pair (m+g) 9 (nextCore m K g l l') 0
      else pair (m+g) 0 (nextCore m K g l l') 9 := by
  have hS:=pair_sum_guard m a K b ha hb hK hab
  have hp:0<10^m:=Nat.pow_pos (by decide)
  have hPow:10^(m+2)=100*10^m:=by rw [Nat.pow_add]; simp [Nat.mul_comm]
  have hEq:nextK (m+2) (pair m a K b)+S (m+2) (pair m a K b)+1=10^(m+2):=by
    have hguard':S (m+2) (pair m a K b)<10^(m+2):=(peel_guard m a K b ha hb hK hab).2 hguard
    unfold nextK S at *
    omega
  have hEq0:nextK m K+S m K+1=10^m:=by unfold nextK S at *;omega
  have hgg:g=0∨g=1:=by omega
  by_cases he:l=l'
  · simp only [nextCore,he,if_true,hS]
    unfold pair
    simp only [Nat.zero_add]
    change 10*(9*10^m+S m K)+9*g*10^(m+2)=
      10*(S m K+9*g*10^m+10^(m+g)*9)
    rw [hPow]
    rcases hgg with rfl|rfl <;>
      simp only [Nat.zero_mul,Nat.mul_zero,Nat.one_mul,Nat.mul_one,Nat.add_zero,
        Nat.pow_succ,Nat.mul_add,Nat.mul_assoc] <;> omega
  · simp only [nextCore,he,if_false]
    change nextK (m+2) (pair m a K b)=9+10*nextK m K
    rw [hS,hPow] at hEq
    omega

#print axioms Fusion196.MovingCutVariableSign.inner_next_any
#print axioms Fusion196.MovingCutVariableSign.normalized_step_any
#print axioms Fusion196.MovingCutVariableSign.reverse_pair
#print axioms Fusion196.MovingCutVariableSign.peel_guard
#print axioms Fusion196.MovingCutVariableSign.peel_next
end Fusion196.MovingCutVariableSign
