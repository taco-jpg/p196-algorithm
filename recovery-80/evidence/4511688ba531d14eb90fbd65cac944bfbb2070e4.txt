import ParityProductBridge

namespace Fusion196.SmallerEvenParityBridge
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.ParityProductBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def T0 (k : Nat) := 10^(2*k)
def C (k : Nat) := 9+10*rep 90 k
def R0 (k e : Nat) := 10^(2*k+2+e)
def N0 (k e : Nat) := (R0 k e-1)*C k
def K_even (k e : Nat) := (R0 k e-1)*(10^(2*k+2)-1)
def K_odd (k e : Nat) := (R0 k e-1)*(10^(2*k+1)-1)
def S0 (k e : Nat) := (R0 k e-1)*(11*T0 k)

theorem t_pos (k : Nat) : 0<T0 k := Nat.pow_pos (by decide)
theorem r_ge (k e : Nat) : 100*T0 k≤R0 k e := by
  have h:10^(2*k+2)≤R0 k e := by
    unfold R0
    exact Nat.pow_le_pow_right (by decide : 0<10) (by omega)
  rw [Nat.pow_add] at h
  change T0 k*100≤R0 k e at h
  simpa [Nat.mul_comm] using h

theorem c_balance (k : Nat) : 11*C k+1=100*T0 k := by
  have h:=rep_balance 90 k
  change 99*rep 90 k+90=90*T0 k at h
  unfold C
  omega

theorem c_lo (k : Nat) : T0 k≤C k-1 := by
  have h:=c_balance k
  have hp:=t_pos k
  omega
theorem c_hi (k : Nat) : C k<10^(2*k+1) := by
  have h:=c_balance k
  have hp:=t_pos k
  rw [Nat.pow_succ]
  change C k<T0 k*10
  omega

private theorem rr90 : paddedReverse 2 90=9 := by decide +kernel

theorem c_pal (k : Nat) : paddedReverse (2*k+1) (C k)=C k := by
  unfold C
  rw [show 2*k+1=1+2*k by omega]
  change paddedReverse (1+2*k) (9+10^1*rep 90 k)=9+10*rep 90 k
  rw [reverse_blocks 1 (2*k) 9 (rep 90 k) (by decide) (rep_lt 90 k (by decide)),
    rep_rev 90 k (by decide),rr90,reverse_one]
  have h9:=rep_balance 9 k
  have h90:=rep_balance 90 k
  omega

theorem c_unit (k : Nat) : C k%10=9 := by unfold C; omega

theorem n0_div (k e : Nat) : N0 k e=K_even k e/11 := by
  have h:=c_balance k
  have hh:11*C k=10^(2*k+2)-1 := by
    rw [Nat.pow_add]
    change 11*C k=T0 k*100-1
    omega
  have heq:11*N0 k e=K_even k e := by
    unfold N0 K_even
    rw [show 11*((R0 k e-1)*C k)=(R0 k e-1)*(11*C k) by ac_rfl,hh]
  omega

theorem n0_rev (k e : Nat) :
    reverse10 (N0 k e)=(R0 k e-1)*(11*T0 k-C k) := by
  have hr:=r_ge k e
  have hlo:=c_lo k
  have hhi:=c_hi k
  have hCpos:0<C k := by unfold C; omega
  have hC:R0 k e>C k := by
    rw [Nat.pow_succ] at hhi
    change C k<T0 k*10 at hhi
    have hp:=t_pos k
    omega
  have hx:=Fusion196.IndependentGapRankRelay.reverse_factor (2*k+1) (e+1) (C k)
    (by omega) hCpos (by
      rw [show 2*k+1+(e+1)=2*k+2+e by omega]
      exact hC) (by simpa using hlo) (by omega)
  rw [show 2*k+1+(e+1)=2*k+2+e by omega] at hx
  change reverse10 (N0 k e)=(R0 k e-1)*(10^(2*k+1)-paddedReverse (2*k+1) (C k-1)) at hx
  have hpred:=reverse_predecessor_unit (2*k) (C k) (by rw [c_unit]; decide)
  rw [c_pal] at hpred
  change paddedReverse (2*k+1) (C k-1)+T0 k=C k at hpred
  rw [hx,show 10^(2*k+1)-paddedReverse (2*k+1) (C k-1)=11*T0 k-C k by
    rw [Nat.pow_succ]
    change T0 k*10-paddedReverse (2*k+1) (C k-1)=11*T0 k-C k
    have hp:=t_pos k
    omega]

theorem step_n0 (k e : Nat) : step (N0 k e)=S0 k e := by
  rw [step,n0_rev]
  unfold N0 S0
  rw [←Nat.mul_add]
  have h:=c_balance k
  rw [show C k+(11*T0 k-C k)=11*T0 k by omega]

theorem odd_rev (k e : Nat) :
    reverse10 (K_odd k e)=(R0 k e-1)*(T0 k+1) := by
  have hr:=r_ge k e
  have hp:=t_pos k
  have h10:10^(2*k+1)=10*T0 k := by simp [T0,Nat.pow_succ,Nat.mul_comm]
  have hx:=Fusion196.IndependentGapRankRelay.reverse_factor (2*k+1) (e+1) (10^(2*k+1)-1)
    (by omega) (by rw [h10]; omega)
    (by rw [show 2*k+1+(e+1)=2*k+2+e by omega,h10]; change 10*T0 k-1<R0 k e; omega)
    (by rw [show 2*k+1-1=2*k by omega,h10]; change T0 k≤10*T0 k-1-1; omega)
    (by rw [h10]; omega)
  rw [show 2*k+1+(e+1)=2*k+2+e by omega] at hx
  change reverse10 (K_odd k e)=(R0 k e-1)*(10^(2*k+1)-paddedReverse (2*k+1) (10^(2*k+1)-1-1)) at hx
  have h1:=reverse_high_zeros 1 (2*k) 1 (by decide)
  rw [reverse_one] at h1
  have h1':paddedReverse (2*k+1) 1=T0 k := by simpa [T0,Nat.add_comm] using h1
  have h2:=reverse_complement (2*k+1) 1 (by rw [h10]; omega)
  rw [h1'] at h2
  rw [hx,show 10^(2*k+1)-paddedReverse (2*k+1) (10^(2*k+1)-1-1)=T0 k+1 by omega]

theorem step_odd (k e : Nat) : step (K_odd k e)=S0 k e := by
  rw [step,odd_rev]
  unfold K_odd S0
  rw [←Nat.mul_add]
  have hp:=t_pos k
  rw [show 10^(2*k+1)-1+(T0 k+1)=11*T0 k by
    rw [Nat.pow_succ]
    change T0 k*10-1+(T0 k+1)=11*T0 k
    omega]

theorem safe_n0 (k e : Nat) : ¬Palindrome (N0 k e) := by
  intro h
  unfold Palindrome at h
  rw [n0_rev,N0] at h
  have hr:=r_ge k e
  have hp:=t_pos k
  have hc:=c_balance k
  have he:=Nat.eq_of_mul_eq_mul_left (show 0<R0 k e-1 by omega) h
  omega

theorem safe_odd (k e : Nat) : ¬Palindrome (K_odd k e) := by
  intro h
  unfold Palindrome at h
  rw [odd_rev,K_odd] at h
  have hr:=r_ge k e
  have hp:=t_pos k
  have he:=Nat.eq_of_mul_eq_mul_left (show 0<R0 k e-1 by omega) h
  rw [Nat.pow_succ] at he
  change T0 k+1=T0 k*10-1 at he
  omega

theorem safe_s0 (k e : Nat) : ¬Palindrome (S0 k e) := by
  by_cases hk:k=0
  · subst k
    have hr:=r_ge 0 e
    have ht:T0 0=1 := by decide
    rw [ht] at hr
    have hrev:=Fusion196.IndependentGapRankRelay.reverse_factor 2 e 11 (by decide) (by decide)
      (by change 11<R0 0 e; omega) (by decide) (by decide)
    change reverse10 ((R0 0 e-1)*11)=(R0 0 e-1)*(100-paddedReverse 2 10) at hrev
    rw [show paddedReverse 2 10=1 by decide +kernel] at hrev
    intro hbad
    unfold Palindrome S0 at hbad
    rw [ht,Nat.mul_one,hrev] at hbad
    have he:=Nat.eq_of_mul_eq_mul_left (show 0<R0 0 e-1 by omega) hbad
    omega
  · have hr:=r_ge k e
    have hp:=t_pos k
    apply Fusion196.IndependentGapRankRelay.safe_ten_mul
    · unfold S0
      exact Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (by omega))
    · refine ⟨(R0 k e-1)*11*10^(2*k-1),?_⟩
      unfold S0 T0
      rw [show 2*k=(2*k-1)+1 by omega,Nat.pow_succ]
      rw [show (2*k-1)+1-1 = 2*k-1 by omega]
      ac_rfl

theorem smaller_even_bridge (k e : Nat) :
    N0 k e=K_even k e/11 ∧
    step (N0 k e)=S0 k e ∧ step (K_odd k e)=S0 k e ∧
    ¬Palindrome (N0 k e) ∧ ¬Palindrome (K_odd k e) ∧ ¬Palindrome (S0 k e) :=
  ⟨n0_div k e,step_n0 k e,step_odd k e,safe_n0 k e,safe_odd k e,safe_s0 k e⟩

theorem smaller_even_connected (k e : Nat) :
    SafeComponent.Connected step Palindrome (N0 k e) (K_odd k e) := by
  apply SafeComponent.Connected.backward
  · rw [step_odd,←step_n0]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl (safe_n0 k e)
  · exact safe_odd k e

#print axioms smaller_even_bridge
#print axioms smaller_even_connected
end Fusion196.SmallerEvenParityBridge
