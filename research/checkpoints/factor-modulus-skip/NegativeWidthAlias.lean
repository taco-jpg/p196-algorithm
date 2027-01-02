import NegativeDerivativeRegulator
import DerivativePhysicalBounds
import DerivativeMaskGeometry
import P196.Foundations.SafeComponent

namespace Fusion196.NegativeWidthAlias
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Run Good length Phi mask)
open Fusion196.DerivativeNumericAdapter (rank bits9 connected_of_same_next)
open Fusion196.DerivativePhysicalBounds (pal_cap_phi)
open Fusion196.DerivativeMaskGeometry (highGap highest_pair_bound)
open Fusion196.NegativeDerivativeOracle
open Fusion196.NegativeDerivativeRegulator (step_pal_mask Phi_append)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)
private theorem pow_le (a b : Nat) (h:a≤b) : 10^a≤10^b :=
  Nat.pow_le_pow_right (by decide :0<10) h

def T (a : Nat) := 10^(a-2)
def Q (a r : Nat) := 10^(a-1-r)
def H (r : Nat) := 10^r
def AS (a r : Nat) := 21*T a+Q a r
def BS (r : Nat) := H r+1
def AL (a r : Nat) := 111*T a+10*Q a r
def BL (r : Nat) := H r+100
def AO (a : Nat) := 121*T a
def BO (r : Nat) := 11*H r-11

private theorem p100 (a:Nat) (ha:2≤a) : 10^a=100*T a := by
  unfold T
  rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,show 2+(a-2)=a by omega]
private theorem p1000 (a:Nat) (ha:2≤a) : 10^(a+1)=1000*T a:=by
  rw [Nat.pow_succ,p100 a ha,show (1000:Nat)=100*10 by decide]
  ac_rfl
private theorem qscale (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    Q a r*10^(r-1)=T a:=by
  unfold Q T
  rw [←Nat.pow_add];congr 1;omega
private theorem qscale2 (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    (10*Q a r)*10^(r-2)=T a:=by
  unfold Q T
  rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,←Nat.pow_add];congr 1;omega

theorem cap_bounds (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    10^(a-1)≤AS a r-1 ∧ AS a r<10^a ∧ 0<BS r ∧ BS r<10^a ∧
    10^a≤AL a r-1 ∧ AL a r<10^(a+1) ∧ 0<BL r ∧ BL r<10^(a+1) := by
  have hT:100≤T a:=by unfold T;change (10:Nat)^2≤10^(a-2);exact pow_le _ _ (by omega)
  have hQ:0<Q a r:=pow_pos _
  have hQT:Q a r≤T a:=pow_le _ _ (by omega)
  have hHT:H r≤T a:=pow_le _ _ (by omega)
  have hP:=p100 a (by omega)
  have hP':=p1000 a (by omega)
  have h10:10^(a-1)=10*T a:=by unfold T;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-2)=a-1 by omega]
  rw [hP,hP',h10]
  unfold AS BS AL BL
  omega

private theorem r21 : paddedReverse 2 21=12:=by decide +kernel
private theorem r111 : paddedReverse 3 111=111:=by decide +kernel
private theorem r99 : paddedReverse 2 99=99:=by decide +kernel
private theorem r1 : paddedReverse 1 1=1:=by decide +kernel

theorem phi_AS (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    Phi a (AS a r)=10*H r-12 := by
  have hQ:0<Q a r:=pow_pos _
  have hQT:Q a r≤T a:=pow_le _ _ (by omega)
  have he:=reverse_blocks (a-2) 2 (Q a r-1) 21 (by change Q a r-1<T a;omega) (by decide)
  rw [r21,show a-2+2=a by omega] at he
  have hn:Q a r-1+10^(a-2)*21=AS a r-1:=by
    unfold AS T;rw [Nat.mul_comm 21];omega
  rw [hn] at he
  have hR:=reverse_high_zeros (a-1-r) (r-1) (Q a r-1) (by unfold Q at *;omega)
  rw [show a-1-r+(r-1)=a-2 by omega,show Q a r-1=10^(a-1-r)-1 by rfl,reverse_nines] at hR
  change paddedReverse (a-2) (Q a r-1)=10^(r-1)*(Q a r-1) at hR
  rw [hR] at he
  have hbal:=congrArg (fun t=>10^(r-1)*t) (Nat.sub_add_cancel (show 1≤Q a r by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hbal
  rw [Nat.mul_comm (10^(r-1)) (Q a r),qscale a r hr ha] at hbal
  have hmul:=congrArg (fun t=>100*t) hbal
  simp only [Nat.mul_add] at hmul
  have hp:100*10^(r-1)=10*H r:=by
    unfold H
    calc
      _=10^(2+(r-1)):=by rw [Nat.pow_add]
      _=10^(r+1):=by congr 1;omega
      _=_:=by rw [Nat.pow_succ];ac_rfl
  rw [hp] at hmul
  unfold Phi
  rw [he,p100 a (by omega)]
  omega

theorem phi_BS (a r:Nat) (_hr:2≤r) (ha:r+2≤a) :
    Phi a (BS r)=10^a-Q a r := by
  unfold Phi BS H Q
  have hp:=pow_pos r
  rw [show 10^r+1-1=10^r by omega]
  have h1:=reverse_high_zeros (r+1) (a-r-1) (10^r) (by rw [Nat.pow_succ];have hp:=pow_pos r;omega)
  have h2:=reverse_low_zeros r 1 1 (by decide)
  rw [show 10^r*1=10^r by omega,r1] at h2
  rw [show r+1+(a-r-1)=a by omega,h2] at h1
  rw [h1,Nat.mul_one,show a-r-1=a-1-r by omega]

theorem phi_AL (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    Phi (a+1) (AL a r)=10*H r-111 := by
  have hQ:0<Q a r:=pow_pos _
  have hQT:10*Q a r≤T a:=by
    unfold Q T
    rw [show 10*10^(a-1-r)=10^(a-r) by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add];congr 1;omega]
    exact pow_le _ _ (by omega)
  have he:=reverse_blocks (a-2) 3 (10*Q a r-1) 111 (by change 10*Q a r-1<T a;omega) (by decide)
  rw [r111,show a-2+3=a+1 by omega] at he
  have hn:10*Q a r-1+10^(a-2)*111=AL a r-1:=by unfold AL T;rw [Nat.mul_comm 111];omega
  rw [hn] at he
  have hQpow:10*Q a r=10^(a-r):=by
    unfold Q;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add];congr 1;omega
  have hR:=reverse_high_zeros (a-r) (r-2) (10*Q a r-1) (by rw [←hQpow];omega)
  rw [show a-r+(r-2)=a-2 by omega,hQpow,reverse_nines] at hR
  rw [←hQpow] at hR
  rw [hR] at he
  have hbal:=congrArg (fun t=>10^(r-2)*t) (Nat.sub_add_cancel (show 1≤10*Q a r by omega))
  simp only [Nat.mul_add,Nat.mul_one] at hbal
  rw [Nat.mul_comm (10^(r-2)) (10*Q a r),qscale2 a r hr ha] at hbal
  have hmul:=congrArg (fun t=>1000*t) hbal
  simp only [Nat.mul_add] at hmul
  have hp:1000*10^(r-2)=10*H r:=by
    unfold H;rw [show (1000:Nat)=10^3 by decide,←Nat.pow_add,show 3+(r-2)=r+1 by omega,Nat.pow_succ];ac_rfl
  rw [hp] at hmul
  unfold Phi
  rw [he,p1000 a (by omega)]
  omega

theorem phi_BL (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    Phi (a+1) (BL r)=10*T a-10*Q a r := by
  have he:=reverse_blocks r (a+1-r) 99 1 (by
    have hp:100≤10^r:=pow_le 2 r hr;omega) (by
    have hp:10≤10^(a+1-r):=pow_le 1 _ (by omega);omega)
  rw [show r+(a+1-r)=a+1 by omega] at he
  have hn:99+10^r*1=BL r-1:=by unfold BL H;omega
  rw [hn] at he
  have h1:=reverse_high_zeros 1 (a-r) 1 (by decide)
  rw [show 1+(a-r)=a+1-r by omega,r1,Nat.mul_one] at h1
  have h2:=reverse_high_zeros 2 (r-2) 99 (by decide)
  rw [show 2+(r-2)=r by omega,r99] at h2
  rw [h1,h2] at he
  have hq:10^(a-r)=10*Q a r:=by unfold Q;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add];congr 1;omega
  have hp:10^(a+1-r)*(10^(r-2)*99)=990*T a:=by
    rw [←Nat.mul_assoc,←Nat.pow_add,show a+1-r+(r-2)=a-1 by omega,
      show 10^(a-1)=10*T a by unfold T;rw [show (10:Nat)=10^1 by decide,←Nat.pow_add,show 1+(a-2)=a-1 by omega]]
    rw [show (990:Nat)=10*99 by decide];ac_rfl
  rw [hq,hp] at he
  unfold Phi
  rw [he,p1000 a (by omega)]
  omega

theorem cap_alias (a r:Nat) (hr:2≤r) (ha:r+2≤a) :
    AS a r+Phi a (BS r)=AO a ∧ BS r+Phi a (AS a r)=BO r ∧
    AL a r+Phi (a+1) (BL r)=AO a ∧ BL r+Phi (a+1) (AL a r)=BO r := by
  have hP:=p100 a (by omega)
  have hH:100≤H r:=pow_le 2 r hr
  have hQ:Q a r≤T a:=pow_le _ _ (by omega)
  have h10Q:10*Q a r≤T a:=by
    unfold Q T
    rw [show 10*10^(a-1-r)=10^(a-r) by rw [show (10:Nat)=10^1 by decide,←Nat.pow_add];congr 1;omega]
    exact pow_le _ _ (by omega)
  rw [phi_AS a r hr ha,phi_BS a r hr ha,phi_AL a r hr ha,phi_BL a r hr ha,hP]
  unfold AS BS AL BL AO BO
  omega

#print axioms cap_bounds
#print axioms cap_alias
end Fusion196.NegativeWidthAlias
