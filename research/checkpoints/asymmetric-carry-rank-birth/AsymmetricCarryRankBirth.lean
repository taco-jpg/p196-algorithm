import MixedPulseReversal

namespace Fusion196.AsymmetricCarryRankBirth
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.MixedPulseReversal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

def J (j:Nat):=10^j
def L (j:Nat):=10^(j+1)
def E (j:Nat):=2*(j+1)
def R (j:Nat):=10^(E j)
def k (j:Nat):=L j-1
def a (j:Nat):=L j*k j
def u (j:Nat):=a j-1
def Q (j:Nat):=9*L j*J j-2
def z (j:Nat):=9*J j-2
def P (j g:Nat):=R j*10^g

theorem Jpos (j:Nat):0<J j:=Nat.pow_pos (by decide)
theorem Lsplit (j:Nat):L j=10*J j:=by simp [L,J,Nat.pow_succ,Nat.mul_comm]
theorem Rsplit (j:Nat):R j=L j*L j:=by
 unfold R E L
 rw [show 2*(j+1)=j+1+(j+1) by omega,Nat.pow_add]
theorem a_balance (j:Nat):a j+L j=R j:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have h:=congrArg (fun n:Nat=>L j*n) (Nat.sub_add_cancel (show 1≤L j by omega))
 simp only [Nat.mul_add,Nat.mul_one] at h
 simpa [a,k,Rsplit] using h
theorem u_balance (j:Nat):u j+1+L j=R j:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have ha:=a_balance j
 have hu:0<a j:=by
  unfold a k
  have h:L j-1>0:=by omega
  exact Nat.mul_pos (by omega) h
 unfold u
 omega
theorem auxR (j:Nat):R j=10*(L j*J j):=by rw [Rsplit,Lsplit];ac_rfl
theorem Jbound (j:Nat):1≤J j:=Jpos j

theorem k_rev (j:Nat):paddedReverse (E j) (k j)=a j:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 unfold E k a L
 rw [show 2*(j+1)=j+1+(j+1) by omega,reverse_high_zeros (j+1) (j+1) (10^(j+1)-1) (by have hh:0<(10:Nat)^(j+1):=Nat.pow_pos (by decide);omega),reverse_nines]
 rfl

theorem a_rev (j:Nat):paddedReverse (E j) (a j)=k j:=by
 unfold E a k L
 rw [show 2*(j+1)=j+1+(j+1) by omega,reverse_low_zeros (j+1) (j+1) (10^(j+1)-1) (by have h:0<(10:Nat)^(j+1):=Nat.pow_pos (by decide);omega),reverse_nines]

theorem one_rev (j:Nat):paddedReverse (E j) 1=L j*J j:=by
 unfold E
 rw [show 2*(j+1)=1+(j+(j+1)) by omega,reverse_high_zeros 1 (j+(j+1)) 1 (by decide),Nat.pow_add]
 change 10^j*10^(j+1)*1=_
 simp [L,J,Nat.mul_comm]

theorem small_rev (j:Nat):paddedReverse (j+1) (L j-2)=9*J j-1:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have hh:=reverse_complement (j+1) 1 (by change 1<L j;omega)
 have h1:paddedReverse (j+1) 1=J j:=by
  rw [show j+1=1+j by omega,reverse_high_zeros 1 j 1 (by decide)]
  rw [show paddedReverse 1 1=1 by decide,Nat.mul_one]
  rfl
 change paddedReverse (j+1) (L j-1-1)+paddedReverse (j+1) 1+1=L j at hh
 rw [h1,show L j-1-1=L j-2 by omega] at hh
 omega

theorem u_rev (j:Nat):paddedReverse (E j) (u j)+11*J j=R j+k j:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have ha:=a_balance j
 have hu:=u_balance j
 have hr:=Rsplit j
 have hk:0<k j:=by unfold k;omega
 have hfit:k j<L j:=by unfold k;omega
 have hc:L j-2<L j:=by omega
 have hlin:L j*(L j-2)+L j+L j=R j:=by
  have h:=congrArg (fun n:Nat=>L j*n) (Nat.sub_add_cancel (show 2≤L j by omega))
  simp only [Nat.mul_add] at h
  rw [Nat.mul_comm (L j) 2] at h
  rw [hr]
  omega
 have he:u j=k j+L j*(L j-2):=by unfold k;omega
 unfold E
 rw [he]
 change paddedReverse (2*(j+1)) (k j+10^(j+1)*(L j-2))+11*J j=R j+k j
 rw [show 2*(j+1)=j+1+(j+1) by omega,reverse_blocks (j+1) (j+1) (k j) (L j-2) hfit hc,small_rev]
 have hkr:paddedReverse (j+1) (k j)=k j:=by unfold k L;exact reverse_nines _
 rw [hkr]
 have hh:9*J j-1+11*J j=2*L j-1:=by omega
 have hmul:L j*k j=R j-L j:=by change L j*k j+L j=R j at ha;omega
 change (9*J j-1)+L j*k j+11*J j=_
 rw [hmul]
 unfold k
 omega

def sw (j g d:Nat):List Block :=
 [(E j,k j),(g,d-1),(E j,1),(g,10^g-d),(E j,u j)]

def tw (j g:Nat):List Block :=
 [(E j+g,z j),(E j+g,P j g-Q j),(E j+1,2*a j-1)]

theorem Psplit (j g:Nat):10^(E j+g)=P j g:=by simp [P,R,Nat.pow_add]

theorem src_full (j g d:Nat) (hd:0<d)(hD:d≤10^g):
 Bounded (sw j g d) ∧ Full (sw j g d):=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have hu:=u_balance j
 have hr:=Rsplit j
 have hJ:10≤L j:=by omega
 have hL:L j≤R j:=by rw [hr];simpa using Nat.le_mul_of_pos_right (L j) (by omega :0<L j)
 have htop:10^(E j-1)≤u j:=by
  have he:E j-1=j+(j+1):=by unfold E;omega
  rw [he,Nat.pow_add]
  change J j*L j≤u j
  have hm: R j=10*(J j*L j):=by rw [auxR];ac_rfl
  have hm2:L j≤J j*L j:=by exact Nat.le_mul_of_pos_left _ hp
  omega
 have huf:u j<R j:=by omega
 have hk:k j<R j:=by unfold k;omega
 have h1:1<R j:=by omega
 have h0:d-1<10^g:=by omega
 have h2:10^g-d<10^g:=by omega
 refine ⟨⟨hk,h0,h1,h2,huf,True.intro⟩,?_⟩
 unfold sw
 exact full_cons _ _ _ hk (full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_cons _ _ _ h2
  (full_single _ _ (by unfold E;omega) htop huf))))

theorem tgt_full (j g:Nat):
 Bounded (tw j g) ∧ Full (tw j g):=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have ha:=a_balance j
 have hr:=Rsplit j
 have hR:=auxR j
 have hL:L j≤R j:=by rw [hr];simpa using Nat.le_mul_of_pos_right (L j) (by omega:0<L j)
 have hRL:3*L j≤R j:=by
  rw [hr]
  exact Nat.mul_le_mul_right (L j) (by omega)
 have hP:R j≤P j g:=by unfold P;exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
 have hQ:0<Q j ∧ Q j<R j:=by
  unfold Q
  rw [Nat.mul_assoc]
  have hm:L j≤L j*J j:=by exact Nat.le_mul_of_pos_right _ hp
  omega
 have hz:z j<R j:=by
  unfold z
  have hm:J j≤L j*J j:=by simpa using Nat.le_mul_of_pos_left (J j) (by omega:0<L j)
  omega
 have htt:10^(E j+1)=10*R j:=by simp [R,Nat.pow_succ,Nat.mul_comm]
 have htop:R j≤2*a j-1:=by omega
 have hfit:2*a j-1<10*R j:=by omega
 have h0:z j<10^(E j+g):=by rw [Psplit];omega
 have h1:P j g-Q j<10^(E j+g):=by rw [Psplit];omega
 have h2:2*a j-1<10^(E j+1):=by rw [htt];exact hfit
 refine ⟨⟨h0,h1,h2,True.intro⟩,?_⟩
 unfold tw
 exact full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_single _ _ (by omega) htop h2))

theorem num_src (j g d:Nat):
 num (sw j g d)=k j+R j*(d-1)+P j g+R j*P j g*(10^g-d)+P j g*P j g*u j:=by
 simp only [sw,num,Nat.mul_zero,Nat.add_zero,R,P,Nat.mul_add,Nat.mul_assoc]
 ac_rfl

theorem back_src (j g d:Nat) (hd:0<d)(hD:d≤10^g)
 (hpal:paddedReverse g (d-1)=d-1):
 backwards (sw j g d)=paddedReverse (E j) (u j)+R j*(10^g-d)+P j g*(L j*J j)+
  R j*P j g*(d-1)+P j g*P j g*a j:=by
 have hf:d-1<10^g:=by omega
 have he:10^g-1-(d-1)=10^g-d:=by omega
 have hh:=reverse_complement g (d-1) hf
 rw [he,hpal] at hh
 have hh':paddedReverse g (10^g-d)=10^g-d:=by omega
 simp only [sw,backwards,scale,Nat.mul_one,Nat.zero_add,k_rev,one_rev,hpal,hh',R,P,Nat.mul_assoc]
 ac_rfl

theorem src_balance (j g d:Nat) (hd:0<d)(hD:d≤10^g):
 num (sw j g d)+d*R j*P j g+(a j+1)=a j*(P j g*P j g)+P j g+d*R j:=by
 rw [num_src]
 let R0:=R j
 let P0:=P j g
 let U0:=10^g
 let a0:=a j
 let k0:=k j
 let u0:=u j
 change k0+R0*(d-1)+P0+R0*P0*(U0-d)+P0*P0*u0+d*R0*P0+(a0+1)=a0*(P0*P0)+P0+d*R0
 have hR:R0*U0=P0:=rfl
 have ha:=a_balance j
 have hu:=u_balance j
 have hk:a0+1+k0=R0:=by
  change a j+1+k j=R j
  have hp:=Jpos j
  have hl:=Lsplit j
  unfold k
  omega
 have h0:R0*(d-1)+R0=R0*d:=by
  calc _=R0*((d-1)+1):=by simp [Nat.mul_add]
       _=_:=by rw [Nat.sub_add_cancel (show 1≤d by omega)]
 have h1:R0*P0*(U0-d)+R0*P0*d=P0*P0:=by
  rw [←Nat.mul_add,Nat.sub_add_cancel hD]
  calc _=R0*U0*P0:=by ac_rfl
       _=_:=by rw [hR]
 have h2:P0*P0*u0+P0*P0=P0*P0*a0:=by
  have h:u0+1=a0:=by unfold u0 a0;omega
  calc _=P0*P0*(u0+1):=by simp [Nat.mul_add]
       _=_:=by rw [h]
 rw [Nat.mul_comm d R0,Nat.mul_assoc R0 d P0]
 have h3:R0*(d*P0)=R0*P0*d:=by ac_rfl
 rw [h3,Nat.mul_comm a0 (P0*P0)]
 omega

theorem step_balance (j g d:Nat) (hd:0<d)(hD:d≤10^g)
 (hpal:paddedReverse g (d-1)=d-1):
 step (num (sw j g d))+Q j*P j g=2*a j*(P j g*P j g)+z j:=by
 obtain ⟨hb,hf⟩:=src_full j g d hd hD
 unfold step
 rw [actual_reverse _ hb hf,num_src,back_src j g d hd hD hpal]
 let R0:=R j
 let P0:=P j g
 let U0:=10^g
 let a0:=a j
 let k0:=k j
 let u0:=u j
 let v0:=paddedReverse (E j) (u j)
 let W:=L j*J j
 let Q0:=Q j
 let z0:=z j
 change k0+R0*(d-1)+P0+R0*P0*(U0-d)+P0*P0*u0+
  (v0+R0*(U0-d)+P0*W+R0*P0*(d-1)+P0*P0*a0)+Q0*P0=2*a0*(P0*P0)+z0
 have hR:R0*U0=P0:=rfl
 have h0:R0*(d-1)+R0*(U0-d)+R0=P0:=by
  calc _=R0*((d-1)+(U0-d)+1):=by simp only [Nat.mul_add,Nat.mul_one]
       _=P0:=by rw [show (d-1)+(U0-d)+1=U0 by omega,hR]
 have h1:R0*P0*(U0-d)+R0*P0*(d-1)+R0*P0=P0*P0:=by
  calc _=R0*P0*((U0-d)+(d-1)+1):=by simp only [Nat.mul_add,Nat.mul_one]
       _=R0*P0*U0:=by rw [show (U0-d)+(d-1)+1=U0 by omega]
       _=R0*U0*P0:=by ac_rfl
       _=_:=by rw [hR]
 have hp:=Jpos j
 have hl:=Lsplit j
 have hu:=u_balance j
 have ha:=a_balance j
 have hz:=auxR j
 have hQ:Q0+W+2=R0:=by
  unfold Q0 Q R0 W
  rw [Nat.mul_assoc]
  have hh:L j≤L j*J j:=Nat.le_mul_of_pos_right _ hp
  omega
 have h2:Q0*P0+P0*W+P0+P0=R0*P0:=by
  calc _=(Q0+W+2)*P0:=by simp only [Nat.add_mul,Nat.mul_comm P0 W,Nat.mul_comm 2 P0,Nat.mul_two];ac_rfl
       _=_:=by rw [hQ]
 have hv:=u_rev j
 have h3:k0+v0=R0+z0:=by
  unfold k0 v0 R0 z0 z k
  unfold k at hv
  omega
 have h4:P0*P0*u0+P0*P0*a0+P0*P0=2*a0*(P0*P0):=by
  calc _=(P0*P0)*(u0+a0+1):=by simp only [Nat.mul_add,Nat.mul_one]
       _=(P0*P0)*(2*a0):=by
        have h:u0+1=a0:=by unfold u0 a0;omega
        rw [show u0+a0+1=2*a0 by omega]
       _=_:=by ac_rfl
 omega

theorem target_balance (j g:Nat):
 num (tw j g)+Q j*P j g=2*a j*(P j g*P j g)+z j:=by
 have hp:=Jpos j
 have hl:=Lsplit j
 have hr:=auxR j
 have hP:R j≤P j g:=by unfold P;exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
 have hQ:Q j≤P j g:=by unfold Q;rw [Nat.mul_assoc];omega
 have h0:0<a j:=by
  unfold a k
  exact Nat.mul_pos (by omega) (by omega)
 simp only [tw,num,Psplit,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc]
 let P0:=P j g
 let a0:=a j
 let Q0:=Q j
 let z0:=z j
 change z0+(P0*(P0-Q0)+P0*(P0*(2*a0-1)))+Q0*P0=2*(a0*(P0*P0))+z0
 have h1:P0*(P0-Q0)+Q0*P0=P0*P0:=by rw [Nat.mul_comm Q0 P0,←Nat.mul_add,Nat.sub_add_cancel hQ]
 have h2:P0*(P0*(2*a0-1))+P0*P0=2*a0*(P0*P0):=by
  rw [←Nat.mul_assoc]
  calc _=P0*P0*((2*a0-1)+1):=by simp [Nat.mul_add]
       _=_:=by rw [Nat.sub_add_cancel (show 1≤2*a0 by omega)];ac_rfl
 simp only [Nat.mul_assoc] at h1 h2 ⊢
 omega

theorem actual_birth (j g d:Nat)(hd:0<d)(hD:d≤10^g)
 (hpal:paddedReverse g (d-1)=d-1):
 step (num (sw j g d))=num (tw j g):=by
 have hs:=step_balance j g d hd hD hpal
 have ht:=target_balance j g
 omega

theorem target_factor (j g:Nat):
 num (tw j g)=(L j*P j g-1)*(2*k j*P j g-z j):=by
 let P0:=P j g
 let L0:=L j
 let a0:=a j
 let k0:=k j
 let Q0:=Q j
 let z0:=z j
 have hp:=Jpos j
 have hL:=Lsplit j
 have hR:=auxR j
 have hP:R j≤P0:=by unfold P0 P;exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
 have hk:0<k0:=by unfold k0 k;omega
 have hPp:0<P0:=by have hrp:0<R j:=Nat.pow_pos (by decide);omega
 have hz:z0≤2*k0*P0:=by
  have h0:z0≤2*k0:=by unfold z0 z k0 k;omega
  have h1:2*k0≤2*k0*P0:=Nat.le_mul_of_pos_right _ hPp
  omega
 have h1:L0*P0-1+1=L0*P0:=Nat.sub_add_cancel (Nat.mul_pos (by unfold L0;omega) hPp)
 have h2:2*k0*P0-z0+z0=2*k0*P0:=Nat.sub_add_cancel hz
 let Y:=(L0*P0-1)*(2*k0*P0-z0)
 have h3:Y+(L0*P0-1)*z0+(2*k0*P0)=L0*P0*(2*k0*P0):=by
  unfold Y
  rw [←Nat.mul_add,h2]
  calc _=(L0*P0-1+1)*(2*k0*P0):=by simp [Nat.add_mul]
       _=_:=by rw [h1]
 have h4:(L0*P0-1)*z0+z0=L0*P0*z0:=by
  calc _=(L0*P0-1+1)*z0:=by simp [Nat.add_mul]
       _=_:=by rw [h1]
 have he: L0*z0+2*k0=Q0:=by
  unfold L0 z0 z k0 k Q0 Q
  have hh:=congrArg (fun v:Nat=>L j*v) (Nat.sub_add_cancel (show 2≤9*J j by omega))
  simp only [Nat.mul_add] at hh
  rw [Nat.mul_comm (L j) (9*J j),Nat.mul_assoc,Nat.mul_comm (L j) 2] at hh
  rw [Nat.mul_assoc,Nat.mul_comm (L j) (J j)]
  omega
 have h5:L0*P0*z0+2*k0*P0=Q0*P0:=by
  calc _=(L0*z0+2*k0)*P0:=by simp only [Nat.add_mul,Nat.mul_assoc];ac_rfl
       _=_:=by rw [he]
 have h6:L0*P0*(2*k0*P0)=2*a0*(P0*P0):=by unfold a0 a L0 k0;ac_rfl
 have ht:=target_balance j g
 change num (tw j g)+Q0*P0=2*a0*(P0*P0)+z0 at ht
 change num (tw j g)=Y
 omega

theorem source_factor (j g d:Nat)(hd:0<d)(hD:d≤10^g):
 num (sw j g d)=(P j g-1)*(a j*P j g+(a j+1)-d*R j):=by
 let P0:=P j g
 let R0:=R j
 let a0:=a j
 have hp:0<P0:=Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
 have hD0:d*R0≤P0:=by
  have h:=Nat.mul_le_mul_right R0 hD
  change d*R0≤10^g*R0 at h
  rw [Nat.mul_comm (10^g) R0] at h
  exact h
 have ha:0<a0:=by
  have h:=Jpos j
  have hl:=Lsplit j
  unfold a0 a k
  exact Nat.mul_pos (by omega) (by omega)
 have hA:P0≤a0*P0:=Nat.le_mul_of_pos_left _ ha
 let W:=a0*P0+(a0+1)-d*R0
 have hW:W+d*R0=a0*P0+(a0+1):=Nat.sub_add_cancel (by omega)
 let Y:=(P0-1)*W
 have h1:Y+W=P0*W:=by
  unfold Y
  calc _=(P0-1+1)*W:=by simp [Nat.add_mul]
       _=_:=by rw [Nat.sub_add_cancel hp]
 have h2:P0*W+P0*(d*R0)=P0*(a0*P0)+P0*(a0+1):=by
  rw [←Nat.mul_add,hW,Nat.mul_add]
 have h3:P0*(a0+1)=P0*a0+P0:=by simp [Nat.mul_add]
 have h4:P0*(d*R0)=d*R0*P0:=by ac_rfl
 have h5:P0*(a0*P0)=a0*(P0*P0):=by ac_rfl
 rw [h3,h4,h5,Nat.mul_comm P0 a0] at h2
 have hs:=src_balance j g d hd hD
 change num (sw j g d)+d*R0*P0+(a0+1)=a0*(P0*P0)+P0+d*R0 at hs
 change num (sw j g d)=Y
 omega

theorem canonical_source (j g:Nat):
 num (sw j g 1)=k j*((P j g-1)*(L j*P j g-1)):=by
 have hu:1≤10^g:=Nat.pow_pos (by decide)
 rw [source_factor j g 1 (by decide) hu,Nat.one_mul]
 have hp:=Jpos j
 have hl:=Lsplit j
 have ha:=a_balance j
 have hk:a j+1+k j=R j:=by unfold k;omega
 have hP:0<P j g:=Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
 have h1:1≤L j*P j g:=Nat.mul_pos (by omega) hP
 have h2:k j*(L j*P j g-1)+k j=a j*P j g:=by
  calc _=k j*((L j*P j g-1)+1):=by simp [Nat.mul_add]
       _=k j*(L j*P j g):=by rw [Nat.sub_add_cancel h1]
       _=_:=by unfold a;ac_rfl
 have hh:a j*P j g+(a j+1)-R j=k j*(L j*P j g-1):=by omega
 rw [hh]
 ac_rfl

theorem width_gain (j g d:Nat):width (tw j g)=width (sw j g d)+1:=by simp [tw,sw,width];omega

theorem safe_src (j g d:Nat)(hd:0<d)(hD:d≤10^g)
 (hpal:paddedReverse g (d-1)=d-1):
 ¬Palindrome (num (sw j g d)):=by
 obtain ⟨hb,hf⟩:=src_full j g d hd hD
 let low:List Block:=[(E j,k j),(g,d-1),(E j,1),(g,10^g-d)]
 have hlow:Bounded low:=by
  change Bounded (sw j g d) at hb
  simp only [sw,Bounded] at hb
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,True.intro⟩
 have hwn:10^(width low)=P j g*P j g:=by
  unfold low
  simp only [width,Nat.add_zero]
  rw [show E j+(g+(E j+g))=(E j+g)+(E j+g) by omega,Nat.pow_add,Psplit]
 have hlt:=num_lt low hlow
 rw [hwn] at hlt
 have hn:num (sw j g d)=num low+P j g*P j g*u j:=by
  unfold low
  simp only [sw,num,Nat.mul_zero,Nat.add_zero,R,P,Nat.mul_add,Nat.mul_assoc]
  ac_rfl
 have hB:backwards (sw j g d)≥P j g*P j g*a j:=by rw [back_src j g d hd hD hpal];omega
 have ha:u j+1=a j:=by have h:=u_balance j;have hh:=a_balance j;omega
 have hmul:P j g*P j g*a j=P j g*P j g*u j+P j g*P j g:=by rw [←ha,Nat.mul_add,Nat.mul_one]
 intro h
 change reverse10 (num (sw j g d))=num (sw j g d) at h
 rw [actual_reverse _ hb hf,hn] at h
 omega

theorem safe_tgt (j g:Nat):¬Palindrome (num (tw j g)):=by
 obtain ⟨hb,hf⟩:=tgt_full j g
 have hp:=Jpos j
 have hl:=Lsplit j
 have ha:=a_balance j
 have hr:=Rsplit j
 have hz:=auxR j
 have hRL:3*L j≤R j:=by rw [hr];exact Nat.mul_le_mul_right (L j) (by omega)
 have htop:R j≤2*a j-1:=by omega
 have hfit:2*a j-1-R j<R j:=by omega
 have hrv:paddedReverse (E j+1) (2*a j-1)=10*paddedReverse (E j) (2*a j-1-R j)+1:=by
  have h:(2*a j-1)=(2*a j-1-R j)+10^(E j)*1:=by change 2*a j-1=(2*a j-1-R j)+R j*1;omega
  calc
   _=paddedReverse (E j+1) ((2*a j-1-R j)+10^(E j)*1):=congrArg (paddedReverse (E j+1)) h
   _=_:=by
    rw [reverse_blocks (E j) 1 (2*a j-1-R j) 1 hfit (by decide)]
    change 1+10*paddedReverse (E j) (2*a j-1-R j)=_
    omega
 have hPmod:P j g%10=0:=by
  rw [←Psplit,show E j+g=1+(E j+g-1) by unfold E;omega,Nat.pow_add,Nat.pow_one,Nat.mul_mod]
  simp
 have hn:num (tw j g)%10=z j%10:=by
  simp only [tw,num,Psplit,Nat.mul_zero,Nat.add_zero,Nat.add_mod,Nat.mul_mod,hPmod,Nat.zero_mul,Nat.mod_eq_of_lt (by decide : 0<10),Nat.add_zero,Nat.mod_mod]
 have hbmod:backwards (tw j g)%10=1:=by
  have hscale:10^(E j+1)%10=0:=by rw [Nat.pow_succ,Nat.mul_mod];simp
  simp only [tw,backwards,scale,Nat.mul_one,Nat.zero_add,hrv,Nat.add_mod,Nat.mul_mod,hscale,Nat.zero_mul,Nat.mul_zero,Nat.mod_self,Nat.mod_eq_of_lt (by decide : 0<10),Nat.mod_eq_of_lt (by decide : 1<10),Nat.add_zero,Nat.zero_add,Nat.mod_mod]
 intro h
 change reverse10 (num (tw j g))=num (tw j g) at h
 rw [actual_reverse _ hb hf] at h
 have hm:=congrArg (fun n:Nat=>n%10) h
 change backwards (tw j g)%10=num (tw j g)%10 at hm
 rw [hbmod,hn] at hm
 cases j with
 | zero => exact (show z 0%10≠1 by decide) hm.symm
 | succ j =>
   have hJ:J (j+1)=10*J j:=by simp [J,Nat.pow_succ,Nat.mul_comm]
   have hJp:=Jpos j
   have he:z (j+1)=10*(9*J j-1)+8:=by
    unfold z
    rw [hJ]
    have hh:=congrArg (fun n:Nat=>10*n) (Nat.sub_add_cancel (show 1≤9*J j by omega))
    simp only [Nat.mul_add,Nat.mul_one] at hh
    omega
   rw [he,Nat.add_mod,Nat.mul_mod] at hm
   simp at hm

#print axioms actual_birth
#print axioms source_factor
#print axioms target_factor
#print axioms canonical_source
#print axioms safe_src
#print axioms safe_tgt
#print axioms width_gain
end Fusion196.AsymmetricCarryRankBirth
