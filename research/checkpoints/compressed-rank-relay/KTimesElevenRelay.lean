import IndependentGapRankRelay

namespace Fusion196.KTimesElevenRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge (num width backwards Full Bounded actual_reverse full_single full_cons)
open Fusion196.IndependentGapRankRelay (reverse_factor)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P (j:Nat):Nat := 10^(j+2)
def Q (j:Nat):Nat := 10^(j+3)
def R (j g:Nat):Nat := 10^(j+3+g)
def K (j g:Nat):Nat := (R j g-1)*(Q j-1)
def N (j g:Nat):Nat := 11*(R j g-1)*(P j-1)
def A1 (j:Nat):Nat := 11*P j
def A2 (j:Nat):Nat := 11*P j+99
def A3 (j:Nat):Nat := 22*P j+88
def W1 (j g:Nat):Nat := (R j g-1)*A1 j
def W2 (j g:Nat):Nat := (R j g-1)*A2 j
def W3 (j g:Nat):Nat := (R j g-1)*A3 j

theorem Pge (j:Nat):100≤P j:=Nat.pow_le_pow_right (by decide : 0<10) (show 2≤j+2 by omega)
theorem Qeq (j:Nat):Q j=10*P j:=by simp [Q,P,Nat.pow_succ,Nat.mul_comm]
theorem Rge (j g:Nat):Q j≤R j g:=Nat.pow_le_pow_right (by decide : 0<10) (show j+3≤j+3+g by omega)
theorem Psplit (j:Nat):P j=100*10^j:=by unfold P; rw [Nat.pow_add];change 10^j*100=100*10^j;ac_rfl
theorem first (j g:Nat):step (K j g)=W1 j g:=by
  exact Fusion196.IndependentGapRankRelay.step_Kgap (j+1) g
theorem safeK (j g:Nat):¬Palindrome (K j g):=
  Fusion196.IndependentGapRankRelay.safe_Kgap (j+1) g
theorem safe1 (j g:Nat):¬Palindrome (W1 j g):=
  Fusion196.IndependentGapRankRelay.safe_Sgap (j+1) g

theorem revA1 (j:Nat): paddedReverse (j+4) (A1 j-1)=100*P j-99:=by
  have hp:=Pge j
  have he:A1 j-1= P j-1+10^(j+2)*10:=by unfold A1 P;omega
  rw [he,show j+4=j+2+2 by omega,
    reverse_blocks (j+2) 2 (P j-1) 10 (by change P j-1<P j;omega) (by decide),
    show paddedReverse 2 10=1 by decide +kernel]
  have he':paddedReverse (j+2) (P j-1)=P j-1:=reverse_nines _
  rw [he']
  omega

theorem revA2 (j:Nat):paddedReverse (j+4) (A2 j-1)=89*P j+11:=by
  have hp:=Pge j
  have he:A2 j-1=98+10^(j+2)*11:=by unfold A2 P;omega
  rw [he,reverse_blocks (j+2) 2 _ _ (by unfold P at hp;omega) (by decide),
    show paddedReverse 2 11=11 by decide +kernel]
  have h0:=reverse_high_zeros 2 j 98 (by decide)
  rw [show 2+j=j+2 by omega,show paddedReverse 2 98=89 by decide +kernel] at h0
  rw [h0,Psplit]
  omega

def U (j:Nat) := 11*(P j-1)
theorem revU (j:Nat):paddedReverse (j+4) (U j-1)=89*P j-99:=by
  have hp:=Pge j
  have he:U j-1=P j-12+10^(j+2)*10:=by change 11*(P j-1)-1=P j-12+P j*10;omega
  rw [he,reverse_blocks (j+2) 2 _ _ (by change P j-12<P j;omega) (by decide),
    show paddedReverse 2 10=1 by decide +kernel]
  have hc:=reverse_complement (j+2) 11 (by change 11<P j;omega)
  have h0:=reverse_high_zeros 2 j 11 (by decide)
  rw [show 2+j=j+2 by omega,show paddedReverse 2 11=11 by decide +kernel] at h0
  have hP:10^(j+2)-1-11=P j-12:=by unfold P;omega
  rw [hP,h0] at hc
  change paddedReverse (j+2) (P j-12)+10^j*11+1=P j at hc
  rw [Psplit] at hc ⊢
  omega

theorem generic_step (j g U W V:Nat) (hg:0<g)
    (hU:0<U) (hlo:10*P j≤U-1) (hhi:U-1<100*P j) (hUlt:U<R j g)
    (hr:paddedReverse (j+4) (U-1)=W)
    (hv:U+(100*P j-W)=V) :
    step ((R j g-1)*U)=(R j g-1)*V := by
  let e:=g-1
  have he:j+4+e=j+3+g:=by unfold e;omega
  have hp1:10^(j+4-1)=10*P j:=by unfold P;rw [show j+4-1=j+3 by omega,Nat.pow_succ];ac_rfl
  have hp2:10^(j+4)=100*P j:=by unfold P; rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
  have hh:=reverse_factor (j+4) e U (by omega) hU
    (by rw [he];exact hUlt) (by rw [hp1];exact hlo) (by rw [hp2];exact hhi)
  rw [hp2,hr,he] at hh
  change reverse10 ((R j g-1)*U)=(R j g-1)*(100*P j-W) at hh
  rw [step,hh,←Nat.mul_add,hv]

theorem separated_steps (j g:Nat) (hg:0<g):
    step (W1 j g)=W2 j g ∧ step (W2 j g)=W3 j g ∧ step (N j g)=W3 j g:=by
  have hp:=Pge j
  have hh:R j g≥100*P j:=by
    have he:10^(j+4)=100*P j:=by unfold P;rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
    rw [←he]
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have e1:=revA1 j
  have e2:=revA2 j
  have e3:=revU j
  refine ⟨generic_step j g _ _ _ hg (by unfold A1;omega) (by unfold A1;omega)
    (by unfold A1;omega) (by unfold A1;omega) e1 (by unfold A1 A2;omega), 
    generic_step j g _ _ _ hg (by unfold A2;omega) (by unfold A2;omega)
    (by unfold A2;omega) (by unfold A2;omega) e2 (by unfold A2 A3;omega),?_⟩
  have hN : N j g=(R j g-1)*U j:=by unfold N U;ac_rfl
  rw [hN]
  exact generic_step j g _ _ _ hg (by unfold U;omega) (by unfold U;omega)
    (by unfold U;omega) (by unfold U;omega) e3 (by unfold U A3;omega)

#print axioms separated_steps
end Fusion196.KTimesElevenRelay

namespace Fusion196.KTimesElevenRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge (num width backwards Full Bounded actual_reverse full_single full_cons)

theorem reverse_two (p q l h:Nat) (hq:0<q) (hl:l<10^p)
    (hhL:10^(q-1)≤h) (hhU:h<10^q) :
    reverse10 (l+10^p*h)=paddedReverse q h+10^q*paddedReverse p l := by
  let xs:List (Nat×Nat):=[(p,l),(q,h)]
  have hb:Bounded xs:=⟨hl,hhU,True.intro⟩
  have hf:Full xs:=full_cons _ _ _ hl (full_single _ _ hq hhL hhU)
  have he:=actual_reverse xs hb hf
  simpa [xs,Fusion196.CompressedRankBridge.num,Fusion196.CompressedRankBridge.backwards,
    Fusion196.CompressedRankBridge.scale] using he

theorem boundary_R1 (j:Nat):
    reverse10 (W1 j 0)=99*(R j 0-1) := by
  have hp:=Pge j
  have hR:R j 0=10*P j:=by simpa [R,Q] using Qeq j
  have h0:paddedReverse (j+2) 10=10^j:=by
    have he:=reverse_high_zeros 2 j 10 (by decide)
    rw [show 2+j=j+2 by omega,show paddedReverse 2 10=1 by decide +kernel,Nat.mul_one] at he
    exact he
  have hmid : paddedReverse (j+2) (P j-11)=P j-1-10^j := by
    have he:=reverse_complement (j+2) 10 (by change 10<P j;omega)
    change paddedReverse (j+2) (P j-1-10)+paddedReverse (j+2) 10+1=P j at he
    rw [show P j-1-10=P j-11 by omega,h0] at he
    omega
  have htop:paddedReverse (j+5) (110*P j-11)=990*P j-99 := by
    have he:110*P j-11=P j-11+10^(j+2)*109:=by change 110*P j-11=P j-11+P j*109;omega
    rw [he,show j+5=j+2+3 by omega,reverse_blocks (j+2) 3 _ _ (by change P j-11<P j;omega) (by decide),
     hmid,show paddedReverse 3 109=901 by decide +kernel,Psplit]
    simp only [show (10^3:Nat)=1000 by decide]
    have hx:0<(10:Nat)^j:=Nat.pow_pos (by decide)
    omega
  have hn:W1 j 0=0+10^(j+2)*(110*P j-11):=by
    change (R j 0-1)*(11*P j)=0+P j*(110*P j-11)
    rw [hR]
    rw [Nat.mul_sub_right_distrib,Nat.mul_sub_left_distrib]
    have he:10*P j*(11*P j)=P j*(110*P j):=by
      rw [show (110:Nat)=10*11 by decide];ac_rfl
    rw [he];omega
  rw [hn,reverse_two (j+2) (j+5) 0 (110*P j-11) (by omega)
    (Nat.pow_pos (by decide)) (by
      rw [show j+5-1=j+2+2 by omega,Nat.pow_add];change P j*100≤110*P j-11;omega)
    (by rw [show j+5=j+2+3 by omega,Nat.pow_add];change 110*P j-11<P j*1000;omega),
    reverse_zero,Nat.mul_zero,Nat.add_zero,htop,hR]
  omega

theorem boundary_second (j:Nat):step (W1 j 0)=W2 j 0 := by
  rw [step,boundary_R1]
  unfold W1 W2 A1 A2
  rw [Nat.mul_comm 99 (R j 0-1),←Nat.mul_add]

theorem boundary_W2_num (j:Nat):W2 j 0=P j-99+10^(j+2)*(110*P j+978) := by
  have hp:=Pge j
  have hR:R j 0=10*P j:=by simpa [R,Q] using Qeq j
  change (R j 0-1)*(11*P j+99)=P j-99+P j*(110*P j+978)
  rw [hR,Nat.mul_sub_right_distrib,Nat.mul_add,Nat.mul_add]
  have he:10*P j*(11*P j)=P j*(110*P j):=by rw [show (110:Nat)=10*11 by decide];ac_rfl
  rw [he,Nat.mul_add]
  have h99:10*P j*99=990*P j:=by rw [show (990:Nat)=10*99 by decide];ac_rfl
  rw [h99]
  omega

theorem boundary_N_num (j:Nat):N j 0=11+10^(j+2)*(110*P j-121) := by
  have hp:=Pge j
  have hR:R j 0=10*P j:=by simpa [R,Q] using Qeq j
  change 11*(R j 0-1)*(P j-1)=11+P j*(110*P j-121)
  rw [hR,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_right_distrib]
  have he : 11*(10*P j)*P j=P j*(110*P j):=by rw [show (110:Nat)=10*11 by decide];ac_rfl
  rw [he]
  have h110:11*(10*P j)=110*P j:=by rw [show (110:Nat)=11*10 by decide];ac_rfl
  rw [h110]
  have hm:=Nat.mul_le_mul_left (P j) (show 121≤110*P j by omega)
  omega

theorem R_highW2 (j:Nat):
    paddedReverse (j+5) (110*P j+978)=879*P j+11 := by
  cases j with
  | zero => decide +kernel
  | succ j =>
    have hp:P (j+1)≥1000 := by unfold P;exact Nat.pow_le_pow_right (by decide :0<10) (show 3≤j+1+2 by omega)
    have he:110*P (j+1)+978=978+10^(j+3)*110:=by change 110*P (j+1)+978=978+P (j+1)*110;omega
    rw [he,show j+1+5=j+3+3 by omega,reverse_blocks (j+3) 3 _ _ (by change 978<P (j+1);omega) (by decide),
      show paddedReverse 3 110=11 by decide +kernel]
    have hh:=reverse_high_zeros 3 j 978 (by decide)
    rw [show 3+j=j+3 by omega,show paddedReverse 3 978=879 by decide +kernel] at hh
    rw [hh,show P (j+1)=1000*10^j by unfold P; rw [show j+1+2=j+3 by omega,Nat.pow_add];change 10^j*1000=1000*10^j;ac_rfl]
    omega

theorem R_highN (j:Nat):
    paddedReverse (j+5) (110*P j-121)=979*P j-99 := by
  cases j with
  | zero => decide +kernel
  | succ j =>
    have hp:P (j+1)≥1000 := by unfold P;exact Nat.pow_le_pow_right (by decide :0<10) (show 3≤j+1+2 by omega)
    have he:110*P (j+1)-121=P (j+1)-121+10^(j+3)*109:=by
      change 110*P (j+1)-121=P (j+1)-121+P (j+1)*109;omega
    rw [he,show j+1+5=j+3+3 by omega,
      reverse_blocks (j+3) 3 _ _ (by change P (j+1)-121<P (j+1);omega) (by decide),
      show paddedReverse 3 109=901 by decide +kernel]
    have hc:=reverse_complement (j+3) 120 (by change 120<P (j+1);omega)
    have hh:=reverse_high_zeros 3 j 120 (by decide)
    rw [show 3+j=j+3 by omega,show paddedReverse 3 120=21 by decide +kernel] at hh
    change paddedReverse (j+3) (P (j+1)-1-120)+paddedReverse (j+3) 120+1=P (j+1) at hc
    rw [show P (j+1)-1-120=P (j+1)-121 by omega,hh] at hc
    rw [show P (j+1)=1000*10^j by unfold P; rw [show j+1+2=j+3 by omega,Nat.pow_add];change 10^j*1000=1000*10^j;ac_rfl] at hc ⊢
    omega

theorem boundary_reverseN (j:Nat):reverse10 (N j 0)=W2 j 0 := by
  have hp:=Pge j
  rw [boundary_N_num,reverse_two (j+2) (j+5) 11 (110*P j-121) (by omega)
    (by change 11<P j;omega) (by
      rw [show j+5-1=j+2+2 by omega,Nat.pow_add];change P j*100≤110*P j-121;omega)
    (by rw [show j+5=j+2+3 by omega,Nat.pow_add];change 110*P j-121<P j*1000;omega),
    R_highN,boundary_W2_num]
  have hh:=reverse_high_zeros 2 j 11 (by decide)
  rw [show 2+j=j+2 by omega,show paddedReverse 2 11=11 by decide +kernel] at hh
  rw [hh,show j+5=j+2+3 by omega,Nat.pow_add]
  simp only [show (10^3:Nat)=1000 by decide,Nat.mul_comm (10^j) 11]
  change 979*P j-99+P j*1000*(11*10^j)=P j-99+P j*(110*P j+978)
  rw [Nat.mul_add,Nat.mul_assoc]
  have hp':1000*(11*10^j)=110*P j:=by rw [Psplit];omega
  rw [hp']
  omega

theorem boundary_reverseW2 (j:Nat):reverse10 (W2 j 0)=N j 0 := by
  have hp:=Pge j
  rw [boundary_W2_num,reverse_two (j+2) (j+5) (P j-99) (110*P j+978) (by omega)
    (by change P j-99<P j;omega) (by
      rw [show j+5-1=j+2+2 by omega,Nat.pow_add];change P j*100≤110*P j+978;omega)
    (by rw [show j+5=j+2+3 by omega,Nat.pow_add];change 110*P j+978<P j*1000;omega),
    R_highW2,boundary_N_num]
  have hc:=reverse_complement (j+2) 98 (by change 98<P j;omega)
  have hh:=reverse_high_zeros 2 j 98 (by decide)
  rw [show 2+j=j+2 by omega,show paddedReverse 2 98=89 by decide +kernel] at hh
  change paddedReverse (j+2) (P j-1-98)+paddedReverse (j+2) 98+1=P j at hc
  rw [show P j-1-98=P j-99 by omega,hh] at hc
  have hlow:paddedReverse (j+2) (P j-99)=11*10^j-1:=by
    have hx:0<(10:Nat)^j:=Nat.pow_pos (by decide)
    rw [Psplit] at hc ⊢
    omega
  rw [hlow,show j+5=j+2+3 by omega,Nat.pow_add]
  change 879*P j+11+P j*1000*(11*10^j-1)=11+P j*(110*P j-121)
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_left_distrib]
  have hp':110*P j=1000*(11*10^j):=by rw [Psplit];omega
  rw [Nat.mul_assoc,hp']
  have hx:0<(10:Nat)^j:=Nat.pow_pos (by decide)
  have hm:=Nat.mul_le_mul_left (P j) (show 1000≤1000*(11*10^j) by omega)
  omega

theorem boundary_final (j:Nat):step (N j 0)=step (W2 j 0):=by
  rw [step,step,boundary_reverseN,boundary_reverseW2,Nat.add_comm]

theorem relay (j g:Nat):step (N j g)=step (step (step (K j g))) := by
  rw [first]
  cases g with
  | zero => rw [boundary_second,boundary_final]
  | succ g =>
    have hs:=separated_steps j (g+1) (by omega)
    rw [hs.1,hs.2.1,hs.2.2]

#print axioms relay
end Fusion196.KTimesElevenRelay

namespace Fusion196.KTimesElevenRelay
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge (num width backwards Full Bounded actual_reverse full_single full_cons)
open Fusion196.IndependentGapRankRelay (reverse_factor)

theorem reversePair (j g:Nat):
    reverse10 (N j g)=W2 j g ∧ reverse10 (W2 j g)=N j g := by
  cases g with
  | zero => exact ⟨boundary_reverseN j,boundary_reverseW2 j⟩
  | succ g =>
    have hp:=Pge j
    have hR:R j (g+1)≥100*P j:=by
      have he:10^(j+4)=100*P j:=by unfold P;rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
      rw [←he]
      exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
    have hN:N j (g+1)=(R j (g+1)-1)*U j:=by unfold N U;ac_rfl
    have ha : 10^(j+4+g)=R j (g+1):=by unfold R;rw [show j+4+g=j+3+(g+1) by omega]
    have hmin : 10^(j+4-1)=10*P j:=by unfold P;rw [show j+4-1=j+3 by omega,Nat.pow_succ];ac_rfl
    have hmax : 10^(j+4)=100*P j:=by unfold P;rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
    have hn:=reverse_factor (j+4) g (U j) (by omega) (by unfold U;omega)
      (by rw [ha];unfold U;omega)
      (by rw [hmin];unfold U;omega)
      (by rw [hmax];unfold U;omega)
    rw [ha,hmax,revU,show 100*P j-(89*P j-99)=A2 j by unfold A2;omega] at hn
    have hw:=reverse_factor (j+4) g (A2 j) (by omega) (by unfold A2;omega)
      (by rw [ha];unfold A2;omega)
      (by rw [hmin];unfold A2;omega)
      (by rw [hmax];unfold A2;omega)
    rw [ha,hmax,revA2,show 100*P j-(89*P j+11)=U j by unfold U;omega] at hw
    rw [hN]
    exact ⟨hn,hw⟩

theorem safePair (j g:Nat): ¬Palindrome (N j g) ∧ ¬Palindrome (W2 j g) := by
  have hp:=Pge j
  have hR:=Rge j g
  have hQ:=Qeq j
  have hN:N j g=(R j g-1)*U j:=by unfold N U;ac_rfl
  have he:N j g≠W2 j g:=by
    rw [hN,W2]
    intro h
    have h1:=Nat.eq_of_mul_eq_mul_left (show 0<R j g-1 by omega) h
    unfold U A2 at h1
    omega
  refine ⟨?_,?_⟩
  · intro h
    unfold Palindrome at h
    rw [(reversePair j g).1] at h
    exact he h.symm
  · intro h
    unfold Palindrome at h
    rw [(reversePair j g).2] at h
    exact he h

def kw (j g:Nat) : List (Nat×Nat) := [(j+3+g,R j g-(Q j-1)),(j+3,Q j-2)]
def nw (j g:Nat) : List (Nat×Nat) := [(j+3+g,R j g-U j),(j+4,U j-1)]
def nbw (j:Nat) : List (Nat×Nat) := [(j+2,11),(j+5,110*P j-121)]

theorem kw_full (j g:Nat):Full (kw j g) := by
  have hp:=Pge j
  have hq:=Qeq j
  have hr:=Rge j g
  have hlo:10^(j+3-1)≤Q j-2 := by rw [show j+3-1=j+2 by omega];change P j≤Q j-2;omega
  have hhi:Q j-2<10^(j+3):=by change Q j-2<Q j;omega
  exact full_cons _ _ _ (by change R j g-(Q j-1)<R j g;omega) (full_single _ _ (by omega) hlo hhi)
theorem kw_num (j g:Nat):num (kw j g)=K j g:=by
  have hp:=Pge j
  have hq:=Qeq j
  have hr:=Rge j g
  have he:R j g-(Q j-1)+(Q j-1)=R j g:=Nat.sub_add_cancel (by omega)
  have hf:=congrArg (fun z:Nat=>R j g*z) (show Q j-2+1=Q j-1 by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hf
  have hff:=congrArg (fun z:Nat=>z*(Q j-1)) (show R j g-1+1=R j g by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hff
  change R j g-(Q j-1)+R j g*(Q j-2)=(R j g-1)*(Q j-1)
  omega

theorem nw_full (j g:Nat) (hg:0<g):Full (nw j g):=by
  have hp:=Pge j
  have hr:R j g≥100*P j:=by
    have he:10^(j+4)=100*P j:=by unfold P;rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
    rw [←he]
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have hu:0<U j:=by unfold U;omega
  have hlo:10^(j+4-1)≤U j-1:=by
    rw [show j+4-1=j+3 by omega]
    change Q j≤U j-1
    have hq:=Qeq j;unfold U;omega
  have hhi:U j-1<10^(j+4):=by
    rw [show j+4=j+2+2 by omega,Nat.pow_add]
    change U j-1<P j*100
    unfold U;omega
  exact full_cons _ _ _ (by change R j g-U j<R j g;omega)
    (full_single _ _ (by omega) hlo hhi)
theorem nw_num (j g:Nat) (hg:0<g):num (nw j g)=N j g:=by
  have hp:=Pge j
  have hr:R j g≥100*P j:=by
    have he:10^(j+4)=100*P j:=by unfold P;rw [show j+4=j+2+2 by omega,Nat.pow_add];ac_rfl
    rw [←he]
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have hu:0<U j:=by unfold U;omega
  have huR:U j<R j g:=by unfold U;omega
  have hN:N j g=(R j g-1)*U j:=by unfold N U;ac_rfl
  have he:R j g-U j+U j=R j g:=Nat.sub_add_cancel (by omega)
  have hf:=congrArg (fun z:Nat=>R j g*z) (show U j-1+1=U j by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hf
  have hff:=congrArg (fun z:Nat=>z*U j) (show R j g-1+1=R j g by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hff
  rw [hN]
  change R j g-U j+R j g*(U j-1)=(R j g-1)*U j
  omega
theorem nbw_full (j:Nat):Full (nbw j):=by
  have hp:=Pge j
  apply full_cons _ _ _ (by change 11<P j;omega)
  apply full_single _ _ (by omega)
  · rw [show j+5-1=j+2+2 by omega,Nat.pow_add]
    change P j*100≤110*P j-121
    omega
  · rw [show j+5=j+2+3 by omega,Nat.pow_add]
    change 110*P j-121<P j*1000
    omega
theorem nbw_num (j:Nat):num (nbw j)=N j 0:=by
  rw [boundary_N_num]
  simp [nbw,Fusion196.CompressedRankBridge.num]

theorem widthBounds (j g:Nat):
    10^(2*j+5+g)≤K j g ∧ K j g<10^(2*j+6+g) ∧
    10^(2*j+6+g)≤N j g ∧ N j g<10^(2*j+7+g) := by
  have hk:=kw_full j g
  unfold Full at hk
  rw [kw_num] at hk
  have hwk:width (kw j g)=2*j+6+g:=by simp [kw,Fusion196.CompressedRankBridge.width];omega
  rw [hwk,show 2*j+6+g-1=2*j+5+g by omega] at hk
  refine ⟨hk.2.1,hk.2.2,?_⟩
  cases g with
  | zero =>
    have hn:=nbw_full j
    unfold Full at hn
    rw [nbw_num] at hn
    have hw:width (nbw j)=2*j+7:=by simp [nbw,Fusion196.CompressedRankBridge.width];omega
    rw [hw,show 2*j+7-1=2*j+6 by omega] at hn
    simpa using hn.2
  | succ g =>
    have hn:=nw_full j (g+1) (by omega)
    unfold Full at hn
    rw [nw_num j (g+1) (by omega)] at hn
    have hw:width (nw j (g+1))=2*j+7+(g+1):=by simp [nw,Fusion196.CompressedRankBridge.width];omega
    rw [hw,show 2*j+7+(g+1)-1=2*j+6+(g+1) by omega] at hn
    exact hn.2

theorem actual_width_edge (j g:Nat):
    (¬Palindrome (K j g)) ∧ (¬Palindrome (W1 j g)) ∧ (¬Palindrome (W2 j g)) ∧
    (¬Palindrome (N j g)) ∧ step (N j g)=step (step (step (K j g))) ∧
    10^(2*j+5+g)≤K j g ∧ K j g<10^(2*j+6+g) ∧
    10^(2*j+6+g)≤N j g ∧ N j g<10^(2*j+7+g):=
    ⟨safeK j g,safe1 j g,(safePair j g).2,(safePair j g).1,relay j g,widthBounds j g⟩

#print axioms reversePair
#print axioms widthBounds
#print axioms actual_width_edge
end Fusion196.KTimesElevenRelay
