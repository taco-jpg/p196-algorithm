import IndependentGapRankRelay
import CompressedRankBridge
import ReverseMaskPalRelay

namespace Fusion196.TripleFactorInjection
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def U (r:Nat) := 10^(r+1)
def L (r:Nat) := 10^(r+2)
def K (r:Nat) := 10^(r+3)
def Z (g:Nat) := 10^g
def Y (g:Nat) := 10^(g+1)
def T (r g:Nat) := 10^(r+g+3)
def H (r g:Nat) := r+g+3
def V (r g:Nat) := L r*Z g
def Q (r g:Nat) := ((T r g)^2-1)*(T r g-1)^2

theorem Uge (r:Nat):10≤U r:=Nat.pow_le_pow_right (show 0<(10:Nat) from by decide) (show 1≤r+1 from by omega)
theorem L_eq (r:Nat):L r=10*U r:=by simp [L,U,Nat.pow_succ,Nat.mul_comm]
theorem K_eq (r:Nat):K r=100*U r:=by
  unfold K U
  rw [show r+3=(r+1)+2 by omega,Nat.pow_add]
  simp [Nat.mul_comm]
theorem Y_eq (g:Nat):Y g=10*Z g:=by simp [Y,Z,Nat.pow_succ,Nat.mul_comm]
theorem T_K (r g:Nat):T r g=K r*Z g:=by
  unfold T K Z
  rw [←Nat.pow_add,show r+3+g=r+g+3 by omega]
theorem T_L (r g:Nat):T r g=L r*Y g:=by
  unfold T L Y
  rw [←Nat.pow_add,show r+2+(g+1)=r+g+3 by omega]
theorem T_V (r g:Nat):T r g=10*V r g:=by
  rw [T_L,Y_eq]
  unfold V
  ac_rfl
theorem V_ge (r g:Nat):L r≤V r g:=by
  unfold V
  have h:1≤Z g:=Nat.pow_pos (by decide)
  simpa using Nat.mul_le_mul_left (L r) h
theorem V_pos (r g:Nat):0<V r g:=by unfold V L Z;exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
theorem T_pos (r g:Nat):0<T r g:=Nat.pow_pos (by decide)
theorem T_ge (r g:Nat):100*U r≤T r g:=by rw [T_V];have h:=V_ge r g;rw [L_eq] at h;omega

def w0 (r g:Nat):List Block :=
 [(H r g,T r g-5*U r),(H r g,L r-1),(H r g,0),(H r g,T r g-L r),(r+2,5*U r-1)]
def w1 (r g:Nat):List Block :=
 [(H r g,T r g-(5*U r+6)),(H r g,L r),(H r g,0),(H r g,T r g-(L r+1)),(r+2,5*U r+5)]
def w2 (r g:Nat):List Block :=
 [(H r g,9*V r g-(L r+1)),(H r g,2*L r),(H r g,V r g),(H r g,T r g-(2*L r+1)),(r+3,L r)]

private theorem bound0 (r g:Nat):Bounded (w0 r g):=by
  have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r
  change T r g-5*U r<T r g ∧ L r-1<T r g ∧ 0<T r g ∧ T r g-L r<T r g ∧ 5*U r-1<L r ∧ True
  refine ⟨?_,?_,?_,?_,?_,trivial⟩ <;> omega
private theorem bound1 (r g:Nat):Bounded (w1 r g):=by
  have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r
  change T r g-(5*U r+6)<T r g ∧ L r<T r g ∧ 0<T r g ∧ T r g-(L r+1)<T r g ∧ 5*U r+5<L r ∧ True
  refine ⟨?_,?_,?_,?_,?_,trivial⟩ <;> omega
private theorem bound2 (r g:Nat):Bounded (w2 r g):=by
  have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r;have hk:=K_eq r;have hv:=V_pos r g;have htV:=T_V r g
  change 9*V r g-(L r+1)<T r g ∧ 2*L r<T r g ∧ V r g<T r g ∧ T r g-(2*L r+1)<T r g ∧ L r<K r ∧ True
  refine ⟨?_,?_,?_,?_,?_,trivial⟩ <;> omega
private theorem full0 (r g:Nat):Full (w0 r g):=by
  have h:=bound0 r g;have hu:=Uge r;have hl:=L_eq r
  unfold w0 at h ⊢
  refine full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1 (full_cons _ _ _ h.2.2.2.1 ?_)))
  apply full_single _ _ (by omega) _ h.2.2.2.2.1
  change U r≤5*U r-1
  omega
private theorem full1 (r g:Nat):Full (w1 r g):=by
  have h:=bound1 r g;have hu:=Uge r;have hl:=L_eq r
  unfold w1 at h ⊢
  refine full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1 (full_cons _ _ _ h.2.2.2.1 ?_)))
  apply full_single _ _ (by omega) _ h.2.2.2.2.1
  change U r≤5*U r+5
  omega
private theorem full2 (r g:Nat):Full (w2 r g):=by
  have h:=bound2 r g
  unfold w2 at h ⊢
  refine full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1 (full_cons _ _ _ h.2.2.2.1 ?_)))
  exact full_single _ _ (by omega) (by change L r≤L r;omega) h.2.2.2.2.1

def ev (T a b c d e:Nat):Nat := a+T*b+T^2*c+T^3*d+T^4*e
theorem eval (h p a b c d e:Nat) :
 num [(h,a),(h,b),(h,c),(h,d),(p,e)] = ev (10^h) a b c d e := by
 simp only [num,ev,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
 ac_rfl

theorem rev_eval (h p a b c d e:Nat) :
 backwards [(h,a),(h,b),(h,c),(h,d),(p,e)] =
 paddedReverse p e + 10^p*paddedReverse h d +
  10^p*(10^h)*paddedReverse h c + 10^p*(10^h)^2*paddedReverse h b +
  10^p*(10^h)^3*paddedReverse h a :=by
 simp only [backwards,scale,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
 ac_rfl

theorem add5 (T a b c d e f g h i j A B C D E:Nat)
 (h0:a+f=A+T) (h1:b+g+1=B) (h2:c+h=C)
 (h3:d+i=D+T) (h4:e+j+1=E) :
 ev T a b c d e+ev T f g h i j=ev T A B C D E:=by
 unfold ev
 calc
 _=(a+f)+T*(b+g)+T^2*(c+h)+T^3*(d+i)+T^4*(e+j):=by simp only [Nat.mul_add];ac_rfl
 _=A+T*(b+g+1)+T^2*(c+h)+T^3*D+T^4*(e+j+1):=by
   rw [h0,h3]
   simp only [Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
 _=_:=by rw [h1,h2,h4]

-- Two small padded-reversal facts for the p=s-1 cap.
theorem rev_5U_lo (r:Nat):
 paddedReverse (r+2) (5*U r-1)=L r-6:=by
 have he:5*U r-1=L r-1-5*U r:=by rw [L_eq];have h:=Uge r;omega
 have hc:=reverse_complement (r+2) (5*U r) (by change 5*U r<L r;rw [L_eq];have h:=Uge r;omega)
 change paddedReverse (r+2) (L r-1-5*U r)+paddedReverse (r+2) (5*U r)+1=L r at hc
 have hr:paddedReverse (r+2) (5*U r)=5:=by
   rw [show r+2=(r+1)+1 by omega,show 5*U r=10^(r+1)*5 by unfold U;ac_rfl,
     reverse_low_zeros (r+1) 1 5 (by decide)]
   decide +kernel
 rw [←he,hr] at hc
 omega

theorem rev_5U_hi (r:Nat):
 paddedReverse (r+2) (5*U r+5)=5*U r+5:=by
 rw [show r+2=(r+1)+1 by omega,show 5*U r+5=5+10^(r+1)*5 by unfold U;ac_rfl,
   reverse_blocks (r+1) 1 5 5 (Nat.lt_of_lt_of_le (by decide :5<10) (Uge r)) (by decide)]
 have h:=reverse_high_zeros 1 r 5 (by decide)
 rw [show 1+r=r+1 by omega,show paddedReverse 1 5=5 by decide +kernel] at h
 rw [h,show paddedReverse 1 5=5 by decide +kernel]
 rw [show (10:Nat)^(r+1)=10^r*10 from Nat.pow_succ _ _]
 simp [Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]



theorem rev_pad_L (r g v:Nat) (hv:v<L r):
 paddedReverse (H r g) v=Y g*paddedReverse (r+2) v:=by
 rw [show H r g=(r+2)+(g+1) by unfold H;omega,reverse_high_zeros (r+2) (g+1) v hv]
 rfl

theorem rev_pad_K (r g v:Nat) (hv:v<K r):
 paddedReverse (H r g) v=Z g*paddedReverse (r+3) v:=by
 rw [show H r g=(r+3)+g by unfold H;omega,reverse_high_zeros (r+3) g v hv]
 rfl

theorem rev_compl (r g a:Nat) (ha:0<a) (haU:a≤T r g):
 paddedReverse (H r g) (T r g-a)=T r g-1-paddedReverse (H r g) (a-1):=by
 have he:=reverse_complement (H r g) (a-1) (by change a-1<T r g;omega)
 change paddedReverse (H r g) (T r g-1-(a-1))+paddedReverse (H r g) (a-1)+1=T r g at he
 rw [show T r g-1-(a-1)=T r g-a by omega] at he
 omega

theorem rev_Lnines (r:Nat):paddedReverse (r+2) (L r-1)=L r-1:=reverse_nines _
theorem rev_L_power (r:Nat):paddedReverse (r+3) (L r)=1:=by
 rw [show r+3=(r+2)+1 by omega,show L r=10^(r+2)*1 by simp [L],reverse_low_zeros (r+2) 1 1 (by decide)]
 decide +kernel
theorem rev_2L_power (r:Nat):paddedReverse (r+3) (2*L r)=2:=by
 rw [show r+3=(r+2)+1 by omega,show 2*L r=10^(r+2)*2 by unfold L;ac_rfl,reverse_low_zeros (r+2) 1 2 (by decide)]
 decide +kernel

theorem rev_V (r g:Nat):paddedReverse (H r g) (V r g)=1:=by
 have he:V r g=10^(r+g+2):=by unfold V L Z;rw [←Nat.pow_add,show r+2+g=r+g+2 by omega]
 rw [he,show H r g=(r+g+2)+1 by unfold H;omega,show (10:Nat)^(r+g+2)=10^(r+g+2)*1 by simp,reverse_low_zeros (r+g+2) 1 1 (by decide)]
 decide +kernel

theorem rev_V_add_L (r g:Nat):paddedReverse (H r g) (V r g+L r)=1+Z g:=by
 have he:V r g+L r=L r*(Z g+1):=by simp [V,Nat.mul_add]
 rw [he,show H r g=(r+2)+(g+1) by unfold H;omega,show L r*(Z g+1)=10^(r+2)*(Z g+1) by rfl,reverse_low_zeros (r+2) (g+1) _ (by change Z g+1<Y g;rw [Y_eq];have hh:0<Z g:=Nat.pow_pos (by decide);omega)]
 cases g with
 | zero => rfl
 | succ g =>
   unfold Z
   rw [show g+1+1=1+(g+1) by omega,show (10:Nat)^(g+1)+1=1+10^1*10^g by rw [Nat.pow_succ];simp [Nat.mul_comm,Nat.add_comm],
     reverse_blocks 1 (g+1) 1 (10^g) (by decide) (by rw [Nat.pow_succ];have h:0<(10:Nat)^g:=Nat.pow_pos (by decide);omega)]
   have h:=reverse_high_zeros 1 g 1 (by decide)
   have hg:paddedReverse (g+1) (10^g)=1:=by
     rw [show (10:Nat)^g=10^g*1 by simp,reverse_low_zeros g 1 1 (by decide)]
     decide +kernel
   rw [hg,reverse_one]
   simp [Nat.mul_comm,Nat.add_comm]

-- Exact reversed base-T words, not inferred from a scaled orbit.
theorem back0 (r g:Nat):
 backwards (w0 r g)=ev (T r g) (T r g-6) 0 0 (T r g-1) 5:=by
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r;have hT:=T_L r g
 have hY:0<Y g:=Nat.pow_pos (by decide)
 have hA:=rev_compl r g (5*U r) (by omega) (by omega)
 rw [rev_pad_L r g (5*U r-1) (by omega),rev_5U_lo] at hA
 have hAl:paddedReverse (H r g) (T r g-5*U r)=6*Y g-1:=by
  rw [hA]
  have he:Y g*(L r-6)=T r g-6*Y g:=by rw [Nat.mul_sub_left_distrib,Nat.mul_comm (Y g) (L r),←hT,Nat.mul_comm (Y g) 6]
  rw [he]
  have h6:6*Y g≤T r g:=by rw [hT];exact Nat.mul_le_mul_right _ (by omega)
  omega
 have hB:=rev_compl r g (L r) (by omega) (by omega)
 rw [rev_pad_L r g (L r-1) (by omega),rev_Lnines] at hB
 have hBl:paddedReverse (H r g) (T r g-L r)=Y g-1:=by
  rw [hB,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm (Y g),←hT];omega
 have hC:paddedReverse (H r g) (L r-1)=T r g-Y g:=by
  rw [rev_pad_L r g _ (by omega),rev_Lnines,Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm (Y g),←hT]
 rw [w0,rev_eval,rev_5U_lo,hBl,reverse_zero,hC,hAl]
 change L r-6+L r*(Y g-1)+L r*T r g*0+L r*(T r g)^2*(T r g-Y g)+L r*(T r g)^3*(6*Y g-1)=_
 rw [Nat.mul_zero,Nat.add_zero]
 have hL1:L r*(Y g-1)+L r=T r g:=by
  calc
   _=L r*(Y g-1+1):=by simp [Nat.mul_add]
   _=L r*Y g:=by rw [Nat.sub_add_cancel (show 1≤Y g by omega)]
   _=T r g:=hT.symm
 have hy:Y g≤T r g:=by
   rw [hT]
   have h:=Nat.mul_le_mul_right (Y g) (show 1≤L r by omega)
   simpa using h
 have hL2:L r*(T r g-Y g)+T r g=L r*T r g:=by
  calc
   _=L r*(T r g-Y g)+L r*Y g:=by rw [←hT]
   _=L r*(T r g-Y g+Y g):=by rw [Nat.mul_add]
   _=L r*T r g:=by rw [Nat.sub_add_cancel hy]
 have hL3:L r*(6*Y g-1)+L r=6*T r g:=by
  calc
   _=L r*(6*Y g-1+1):=by simp [Nat.mul_add]
   _=L r*(6*Y g):=by rw [Nat.sub_add_cancel (show 1≤6*Y g by omega)]
   _=6*T r g:=by rw [hT];ac_rfl
 have hP2:=congrArg (fun z:Nat=>(T r g)^2*z) hL2
 simp only [Nat.mul_add] at hP2
 have hP3:=congrArg (fun z:Nat=>(T r g)^3*z) hL3
 simp only [Nat.mul_add] at hP3
 have hpow3:(T r g)^2*T r g=(T r g)^3:=by rw [←Nat.pow_succ]
 have hpow4:(T r g)^3*T r g=(T r g)^4:=by rw [←Nat.pow_succ]
 rw [hpow3] at hP2
 have h1:(T r g)^2*(L r*T r g)=L r*(T r g)^3:=by rw [←hpow3];ac_rfl
 have h2:(T r g)^3*(6*T r g)=6*(T r g)^4:=by rw [←hpow4];ac_rfl
 rw [h1] at hP2
 rw [h2] at hP3
 have h3:(T r g)^3*(T r g-1)+(T r g)^3=(T r g)^4:=by
   calc
    _=(T r g)^3*(T r g-1+1):=by simp [Nat.mul_add]
    _=(T r g)^3*T r g:=by rw [Nat.sub_add_cancel (show 1≤T r g by omega)]
    _=T r g^4:=hpow4
 unfold ev
 rw [Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
 have ha:L r*T r g^2*(T r g-Y g)=T r g^2*(L r*(T r g-Y g)):=by ac_rfl
 have hb:L r*T r g^3*(6*Y g-1)=T r g^3*(L r*(6*Y g-1)):=by ac_rfl
 rw [ha,hb]
 rw [Nat.mul_comm ((T r g)^3) (L r)] at hP3
 omega


theorem back1 (r g:Nat):
 backwards (w1 r g)=ev (T r g) (9*V r g-(5*U r-5)) (L r-1) (V r g) (T r g-L r) (5*U r-6):=by
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r;have hT:=T_L r g;have hV:=T_V r g
 have hY:0<Y g:=Nat.pow_pos (by decide)
 have hv:=V_ge r g;have hz:0<Z g:=Nat.pow_pos (by decide)
 have hA:=rev_compl r g (5*U r+6) (by omega) (by omega)
 rw [show 5*U r+6-1=5*U r+5 by omega,rev_pad_L r g (5*U r+5) (by omega),rev_5U_hi] at hA
 have hAl:paddedReverse (H r g) (T r g-(5*U r+6))=(5*U r-5)*Y g-1:=by
  rw [hA]
  have he:(5*U r+5)+(5*U r-5)=L r:=by omega
  have hh:=congrArg (fun z:Nat=>Y g*z) he
  simp only [Nat.mul_add] at hh
  rw [Nat.mul_comm (Y g) (L r),←hT,Nat.mul_comm (Y g) (5*U r-5)] at hh
  have hh':Y g*(5*U r+5)+(5*U r-5)*Y g=T r g:=by rw [Nat.mul_add];exact hh
  calc
   _=T r g-Y g*(5*U r+5)-1:=by rw [Nat.sub_sub,Nat.sub_sub,Nat.add_comm 1]
   _=(5*U r-5)*Y g-1:=by rw [←hh',Nat.add_sub_cancel_left]
 have hc:paddedReverse (H r g) (L r)=Z g:=by
  rw [rev_pad_K r g _ (by have hk:=K_eq r;omega),rev_L_power,Nat.mul_one]
 have hb:=rev_compl r g (L r+1) (by omega) (by omega)
 rw [Nat.add_sub_cancel,hc] at hb
 rw [w1,rev_eval,rev_5U_hi,hb,reverse_zero,hc,hAl]
 change 5*U r+5+L r*(T r g-1-Z g)+L r*T r g*0+L r*T r g^2*Z g+L r*T r g^3*((5*U r-5)*Y g-1)=_
 rw [Nat.mul_zero,Nat.add_zero]
 have hZle:1+Z g≤T r g:=by
   rw [hV]
   have hvz:Z g≤V r g:=by unfold V;have h:=Nat.mul_le_mul_right (Z g) (show 1≤L r by omega);simpa using h
   omega
 have hlin:L r*(T r g-1-Z g)+L r+V r g=L r*T r g:=by
   unfold V
   calc
    _=L r*((T r g-1-Z g)+1+Z g):=by simp [Nat.mul_add]
    _=L r*T r g:=by congr 1;omega
 have hlin2:(L r-1)*T r g+T r g=L r*T r g:=by
   calc
    _=(L r-1+1)*T r g:=by rw [Nat.add_mul,Nat.one_mul]
    _=_:=by rw [Nat.sub_add_cancel (show 1≤L r by omega)]
 have h0:5*U r+5+L r*(T r g-1-Z g)=(9*V r g-(5*U r-5))+T r g*(L r-1):=by
   rw [Nat.mul_comm (T r g) (L r-1)]
   omega
 have h1:L r*T r g^2*Z g=T r g^2*V r g:=by unfold V;ac_rfl
 have hlin3:L r*((5*U r-5)*Y g-1)+L r=(5*U r-5)*T r g:=by
   have hp:1≤(5*U r-5)*Y g:=by
     exact Nat.mul_pos (by omega) hY
   calc
    _=L r*((5*U r-5)*Y g-1+1):=by simp [Nat.mul_add]
    _=L r*((5*U r-5)*Y g):=by rw [Nat.sub_add_cancel hp]
    _=_:=by rw [hT];ac_rfl
 have hlin4:=congrArg (fun z:Nat=>T r g^3*z) hlin3
 simp only [Nat.mul_add] at hlin4
 have hpow:T r g^3*T r g=T r g^4:=by rw [←Nat.pow_succ]
 have h4:T r g^3*((5*U r-5)*T r g)=(5*U r-5)*T r g^4:=by rw [←hpow];ac_rfl
 rw [h4] at hlin4
 have h5:T r g^3*(T r g-L r)+T r g^3*L r=T r g^4:=by
   rw [←Nat.mul_add,Nat.sub_add_cancel (show L r≤T r g by omega),hpow]
 have h6:(5*U r-6)*T r g^4+T r g^4=(5*U r-5)*T r g^4:=by
   calc _=(5*U r-6+1)*T r g^4:=by rw [Nat.add_mul,Nat.one_mul]
        _=_:=by congr 1;omega
 have h7:L r*T r g^3*((5*U r-5)*Y g-1)=T r g^3*(L r*((5*U r-5)*Y g-1)):=by ac_rfl
 rw [h0,h1,h7]
 unfold ev
 rw [Nat.mul_comm (T r g^4) (5*U r-6)]
 omega

theorem first (r g:Nat):step (num (w0 r g))=num (w1 r g):=by
 rw [step,actual_reverse _ (bound0 r g) (full0 r g),back0,w0,w1,eval,eval]
 change ev (T r g) _ _ _ _ _+_ =ev (T r g) _ _ _ _ _
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r
 apply add5 <;> omega

theorem second (r g:Nat):step (num (w1 r g))=num (w2 r g):=by
 rw [step,actual_reverse _ (bound1 r g) (full1 r g),back1,w1,w2,eval,eval]
 change ev (T r g) _ _ _ _ _+_ =ev (T r g) _ _ _ _ _
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r;have hv:=V_ge r g;have hT:=T_V r g
 apply add5 <;> omega

theorem q_balance (r g:Nat):Q r g+2*T r g^3+1=T r g^4+2*T r g:=by
 have ht:1≤T r g:=T_pos r g
 let X:=T r g
 have h1:X-1+1=X:=Nat.sub_add_cancel ht
 have h2:=congrArg (fun z:Nat=>z*(X-1)) h1
 have h3:=congrArg (fun z:Nat=>z*X) h1
 simp only [Nat.add_mul,Nat.one_mul] at h2 h3
 have h4:(X-1)^2+2*X=X^2+1:=by
   rw [show (X-1)^2=(X-1)*(X-1) by simp [Nat.pow_succ],show X^2=X*X by simp [Nat.pow_succ]]
   have hcomm:X*(X-1)=(X-1)*X:=Nat.mul_comm _ _
   rw [hcomm] at h2
   omega
 have h5:=congrArg (fun z:Nat=>X^2*z) h4
 simp only [Nat.mul_add,Nat.mul_one] at h5
 have hp3:X^2*(2*X)=2*X^3:=by rw [show X^3=X^2*X by rfl];ac_rfl
 have hp4:X^2*X^2=X^4:=by rw [←Nat.pow_add]
 rw [hp3,hp4] at h5
 have h6:=congrArg (fun z:Nat=>z*(X-1)^2) (Nat.sub_add_cancel (show 1≤X^2 from Nat.pow_pos (show 0<X from ht)))
 simp only [Nat.add_mul,Nat.one_mul] at h6
 change (X^2-1)*(X-1)^2+2*X^3+1=X^4+2*X
 omega



theorem ev_anti_balance (T a B:Nat) (ha:0<a) (hb:a+B≤T) :
 ev T (T-a) (a+B-1) 0 (T-(a+B)) (a-1) +(a+B)*T^3+a=
 a*T^4+(a+B)*T :=by
 have h1:T-a+a=T:=Nat.sub_add_cancel (by omega)
 have h2:(a+B-1)*T+T=(a+B)*T:=by
  calc _=(a+B-1+1)*T:=by rw [Nat.add_mul,Nat.one_mul]
       _=_:=by rw [Nat.sub_add_cancel (show 1≤a+B by omega)]
 have h3:(T-(a+B))*T^3+(a+B)*T^3=T^4:=by
  calc _=(T-(a+B)+(a+B))*T^3:=by simp [Nat.add_mul,Nat.add_assoc]
       _=T*T^3:=by rw [Nat.sub_add_cancel hb]
       _=_:=by rw [Nat.mul_comm T,←Nat.pow_succ]
 have h4:(a-1)*T^4+T^4=a*T^4:=by
  calc _=(a-1+1)*T^4:=by rw [Nat.add_mul,Nat.one_mul]
       _=_:=by rw [Nat.sub_add_cancel (show 1≤a by omega)]
 unfold ev
 simp only [Nat.mul_zero,Nat.add_zero]
 rw [Nat.mul_comm T (a+B-1),Nat.mul_comm (T^3) (T-(a+B)),Nat.mul_comm (T^4) (a-1)]
 omega

theorem q_scale_balance (r g c:Nat):
 c*Q r g+ (2*c)*T r g^3+c=c*T r g^4+(2*c)*T r g:=by
 have h:=congrArg (fun z:Nat=>c*z) (q_balance r g)
 simp only [Nat.mul_add,Nat.mul_one] at h
 have h1:c*(2*T r g^3)=(2*c)*T r g^3:=by ac_rfl
 have h2:c*(2*T r g)=(2*c)*T r g:=by ac_rfl
 rwa [h1,h2] at h

theorem source_eq (r g:Nat):num (w0 r g)=5*U r*Q r g:=by
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r
 have h:=ev_anti_balance (T r g) (5*U r) (5*U r) (by omega) (by omega)
 have hq:=q_scale_balance r g (5*U r)
 rw [w0,eval]
 change ev (T r g) (T r g-5*U r) (L r-1) 0 (T r g-L r) (5*U r-1)=_
 rw [show 5*U r+5*U r=L r by omega] at h
 rw [show 2*(5*U r)=L r by omega] at hq
 omega

theorem back2_balance (r g:Nat):
 backwards (w2 r g)+(2*(K r-1))*T r g^3+(K r-1)=
 (K r-1)*T r g^4+(2*(K r-1))*T r g:=by
 have hu:=Uge r;have ht:=T_ge r g;have hl:=L_eq r;have hk:=K_eq r
 have hV:=T_V r g;have hv:=V_ge r g;have hK:=T_K r g
 have hz:0<Z g:=Nat.pow_pos (by decide)
 have hA:paddedReverse (H r g) (2*L r)=2*Z g:=by
   rw [rev_pad_K r g (2*L r) (by omega),rev_2L_power,Nat.mul_comm]
 have hB:=rev_compl r g (2*L r+1) (by omega) (by omega)
 rw [Nat.add_sub_cancel,hA] at hB
 have hC:paddedReverse (H r g) (9*V r g-(L r+1))=T r g-2-Z g:=by
   have h:=reverse_complement (H r g) (V r g+L r) (by change V r g+L r<T r g;omega)
   change paddedReverse (H r g) (T r g-1-(V r g+L r))+paddedReverse (H r g) (V r g+L r)+1=T r g at h
   rw [show T r g-1-(V r g+L r)=9*V r g-(L r+1) by omega,rev_V_add_L] at h
   omega
 rw [w2,rev_eval,rev_L_power,hB,rev_V,hA,hC]
 change 1+K r*(T r g-1-2*Z g)+K r*T r g*1+K r*T r g^2*(2*Z g)+K r*T r g^3*(T r g-2-Z g)+2*(K r-1)*T r g^3+(K r-1)=_
 rw [Nat.mul_one]
 have hTz:2+2*Z g≤T r g:=by
   have hh:=Nat.mul_le_mul_right (Z g) (show 100≤K r by omega)
   rw [←hK] at hh
   omega
 have h01:K r*(T r g-1-2*Z g)+K r+2*T r g=K r*T r g:=by
   have he:2*T r g=K r*(2*Z g):=by rw [hK];ac_rfl
   rw [he]
   calc _=K r*(T r g-1-2*Z g+1+2*Z g):=by simp [Nat.mul_add]
        _=_:=by congr 1;omega
 have h02:2*(K r-1)*T r g+2*T r g=2*(K r*T r g):=by
   calc _=(2*(K r-1)+2)*T r g:=by rw [Nat.add_mul]
        _=_:=by rw [show 2*(K r-1)+2=2*K r by omega,Nat.mul_assoc]
 have hp3:T r g^2*T r g=T r g^3:=by rw [←Nat.pow_succ]
 have hp4:T r g^3*T r g=T r g^4:=by rw [←Nat.pow_succ]
 have h3:K r*T r g^2*(2*Z g)=2*T r g^3:=by rw [←hp3,hK];ac_rfl
 have h4:K r*(T r g-2-Z g)+2*K r+T r g=K r*T r g:=by
   calc
    _=K r*(T r g-2-Z g)+K r*2+K r*Z g:=by rw [←hK,Nat.mul_comm 2 (K r)]
    _=K r*(T r g-2-Z g+2+Z g):=by simp [Nat.mul_add]
    _=_:=by congr 1;omega
 have h5:=congrArg (fun z:Nat=>T r g^3*z) h4
 simp only [Nat.mul_add] at h5
 have he1:T r g^3*(2*K r)=2*K r*T r g^3:=by ac_rfl
 have he2:T r g^3*(K r*T r g)=K r*T r g^4:=by rw [←hp4];ac_rfl
 rw [he1,he2,hp4] at h5
 have h6:2*(K r-1)*T r g^3+2*T r g^3=2*K r*T r g^3:=by
   calc _=(2*(K r-1)+2)*T r g^3:=by rw [Nat.add_mul]
        _=_:=by rw [show 2*(K r-1)+2=2*K r by omega]
 have h7:(K r-1)*T r g^4+T r g^4=K r*T r g^4:=by
   calc _=(K r-1+1)*T r g^4:=by rw [Nat.add_mul,Nat.one_mul]
        _=_:=by rw [Nat.sub_add_cancel (show 1≤K r by omega)]
 have h8:K r*T r g^3*(T r g-2-Z g)=T r g^3*(K r*(T r g-2-Z g)):=by ac_rfl
 rw [h3,h8]
 omega

theorem reverse_target (r g:Nat):reverse10 (num (w2 r g))=(K r-1)*Q r g:=by
 rw [actual_reverse _ (bound2 r g) (full2 r g)]
 have h:=back2_balance r g
 have hq:=q_scale_balance r g (K r-1)
 omega

theorem inject_actual (r g:Nat): reverse10 (step (step (5*U r*Q r g)))=(K r-1)*Q r g:=by
 rw [←source_eq,first,second,reverse_target]


theorem width0 (r g:Nat):width (w0 r g)=4*H r g+(r+2):=by simp [w0,width];omega
theorem width1 (r g:Nat):width (w1 r g)=4*H r g+(r+2):=by simp [w1,width];omega
theorem width2 (r g:Nat):width (w2 r g)=4*H r g+(r+3):=by simp [w2,width];omega

theorem T_mod (r g:Nat):T r g%10=0:=by rw [T_V];simp
theorem U_mod (r:Nat):U r%10=0:=by simp [U,Nat.pow_succ]
theorem L_mod (r:Nat):L r%10=0:=by rw [L_eq];simp
theorem K_mod (r:Nat):K r%10=0:=by rw [K_eq];omega
theorem V_mod (r g:Nat):V r g%10=0:=by unfold V;rw [Nat.mul_mod,L_mod];simp

theorem ev_mod (T a b c d e:Nat) (ht:T%10=0) :
 ev T a b c d e%10=a%10:=by
 simp [ev,Nat.pow_succ,Nat.add_mod,Nat.mul_mod,ht]

theorem mod0 (r g:Nat):num (w0 r g)%10=0:=by
 have ht:=T_ge r g;have hu:=Uge r;have hT:=T_mod r g;have hU:=U_mod r
 rw [w0,eval]
 change ev (T r g) (T r g-5*U r) (L r-1) 0 (T r g-L r) (5*U r-1)%10=0
 rw [ev_mod _ _ _ _ _ _ hT];omega
theorem mod1 (r g:Nat):num (w1 r g)%10=4:=by
 have ht:=T_ge r g;have hu:=Uge r;have hT:=T_mod r g;have hU:=U_mod r
 rw [w1,eval]
 change ev (T r g) (T r g-(5*U r+6)) (L r) 0 (T r g-(L r+1)) (5*U r+5)%10=4
 rw [ev_mod _ _ _ _ _ _ hT];omega
theorem mod2 (r g:Nat):num (w2 r g)%10=9:=by
 have hv:=V_ge r g;have hL:=L_eq r;have hu:=Uge r;have hT:=T_mod r g;have hVm:=V_mod r g;have hLm:=L_mod r
 rw [w2,eval]
 change ev (T r g) (9*V r g-(L r+1)) (2*L r) (V r g) (T r g-(2*L r+1)) (L r)%10=9
 rw [ev_mod _ _ _ _ _ _ hT];omega

theorem mod_rev0 (r g:Nat):reverse10 (num (w0 r g))%10=4:=by
 rw [actual_reverse _ (bound0 r g) (full0 r g),back0,ev_mod _ _ _ _ _ _ (T_mod r g)]
 have h:=T_mod r g;have ht:=T_ge r g;have hu:=Uge r;omega
theorem mod_rev1 (r g:Nat):reverse10 (num (w1 r g))%10=5:=by
 rw [actual_reverse _ (bound1 r g) (full1 r g),back1,ev_mod _ _ _ _ _ _ (T_mod r g)]
 have hu:=Uge r;have hv:=V_ge r g;have hl:=L_eq r;have hV:=V_mod r g;have hU:=U_mod r;omega
theorem mod_target (r g:Nat):((K r-1)*Q r g)%10=1:=by
 have hT:=T_mod r g
 have hT2:(T r g)^2%10=0:=by rw [show T r g^2=T r g*T r g by simp [Nat.pow_succ],Nat.mul_mod,hT]
 have hT1:(T r g-1)%10=9:=by have h:=T_pos r g;omega
 have hT2m:(T r g^2-1)%10=9:=by have h:0<T r g^2:=Nat.pow_pos (T_pos r g);omega
 have hK:(K r-1)%10=9:=by have h:=K_mod r;have hp:0<K r:=Nat.pow_pos (by decide);omega
 have hq2:(T r g-1)^2%10=1:=by rw [show (T r g-1)^2=(T r g-1)*(T r g-1) by simp [Nat.pow_succ],Nat.mul_mod,hT1]
 have hq:Q r g%10=9:=by unfold Q;rw [Nat.mul_mod,hT2m,hq2]
 rw [Nat.mul_mod,hK,hq]

theorem safe_source (r g:Nat):¬Palindrome (num (w0 r g)):=by
 intro hp;change reverse10 (num (w0 r g))=num (w0 r g) at hp
 have h:=mod_rev0 r g
 rw [hp,mod0] at h
 contradiction

theorem safe_first (r g:Nat):¬Palindrome (num (w1 r g)):=by
 intro hp;change reverse10 (num (w1 r g))=num (w1 r g) at hp
 have h:=mod_rev1 r g
 rw [hp,mod1] at h
 contradiction

theorem safe_second (r g:Nat):¬Palindrome (num (w2 r g)):=by
 intro hp;change reverse10 (num (w2 r g))=num (w2 r g) at hp
 have h:=mod2 r g
 rw [←hp,reverse_target,mod_target] at h
 contradiction

theorem target_width (r g:Nat):
  let w:=width (w2 r g)
  let z:=(K r-1)*Q r g
  0<w ∧ 9*10^(w-1)≤z ∧ z<10^w :=by
  dsimp
  let n:=num (w2 r g)
  let w:=width (w2 r g)
  have hf:0<w ∧ 10^(w-1)≤n ∧ n<10^w:=full2 r g
  have hz:reverse10 n=(K r-1)*Q r g:=reverse_target r g
  rw [reverse_canonical w n hf.1 hf.2.1 hf.2.2] at hz
  have he: w=(w-1)+1:=by omega
  have hm:n%10=9:=mod2 r g
  have hlo:9*10^(w-1)≤paddedReverse w n:=by
    rw [he,reverse_succ,hm]
    simp only [Nat.add_sub_cancel]
    omega
  have hhi:=paddedReverse_lt w n
  rw [hz] at hlo hhi
  exact ⟨hf.1,hlo,hhi⟩

theorem reverse_back (r g:Nat):reverse10 ((K r-1)*Q r g)=num (w2 r g):=by
  let n:=num (w2 r g)
  let w:=width (w2 r g)
  let z:=(K r-1)*Q r g
  have hf:0<w ∧ 10^(w-1)≤n ∧ n<10^w:=full2 r g
  have hz:reverse10 n=z:=reverse_target r g
  have hw:0<w ∧ 9*10^(w-1)≤z ∧ z<10^w:=target_width r g
  change reverse10 z=n
  rw [reverse_canonical w z hw.1 (by omega) hw.2.2,←hz,
    reverse_canonical w n hf.1 hf.2.1 hf.2.2,reverse_involution w n hf.2.2]

theorem safe_target (r g:Nat):¬Palindrome ((K r-1)*Q r g):=by
 intro hp;change reverse10 ((K r-1)*Q r g)=(K r-1)*Q r g at hp
 rw [reverse_back] at hp
 have hm:=mod2 r g
 rw [hp,mod_target] at hm
 contradiction

theorem common (r g:Nat):step (step (step (5*U r*Q r g)))=step ((K r-1)*Q r g):=by
 rw [←source_eq,first,second]
 change num (w2 r g)+reverse10 (num (w2 r g))=(K r-1)*Q r g+reverse10 ((K r-1)*Q r g)
 rw [reverse_target,reverse_back,Nat.add_comm]

theorem common_width (r g:Nat):
 let w:=width (w2 r g)
 let J:=step (num (w2 r g))
 10^w≤J ∧ J<10^(w+1):=by
 dsimp
 let w:=width (w2 r g)
 let n:=num (w2 r g)
 let z:=(K r-1)*Q r g
 have hf:0<w ∧ 10^(w-1)≤n ∧ n<10^w:=full2 r g
 have hw:0<w ∧ 9*10^(w-1)≤z ∧ z<10^w:=target_width r g
 change 10^w≤step n ∧ step n<10^(w+1)
 rw [step,show reverse10 n=z from reverse_target r g]
 have he:10^w=10*10^(w-1):=by
   calc _=10^((w-1)+1):=by congr 1 <;> omega
        _=_:=by rw [Nat.pow_succ];ac_rfl
 rw [show (10:Nat)^(w+1)=10^w*10 from Nat.pow_succ _ _,he]
 omega

theorem safe_common (r g:Nat):¬Palindrome (step (num (w2 r g))):=by
 apply Fusion196.IndependentGapRankRelay.safe_ten_mul
 · have h:=common_width r g
   dsimp at h
   have hp:0<10^(width (w2 r g)):=Nat.pow_pos (by decide)
   omega
 · apply Nat.dvd_of_mod_eq_zero
   rw [step,reverse_target,Nat.add_mod,mod2,mod_target]

#print axioms inject_actual
#print axioms reverse_back
#print axioms common
#print axioms width0
#print axioms width1
#print axioms width2
#print axioms target_width
#print axioms common_width
#print axioms safe_source
#print axioms safe_first
#print axioms safe_second
#print axioms safe_target
#print axioms safe_common
end Fusion196.TripleFactorInjection
