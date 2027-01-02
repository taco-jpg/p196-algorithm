import CompressedRankBridge
import P196.Foundations.PalHighTailAlias
namespace Fusion196.AsymmetricRankContact
open Lychrel196 X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass DecimalDigits
open Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def T (h : Nat) := 10^(h+3)
def R (h : Nat) := 10^(h+2)
def A (h a : Nat) := a*T h+a+1
def B (h b : Nat) := 10*(b*T h+b+11)
def N (h a b : Nat) := (T h*T h-1)*(A h a*(T h*T h+1)-B h b*R h)
def Y (h : Nat) := (10*T h*T h-1)*(T h*T h*T h+R h*T h-T h+1)
def w (h a b : Nat) : List Block :=
  [(h+3,T h-a-1),(h+3,b+10-a),(h+3,b),(h+3,T h-b-11),(h+3,a-b),(1,a)]
theorem t_pos (h : Nat) : 1000≤T h := by
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 3≤h+3 by omega)
theorem r_pos (h : Nat) : 100≤R h := by
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤h+2 by omega)
theorem split (h : Nat) : T h=10*R h := by
  simp [T,R,Nat.pow_succ,Nat.mul_comm]
theorem bound_w (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) : Bounded (w h a b) := by
  have ht:=t_pos h
  change T h-a-1<T h ∧ b+10-a<T h ∧ b<T h ∧ T h-b-11<T h ∧ a-b<T h ∧ a<10 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,trivial⟩
theorem full_w (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) : Full (w h a b) := by
  have ht:=t_pos h
  unfold w
  refine full_cons _ _ _ (by change T h-a-1<T h;omega)
    (full_cons _ _ _ (by change b+10-a<T h;omega)
      (full_cons _ _ _ (by change b<T h;omega)
        (full_cons _ _ _ (by change T h-b-11<T h;omega)
          (full_cons _ _ _ (by change a-b<T h;omega)
            (full_single _ _ (by decide) (by simp;omega) (by omega))))))

theorem width_w (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
    decimalLength (num (w h a b))=5*(h+3)+1 := by
  have hf:=full_w h a b hb hba ha
  have ht:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  simp only [w,width] at ht
  exact ht.trans (by omega)

theorem digit_rev (h d : Nat) (hd:d≤9) : paddedReverse (h+3) d=d*R h := by
  have he:=reverse_high_zeros 1 (h+2) d (by omega)
  rw [show 1+(h+2)=h+3 by omega,reverse_one,Nat.mod_eq_of_lt (by omega : d<10)] at he
  simpa [R,Nat.mul_comm] using he

theorem two_digit_rev (h b : Nat) (hb:b≤8) :
    paddedReverse (h+3) (b+10)=(10*b+1)*10^(h+1) := by
  have he:=reverse_high_zeros 2 (h+1) (b+10) (by omega)
  rw [show 2+(h+1)=h+3 by omega] at he
  have hh:paddedReverse 2 (b+10)=10*b+1 := by
    have hcases:b=0∨b=1∨b=2∨b=3∨b=4∨b=5∨b=6∨b=7∨b=8:=by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [hh] at he
  simpa [Nat.mul_comm] using he

theorem num_balance (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  num (w h a b) +(b+11)*T h*T h*T h+a+1 =
    a*T h*T h*T h*T h*T h+(a+1-b)*T h*T h*T h*T h+
      b*T h*T h + (b+11-a)*T h := by
  let t:=T h
  have ht:1000≤t:=t_pos h
  have h0:t-a-1+a+1=t:=by omega
  have h1:=congrArg (fun z:Nat=>t*z) (show b+10-a+a=b+10 by omega)
  have h2:=congrArg (fun z:Nat=>t*t*t*z) (show t-b-11+b+11=t by omega)
  have h3:=congrArg (fun z:Nat=>t*t*t*t*z) (show a-b+1=a+1-b by omega)
  have h4:=congrArg (fun z:Nat=>t*z) (show b+11-a=b+10-a+1 by omega)
  simp only [w,num,Nat.mul_one,Nat.add_zero,show 10^(h+3)=t by rfl]
  change t-a-1+t*(b+10-a+t*(b+t*(t-b-11+t*(a-b+t*a))))+(b+11)*t*t*t+a+1 =
    a*t*t*t*t*t+(a+1-b)*t*t*t*t+b*t*t+(b+11-a)*t
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h1 h2 h3 h4 ⊢
  omega

theorem factor_balance (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  N h a b+(b+11)*T h*T h*T h+a+1 =
    a*T h*T h*T h*T h*T h+(a+1-b)*T h*T h*T h*T h+
      b*T h*T h + (b+11-a)*T h := by
  let t:=T h
  have ht:1000≤t:=t_pos h
  have hBR:B h b*R h=(b*t+b+11)*t:=by
    unfold B
    rw [show T h=t by rfl,show 10*(b*t+b+11)*R h=(b*t+b+11)*(10*R h) by ac_rfl,←split]
  have hx:(b*t+b+11)*t≤A h a*(t*t+1):=by
    have h1:b*t+b+11≤a*t+a+1:=by
      have h2:=Nat.mul_le_mul_right t (show b+1≤a by omega)
      simp only [Nat.add_mul,Nat.one_mul] at h2
      omega
    have h2:=Nat.mul_le_mul_right t h1
    have h3:=Nat.mul_le_mul_left (A h a) (show t≤t*t+1 by
      have :=Nat.mul_le_mul_left t (show 1≤t by omega)
      simpa using Nat.le_trans (by simpa using this) (Nat.le_add_right (t*t) 1))
    exact Nat.le_trans h2 h3
  have hM:1≤t*t:=Nat.mul_pos (by omega) (by omega)
  have hD:(t*t-1)*(A h a*(t*t+1)-B h b*R h)+(t*t-1)*((b*t+b+11)*t)=(t*t-1)*(A h a*(t*t+1)):=by
    rw [hBR,←Nat.mul_add,Nat.sub_add_cancel hx]
  have hE:(t*t-1)*(A h a*(t*t+1)) + A h a = A h a*(t*t)*(t*t):=by
    rw [show (t*t-1)*(A h a*(t*t+1))=A h a*((t*t-1)*(t*t+1)) by ac_rfl]
    have ee:(t*t-1)*(t*t+1)+1=t*t*(t*t):=by
      rw [Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_add,Nat.mul_one]
      have hl:t*t+1≤t*t*(t*t)+t*t:=by
        have hp:=Nat.mul_pos (show 0<t*t by omega) (show 0<t*t by omega)
        omega
      omega
    calc
      A h a *((t*t-1)*(t*t+1))+A h a = A h a *((t*t-1)*(t*t+1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [ee];ac_rfl
  have hF:(t*t-1)*((b*t+b+11)*t)+(b*t+b+11)*t=(t*t)*((b*t+b+11)*t):=by
    rw [←Nat.add_one_mul,show t*t-1+1=t*t by omega]
  have hG:=congrArg (fun x:Nat=>t*t*t*t*x) (show a+1-b+b=a+1 by omega)
  have hH:=congrArg (fun x:Nat=>t*x) (show b+11-a+a=b+11 by omega)
  change N h a b+(t*t-1)*((b*t+b+11)*t)=(t*t-1)*(A h a*(t*t+1)) at hD
  simp only [A,show T h=t by rfl,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hD hE hF hG hH ⊢
  omega

theorem num_w (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  num (w h a b)=N h a b := by
  have h1:=num_balance h a b hb hba ha
  have h2:=factor_balance h a b hb hba ha
  omega

theorem rev_balance (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  reverse10 (N h a b)+a*T h*T h*T h*T h*T h+a*T h*T h*T h*T h+
    b*T h*T h+(b+10)*T h =
    10*T h*T h*T h*T h*T h+b*T h*T h*T h*T h+b*T h*T h*T h+
      99*R h*T h+a*T h+a := by
  let t:=T h
  let r:=R h
  let s:=10^(h+1)
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have hs:r=10*s:=by simp [r,R,s,Nat.pow_succ,Nat.mul_comm]
  have h0:=reverse_complement (h+3) a (show a<t by omega)
  have h1:=reverse_complement (h+3) (b+10) (show b+10<t by omega)
  rw [digit_rev h a ha] at h0
  rw [two_digit_rev h b (by omega)] at h1
  let v:=paddedReverse (h+3) (t-a-1)
  let z:=paddedReverse (h+3) (t-b-11)
  have h0e:t-1-a=t-a-1:=by omega
  have h1e:t-1-(b+10)=t-b-11:=by omega
  change paddedReverse (h+3) (t-1-a)+a*r+1=t at h0
  change paddedReverse (h+3) (t-1-(b+10))+(10*b+1)*s+1=t at h1
  rw [h0e] at h0
  rw [h1e] at h1
  change v+a*r+1=t at h0
  change z+(10*b+1)*s+1=t at h1
  have h2:=congrArg (fun x:Nat=>10*t*t*t*t*x) h0
  have h3:=congrArg (fun x:Nat=>10*t*x) h1
  have h4:=congrArg (fun x:Nat=>t*t*t*t*x) (show b+10-a+a=b+10 by omega)
  have h5:=congrArg (fun x:Nat=>t*x) (show a-b+b=a by omega)
  have he:=actual_reverse (w h a b) (bound_w h a b hb hba ha) (full_w h a b hb hba ha)
  rw [num_w h a b hb hba ha] at he
  simp only [w,backwards,scale,Nat.mul_one,Nat.zero_add,Nat.pow_one,reverse_one,Nat.mod_eq_of_lt (by omega : a<10),show 10^(h+3)=t by rfl] at he
  rw [digit_rev h (b+10-a) (by omega),digit_rev h b (by omega),digit_rev h (a-b) (by omega)] at he
  simp only [Nat.one_mul] at he
  change reverse10 (N h a b)=a+10*((a-b)*r)+t*10*z+t*(t*10)*(b*r)+t*(t*(t*10))*((b+10-a)*r)+t*(t*(t*(t*10)))*v at he
  simp only [show T h=t by rfl,show R h=r by rfl]
  rw [he]
  have hs100:t=100*s:=by omega
  -- rewrite powers times padded reversal coefficients using 10*r=t, 10*s=r
  have e1:10*((a-b)*r)=(a-b)*t:=by rw [hr];ac_rfl
  have e2:t*(t*10)*(b*r)=b*t*t*t:=by rw [show t*(t*10)*(b*r)=b*t*t*(10*r) by ac_rfl,←hr]
  have e3:t*(t*(t*10))*((b+10-a)*r)=(b+10-a)*t*t*t*t:=by rw [show t*(t*(t*10))*((b+10-a)*r)=(b+10-a)*t*t*t*(10*r) by ac_rfl,←hr]
  have e4:10*t*t*t*t*(a*r)=a*t*t*t*t*t:=by rw [show 10*t*t*t*t*(a*r)=a*t*t*t*t*(10*r) by ac_rfl,←hr]
  have e5:10*t*((10*b+1)*s)=b*t*t+r*t:=by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    calc
      10*t*(10*b*s)+10*t*s=b*t*(100*s)+(10*s)*t:=by
        congr 1 <;> ac_rfl
      _ = _:=by rw [←hs100,←hs]
  simp only [Nat.mul_add,Nat.mul_one] at h2 h3
  rw [e4] at h2
  rw [e5] at h3
  rw [e1,e2,e3]
  have hh:100*r=10*t:=by omega
  have hj:=congrArg (fun x:Nat=>t*x) hh
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h2 h3 h4 h5 hj ⊢
  omega

theorem Y_balance (h : Nat) :
  Y h+11*T h*T h*T h+1 =
    10*T h*T h*T h*T h*T h+T h*T h*T h*T h+99*R h*T h+T h := by
  let t:=T h
  let r:=R h
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have h3: t≤t*t*t+r*t:=by
    have hh:=Nat.mul_le_mul_left t (show 1≤t*t by exact Nat.mul_pos (by omega) (by omega))
    simp only [Nat.mul_one,Nat.mul_assoc] at hh
    rw [show t*t*t=t*(t*t) by ac_rfl]
    omega
  let z:=t*t*t+r*t-t+1
  have hz:z+t=t*t*t+r*t+1:=by
    dsimp [z];omega
  have hM:1≤10*t*t:=by
    have hh:=Nat.mul_pos (show 0<10*t by omega) (show 0<t by omega)
    omega
  have he:Y h+z=10*t*t*z:=by
    change (10*t*t-1)*z+z=10*t*t*z
    rw [←Nat.add_one_mul,show 10*t*t-1+1=10*t*t by omega]
  have hh:=congrArg (fun x:Nat=>10*t*t*x) hz
  have hpow:10*t*t*(r*t)=t*t*t*t:=by
    rw [show 10*t*t*(r*t)=t*t*t*(10*r) by ac_rfl,←hr]
  have hpow2:100*r*t=10*t*t:=by
    have e:100*r=10*t:=by omega
    rw [e]
  change Y h+11*t*t*t+1=10*t*t*t*t*t+t*t*t*t+99*r*t+t
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at hh
  rw [hpow] at hh
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hh hz he hpow2 ⊢
  omega

theorem clock (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  step (N h a b)=Y h := by
  have hn:=factor_balance h a b hb hba ha
  have hr:=rev_balance h a b hb hba ha
  have hy:=Y_balance h
  let t:=T h
  have e1:=congrArg (fun x:Nat=>t*t*t*t*x) (show a+1-b+b=a+1 by omega)
  have e2:=congrArg (fun x:Nat=>t*x) (show b+11-a+a=b+11 by omega)
  simp only [step,show T h=t by rfl,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hn hr hy e1 e2 ⊢
  omega

def yw (h : Nat) : List Block :=
  [(h+3,T h-1),(h+3,9*R h),(h+3,9),(h+3,T h-11),(h+3,0),(2,10)]

theorem num_yw (h : Nat) : num (yw h)=Y h := by
  let t:=T h
  let r:=R h
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have hy:=Y_balance h
  have h1:=congrArg (fun x:Nat=>t*t*t*x) (show t-11+11=t by omega)
  have h2: t*r*9 + 9*t*t = 99*r*t:=by
    have e:9*t=90*r:=by omega
    rw [show 9*t*t=(9*t)*t by ac_rfl,e]
    rw [show t*r*9=9*r*t by ac_rfl,←Nat.add_mul]
    rw [show 9*r+90*r=99*r by omega]
  simp only [yw,num,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,show 10^(h+3)=t by rfl,show R h=r by rfl]
  simp only [show T h=t by rfl,show R h=r by rfl,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hy h1 h2 ⊢
  omega

theorem bound_yw (h : Nat) : Bounded (yw h) := by
  have ht:=t_pos h
  have hr:=r_pos h
  have hs:=split h
  change T h-1<T h ∧ 9*R h<T h ∧ 9<T h ∧ T h-11<T h ∧ 0<T h ∧ 10<100 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by decide,trivial⟩

theorem full_yw (h : Nat) : Full (yw h) := by
  have ht:=t_pos h
  have hr:=r_pos h
  have hs:=split h
  unfold yw
  refine full_cons _ _ _ (by change T h-1<T h;omega)
    (full_cons _ _ _ (by change 9*R h<T h;omega)
      (full_cons _ _ _ (by change 9<T h;omega)
        (full_cons _ _ _ (by change T h-11<T h;omega)
          (full_cons _ _ _ (by change 0<T h;omega)
            (full_single _ _ (by decide) (by decide) (by decide))))))

theorem true_widths (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
    decimalLength (N h a b)=5*(h+3)+1 ∧ decimalLength (Y h)=5*(h+3)+2 := by
  have hn:=width_w h a b hb hba ha
  rw [num_w h a b hb hba ha] at hn
  have hf:=full_yw h
  have hy:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  rw [num_yw h] at hy
  simp only [yw,width] at hy
  exact ⟨hn,hy.trans (by omega)⟩

theorem T_mod (h : Nat) : T h%10=0 := by
  rw [split,Nat.mul_mod]
  simp

theorem N_safe (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
    ¬Palindrome (N h a b) := by
  have ht:=t_pos h
  have hm:=T_mod h
  have hY:Y h%10=9:=by
    rw [←num_yw h]
    simp [yw,num,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show (T h-1)%10=9 by omega]
  intro hp
  unfold Palindrome at hp
  have hc:=clock h a b hb hba ha
  unfold step at hc
  rw [hp] at hc
  have hmod:=congrArg (fun x:Nat=>x%10) hc
  change (N h a b+N h a b)%10=Y h%10 at hmod
  rw [hY,Nat.add_mod] at hmod
  omega

theorem Y_safe (h : Nat) : ¬Palindrome (Y h) := by
  have ht:=t_pos h
  have hm:=T_mod h
  have hy:Y h%10=9:=by
    rw [←num_yw h]
    simp [yw,num,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show (T h-1)%10=9 by omega]
  have hr:=actual_reverse (yw h) (bound_yw h) (full_yw h)
  rw [num_yw] at hr
  have hv:reverse10 (Y h)%10=1:=by
    rw [hr]
    simp [yw,backwards,scale,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show paddedReverse 2 10=1 by decide +kernel]
  intro hp
  unfold Palindrome at hp
  rw [hp] at hv
  omega

theorem released_mod (h : Nat) :
  10*Y h=99+(T h*T h-1)*(100*T h*T h*T h+10*T h*(T h-1)+109) := by
  let t:=T h
  let r:=R h
  let k:=100*t*t*t+10*t*(t-1)+109
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have h1:=congrArg (fun x:Nat=>10*x) (Y_balance h)
  have h2:100*r*t=10*t*t:=by rw [show 100*r=10*t by omega]
  have h3:990*r*t=99*t*t:=by rw [show 990*r=99*t by omega]
  have h4:(t*t-1)*k+k=t*t*k:=by
    rw [←Nat.add_one_mul,show t*t-1+1=t*t by
      have :=Nat.mul_pos (show 0<t by omega) (show 0<t by omega);omega]
  have h5:=congrArg (fun x:Nat=>10*t*x) (show t-1+1=t by omega)
  have h6:=congrArg (fun x:Nat=>10*t*t*t*x) (show t-1+1=t by omega)
  change 10*Y h=99+(t*t-1)*k
  unfold k at h4
  unfold k
  simp only [show T h=t by rfl,show R h=r by rfl,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 h3 h4 h5 h6 ⊢
  omega

theorem released (h : Nat) : ¬(T h*T h-1 ∣ Y h) := by
  have ht:=t_pos h
  have hM:99<T h*T h-1:=by
    have hh:=Nat.mul_le_mul_left (T h) (show 1≤T h by omega)
    simp only [Nat.mul_one] at hh
    omega
  intro hd
  have he:(10*Y h)%(T h*T h-1)=0:=by
    rw [Nat.mul_mod,Nat.mod_eq_zero_of_dvd hd,Nat.mul_zero,Nat.zero_mod]
  rw [released_mod,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hM] at he
  omega

theorem rank_gain (h a b : Nat) (hb:0<b) (hba:b<a) (ha:a≤9) :
  step (N h a b)=Y h ∧ (10^(2*(h+3))-1 ∣ N h a b) ∧
    (10^(2*(h+3)+1)-1 ∣ Y h) ∧ ¬(10^(2*(h+3))-1 ∣ Y h) ∧
    ¬Palindrome (N h a b) ∧ ¬Palindrome (Y h) ∧
    decimalLength (N h a b)=5*(h+3)+1 ∧ decimalLength (Y h)=5*(h+3)+2 := by
  have hp:T h*T h=10^(2*(h+3)):=by unfold T;rw [←Nat.pow_add,show h+3+(h+3)=2*(h+3) by omega]
  have hp':10*T h*T h=10^(2*(h+3)+1):=by rw [Nat.mul_assoc,hp,Nat.pow_succ,Nat.mul_comm]
  have hN:T h*T h-1 ∣ N h a b:=⟨_,rfl⟩
  have hY:10*T h*T h-1 ∣ Y h:=⟨_,rfl⟩
  have hn:=released h
  rw [hp] at hN hn
  rw [hp'] at hY
  exact ⟨clock h a b hb hba ha,hN,hY,hn,N_safe h a b hb hba ha,Y_safe h,true_widths h a b hb hba ha⟩

#print axioms clock
#print axioms true_widths
#print axioms rank_gain

def yp (h : Nat) := (10*T h*T h-1)*(T h*T h*T h+99*T h+1)
def ypw (h : Nat) : List Block :=
  [(h+3,T h-1),(h+3,T h-100),(h+3,9),(h+3,989),(h+3,0),(2,10)]

theorem yp_value (h : Nat) : num (ypw h)=yp h := by
  let t:=T h
  have ht:1000≤t:=t_pos h
  let k:=t*t*t+99*t+1
  have hM:1≤10*t*t:=by
    have hh:=Nat.mul_pos (show 0<10*t by omega) (show 0<t by omega)
    omega
  have hk:yp h+k=10*t*t*k:=by
    change (10*t*t-1)*k+k=10*t*t*k
    rw [←Nat.add_one_mul,show 10*t*t-1+1=10*t*t by omega]
  have h1:=congrArg (fun x:Nat=>t*x) (show t-100+100=t by omega)
  change _ = yp h
  unfold k at hk
  simp only [ypw,num,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,show 10^(h+3)=t by rfl,show T h=t by rfl]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hk h1 ⊢
  omega

theorem bound_ypw (h : Nat) : Bounded (ypw h) := by
  have ht:=t_pos h
  change T h-1<T h ∧ T h-100<T h ∧ 9<T h ∧ 989<T h ∧ 0<T h ∧ 10<100 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by decide,trivial⟩

theorem full_ypw (h : Nat) : Full (ypw h) := by
  have ht:=t_pos h
  unfold ypw
  refine full_cons _ _ _ (by change T h-1<T h;omega)
    (full_cons _ _ _ (by change T h-100<T h;omega)
      (full_cons _ _ _ (by change 9<T h;omega)
        (full_cons _ _ _ (by change 989<T h;omega)
          (full_cons _ _ _ (by change 0<T h;omega)
            (full_single _ _ (by decide) (by decide) (by decide))))))

theorem rev_low_y (h : Nat) : paddedReverse (h+3) (9*R h)=9 := by
  have he:=reverse_low_zeros (h+2) 1 9 (by decide)
  simpa [show h+2+1=h+3 by omega,R,Nat.mul_comm,reverse_one] using he

theorem rev_low_yp (h : Nat) : paddedReverse (h+3) (T h-100)=10^(h+1)-1 := by
  have ht:0<10^(h+1):=Nat.pow_pos (by decide)
  have hs:T h=100*10^(h+1):=by
    unfold T
    rw [show h+3=(h+1)+2 by omega,Nat.pow_add,Nat.mul_comm]
  have hh:T h-100=(10^(h+1)-1)*10^2:=by
    rw [hs,Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_comm (10^(h+1))]
  rw [hh]
  have he:=reverse_low_zeros 2 (h+1) (10^(h+1)-1) (by omega)
  simpa [show 2+(h+1)=h+3 by omega,Nat.mul_comm,reverse_nines] using he

theorem rev_high_y (h : Nat) : paddedReverse (h+3) (T h-11)+10^(h+1)+1=T h := by
  have ht:=t_pos h
  have hh:=reverse_complement (h+3) 10 (show 10<T h by omega)
  rw [two_digit_rev h 0 (by decide)] at hh
  simpa [T,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,show 10^(h+3)-1-10=10^(h+3)-11 by omega] using hh

theorem rev_high_yp (h : Nat) : paddedReverse (h+3) 989=989*10^h := by
  have he:=reverse_high_zeros 3 h 989 (by decide)
  have hh:paddedReverse 3 989=989:=by decide +kernel
  rw [hh] at he
  simpa [Nat.mul_comm,Nat.add_comm] using he

theorem same_next (h : Nat) : step (Y h)=step (yp h) := by
  let t:=T h
  let r:=R h
  let s:=10^(h+1)
  let u:=10^h
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have hs:r=10*s:=by simp [r,R,s,Nat.pow_succ,Nat.mul_comm]
  have hu:s=10*u:=by simp [s,u,Nat.pow_succ,Nat.mul_comm]
  have hy:=actual_reverse (yw h) (bound_yw h) (full_yw h)
  have hp:=actual_reverse (ypw h) (bound_ypw h) (full_ypw h)
  rw [num_yw] at hy
  rw [yp_value] at hp
  have htop:paddedReverse 2 10=1:=by decide +kernel
  have hny:=num_yw h
  have hnp:=yp_value h
  have hrev:=rev_high_y h
  let v:=paddedReverse (h+3) (t-11)
  change v+s+1=t at hrev
  have eh:=congrArg (fun x:Nat=>100*t*x) hrev
  have el:=congrArg (fun x:Nat=>t*t*t*x) (show t-11+11=t by omega)
  have ep:=congrArg (fun x:Nat=>t*x) (show t-100+100=t by omega)
  have er:=congrArg (fun x:Nat=>100*t*t*t*x) (show s-1+1=s by
    have :=Nat.pow_pos (a:=10) (n:=h+1) (by decide);omega)
  simp only [yw,ypw,backwards,scale,Nat.mul_one,Nat.zero_add,Nat.pow_one,reverse_zero,htop,rev_low_y,rev_low_yp,rev_high_yp,show 10^(h+3)=t by rfl,
    show 10^(h+1)=s by rfl,show 10^h=u by rfl] at hy hp
  simp only [yw,ypw,num,Nat.mul_zero,Nat.zero_add,Nat.add_zero,Nat.mul_one,show 10^(h+3)=t by rfl,show T h=t by rfl,show R h=r by rfl] at hny hnp
  change reverse10 (Y h)=1+100*0+t*100*v+t*(t*100)*paddedReverse (h+3) 9+
    t*(t*(t*100))*9+t*(t*(t*(t*100)))*paddedReverse (h+3) (t-1) at hy
  change reverse10 (yp h)=1+100*0+t*100*(989*u)+t*(t*100)*paddedReverse (h+3) 9+
    t*(t*(t*100))*(s-1)+t*(t*(t*(t*100)))*paddedReverse (h+3) (t-1) at hp
  have e1:100*t*s=t*t:=by rw [show 100*t*s=t*(100*s) by ac_rfl,show 100*s=t by omega]
  have e2:100*t*t*t*s=t*t*t*t:=by rw [show 100*t*t*t*s=t*t*t*(100*s) by ac_rfl,show 100*s=t by omega]
  have e3:100*t*(989*u)=989*r*t:=by
    rw [show 100*t*(989*u)=989*(100*u)*t by ac_rfl,show 100*u=r by omega]
  have e4:99*t*t=990*r*t:=by rw [show 99*t=990*r by omega]
  have ec:100*t*t*t*9=900*t*t*t:=by ac_rfl
  change step (Y h)=step (yp h)
  unfold step
  rw [hy,hp,←hny,←hnp]
  simp only [show T h=t by rfl,show R h=r by rfl,Nat.reducePow,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at hny hnp eh el ep er e1 e2 e3 e4 ec ⊢
  omega

#print axioms same_next

def cw (h : Nat) : List Block :=
  [(h+3,0),(h+3,9*R h-99),(h+3,108),(h+3,979),(h+3,T h-99),(3,109)]

theorem bound_cw (h : Nat) : Bounded (cw h) := by
  have ht:=t_pos h
  have hr:=r_pos h
  have hs:=split h
  change 0<T h ∧ 9*R h-99<T h ∧ 108<T h ∧ 979<T h ∧ T h-99<T h ∧ 109<1000 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by decide,trivial⟩
theorem full_cw (h : Nat) : Full (cw h) := by
  have ht:=t_pos h
  have hr:=r_pos h
  have hs:=split h
  unfold cw
  refine full_cons _ _ _ (by change 0<T h;omega)
    (full_cons _ _ _ (by change 9*R h-99<T h;omega)
      (full_cons _ _ _ (by change 108<T h;omega)
        (full_cons _ _ _ (by change 979<T h;omega)
          (full_cons _ _ _ (by change T h-99<T h;omega)
            (full_single _ _ (by decide) (by decide) (by decide))))))

theorem common_value (h : Nat) : step (yp h)=num (cw h) := by
  let t:=T h
  let r:=R h
  let s:=10^(h+1)
  let u:=10^h
  have ht:1000≤t:=t_pos h
  have hr:t=10*r:=split h
  have hs:r=10*s:=by simp [r,R,s,Nat.pow_succ,Nat.mul_comm]
  have hu:s=10*u:=by simp [s,u,Nat.pow_succ,Nat.mul_comm]
  have hrp:=actual_reverse (ypw h) (bound_ypw h) (full_ypw h)
  rw [yp_value] at hrp
  have htop:paddedReverse 2 10=1:=by decide +kernel
  simp only [ypw,backwards,scale,Nat.mul_one,Nat.zero_add,reverse_zero,htop,rev_low_yp,rev_high_yp,show 10^(h+3)=t by rfl,
    show 10^(h+1)=s by rfl,show 10^h=u by rfl,digit_rev h 9 (by decide),show paddedReverse (h+3) (T h-1)=T h-1 by exact reverse_nines _] at hrp
  change reverse10 (yp h)=1+100*0+t*100*(989*u)+t*(t*100)*(9*r)+t*(t*(t*100))*(s-1)+t*(t*(t*(t*100)))*(t-1) at hrp
  have er:=congrArg (fun x:Nat=>100*t*t*t*x) (show s-1+1=s by
    have :=Nat.pow_pos (a:=10) (n:=h+1) (by decide);omega)
  have et:=congrArg (fun x:Nat=>100*t*t*t*t*x) (show t-1+1=t by omega)
  have hp:=yp_value h
  have h1:=congrArg (fun x:Nat=>t*x) (show t-100+100=t by omega)
  have h2:=congrArg (fun x:Nat=>t*x) (show 9*r-99+99=9*r by
    have :=r_pos h;omega)
  have h3:=congrArg (fun x:Nat=>t*t*t*t*x) (show t-99+99=t by omega)
  have e1:100*t*(989*u)=989*r*t:=by
    rw [show 100*t*(989*u)=989*(100*u)*t by ac_rfl,show 100*u=r by omega]
  have e2:100*t*t*(9*r)=90*t*t*t:=by rw [show 100*t*t*(9*r)=90*t*t*(10*r) by
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm];omega,←hr]
  have e3:100*t*t*t*s=t*t*t*t:=by rw [show 100*t*t*t*s=t*t*t*(100*s) by ac_rfl,show 100*s=t by omega]
  have e4: t*t=10*r*t:=by rw [←hr]
  unfold step
  rw [hrp,←hp]
  simp only [ypw,cw,num,show 10^(h+3)=t by rfl,show T h=t by rfl,show R h=r by rfl,
    Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at er et h1 h2 h3 e1 e2 e3 e4 ⊢
  omega

theorem alias_safe (h : Nat) :
  ¬Palindrome (yp h) ∧ ¬Palindrome (step (Y h)) ∧
  decimalLength (yp h)=5*(h+3)+2 ∧ decimalLength (step (Y h))=5*(h+3)+3 := by
  have ht:=t_pos h
  have hm:=T_mod h
  have hP:yp h%10=9:=by
    rw [←yp_value h]
    simp [ypw,num,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show (T h-1)%10=9 by omega]
  have hr:=actual_reverse (ypw h) (bound_ypw h) (full_ypw h)
  rw [yp_value] at hr
  have hv:reverse10 (yp h)%10=1:=by
    rw [hr]
    simp [ypw,backwards,scale,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show paddedReverse 2 10=1 by decide +kernel]
  have hs:¬Palindrome (yp h):=by
    intro hp
    unfold Palindrome at hp
    rw [hp] at hv
    omega
  have hC:num (cw h)%10=0:=by
    simp [cw,num,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm]
  have hR:=actual_reverse (cw h) (bound_cw h) (full_cw h)
  have hV:reverse10 (num (cw h))%10=1:=by
    rw [hR]
    simp [cw,backwards,scale,show 10^(h+3)=T h by rfl,Nat.add_mod,Nat.mul_mod,hm,show paddedReverse 3 109=901 by decide +kernel]
  have hCS:¬Palindrome (num (cw h)):=by
    intro hp
    unfold Palindrome at hp
    rw [hp] at hV
    omega
  have hf:=full_ypw h
  have hw:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  rw [yp_value] at hw
  simp only [ypw,width] at hw
  have hc:=full_cw h
  have hcw:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hc.1 hc.2.1 hc.2.2
  simp only [cw,width] at hcw
  rw [same_next,common_value]
  exact ⟨hs,hCS,hw.trans (by omega),hcw.trans (by omega)⟩

#print axioms common_value
#print axioms alias_safe
end Fusion196.AsymmetricRankContact
