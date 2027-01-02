import CompressedRankBridge
import P196.Foundations.PalHighTailAlias

/-! Actual scaled-square to next-square common-future edge. The unscaled source connection is not asserted. -/
namespace Fusion196.ScaledSquareNext
open Lychrel196 X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass DecimalDigits
open Fusion196.CompressedRankBridge
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 0

def T (a:Nat):=10^(a+2)
def C (i:Nat):=19+9*i
def N (a i:Nat):=C i*(T a-1)*(T a-1)
def Knext (a:Nat):=(10*T a-1)*(10*T a-1)
def S (a:Nat):=11*T a*(10*T a-1)
def w (a i:Nat):List Block :=
  [(a+2,C i),(a+2,T a-2*C i),(2,C i-1)]
def kw (a:Nat):List Block :=
  [(a+3,1),(a+3,10*T a-2)]

theorem Tbound (a:Nat):100≤T a:=by
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 2≤a+2 by omega)
theorem c_range (i:Nat)(hi:i≤3):19≤C i ∧ C i≤46:=by unfold C;omega
theorem c_rev (i:Nat)(hi:i≤3):
  paddedReverse 2 (C i)=110-C i ∧ paddedReverse 2 (C i-1)=100-C i ∧
  paddedReverse 2 (2*C i-1)=111-2*C i:=by
  have h:i=0∨i=1∨i=2∨i=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem w_full (a i:Nat)(hi:i≤3):Bounded (w a i) ∧ Full (w a i):=by
  have ht:=Tbound a
  have hc:=c_range i hi
  have h1:C i<T a:=by omega
  have h2:T a-2*C i<T a:=by omega
  have h3:C i-1<100:=by omega
  have h4:10≤C i-1:=by omega
  exact ⟨⟨h1,h2,h3,trivial⟩,full_cons _ _ _ h1 (full_cons _ _ _ h2
    (full_single _ _ (by decide) h4 h3))⟩

theorem N_balance (a i:Nat)(hi:i≤3):
  N a i + 2*C i*T a = C i*T a*T a+C i:=by
  let t:=T a
  let c:=C i
  have ht:100≤t:=Tbound a
  have hc:19≤c∧c≤46:=c_range i hi
  change c*(t-1)*(t-1)+2*c*t=c*t*t+c
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_left_distrib,Nat.mul_one,
    Nat.sub_mul]
  have h1:c≤c*t:=by simpa using Nat.mul_le_mul_left c (show 1≤t by omega)
  have h2:c*t≤c*t*t:=by simpa using Nat.mul_le_mul_left (c*t) (show 1≤t by omega)
  have h3:2*(c*t)≤c*t*t:=by
    have hh:=Nat.mul_le_mul_left (c*t) (show 2≤t by omega)
    simpa [Nat.mul_comm 2] using hh
  rw [show 2*c*t=2*(c*t) by ac_rfl]
  omega

theorem num_w (a i:Nat)(hi:i≤3):num (w a i)=N a i:=by
  let t:=T a
  let c:=C i
  have ht:100≤t:=Tbound a
  have hc:19≤c∧c≤46:=c_range i hi
  have hN:=N_balance a i hi
  change N a i+2*c*t=c*t*t+c at hN
  have h1:=congrArg (fun x:Nat=>t*x) (show t-2*c+2*c=t by omega)
  have h2:=congrArg (fun x:Nat=>t*t*x) (show c-1+1=c by omega)
  simp only [w,num,Nat.mul_one,Nat.add_zero,show 10^(a+2)=t by rfl,show C i=c by rfl,show T a=t by rfl]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 hN ⊢
  omega

theorem rev_N_balance (a i:Nat)(hi:i≤3):
 reverse10 (N a i)+C i*T a*T a+11*T a+C i =
  110*T a*T a+2*C i*T a:=by
  let t:=T a
  let c:=C i
  let u:=10^a
  have ht:100≤t:=Tbound a
  have hc:19≤c∧c≤46:=c_range i hi
  have htu:t=100*u:=by unfold t T u;rw [Nat.pow_add,Nat.mul_comm]
  have hrev:=c_rev i hi
  have hR:=actual_reverse (w a i) (w_full a i hi).1 (w_full a i hi).2
  rw [num_w a i hi] at hR
  have hc1:=reverse_high_zeros 2 a c (by omega)
  have hc2:=reverse_high_zeros 2 a (2*c-1) (by omega)
  rw [show 2+a=a+2 by omega,hrev.1] at hc1
  rw [show 2+a=a+2 by omega,hrev.2.2] at hc2
  have hcomp:=reverse_complement (a+2) (2*c-1) (show 2*c-1<t by omega)
  rw [hc2] at hcomp
  change paddedReverse (a+2) (t-1-(2*c-1))+u*(111-2*c)+1=t at hcomp
  rw [show t-1-(2*c-1)=t-2*c by omega] at hcomp
  let v:=paddedReverse (a+2) (t-2*c)
  change v+u*(111-2*c)+1=t at hcomp
  simp only [w,backwards,scale,Nat.mul_one,Nat.zero_add,Nat.pow_one,show 10^(a+2)=t by rfl,show C i=c by rfl,show T a=t by rfl,hc1,Nat.one_mul] at hR
  have hr2:paddedReverse 2 (c-1)=100-c:=hrev.2.1
  rw [hr2] at hR
  change reverse10 (N a i)=100-c+100*v+t*100*(u*(110-c)) at hR
  have e1:t*100*(u*(110-c))=(110-c)*t*t:=by
    rw [show t*100*(u*(110-c))=(110-c)*t*(100*u) by ac_rfl,←htu]
  have e2:100*(u*(111-2*c))=(111-2*c)*t:=by
    rw [show 100*(u*(111-2*c))=(111-2*c)*(100*u) by ac_rfl,←htu]
  have h1:=congrArg (fun x:Nat=>100*x) hcomp
  simp only [Nat.mul_add,Nat.mul_one] at h1
  rw [e2] at h1
  have h2:=congrArg (fun x:Nat=>t*t*x) (show 110-c+c=110 by omega)
  have h3:=congrArg (fun x:Nat=>t*x) (show 111-2*c+2*c=111 by omega)
  change reverse10 (N a i)+c*t*t+11*t+c=110*t*t+2*c*t
  rw [hR,e1]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 h3 ⊢
  omega

theorem scale_clock (a i:Nat)(hi:i≤3):step (N a i)=S a:=by
  have hn:=N_balance a i hi
  have hr:=rev_N_balance a i hi
  have ht:=Tbound a
  have h1:11*T a≤110*T a*T a:=by
    have h:=Nat.mul_le_mul_left (11*T a) (show 1≤10*T a by omega)
    rw [show 110*T a*T a=(11*T a)*(10*T a) by
      calc _=(11*10)*T a*T a:=rfl
           _=_:=by ac_rfl]
    simpa only [Nat.mul_one] using h
  unfold step S
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,show 11*T a*(10*T a)=110*T a*T a by
    calc _=(11*10)*T a*T a:=by ac_rfl
         _=_:=rfl]
  omega

theorem kw_full (a:Nat):Bounded (kw a) ∧ Full (kw a):=by
  have ht:=Tbound a
  have hp:10^(a+3)=10*T a:=by simp [T,Nat.pow_succ,Nat.mul_comm]
  have h1:1<10^(a+3):=by rw [hp];omega
  have h2:10*T a-2<10^(a+3):=by rw [hp];omega
  have h3:10^(a+3-1)≤10*T a-2:=by
    change 10^(a+2)≤10*T a-2
    unfold T at *
    omega
  exact ⟨⟨h1,h2,trivial⟩,full_cons _ _ _ h1 (full_single _ _ (by omega) h3 h2)⟩

theorem num_kw (a:Nat):num (kw a)=Knext a:=by
  let t:=10*T a
  have ht:1≤t:=by have :=Tbound a;omega
  have h1:=congrArg (fun x:Nat=>t*x) (show t-2+2=t by have :=Tbound a;omega)
  have h2:2*t≤t*t:=by
    have hh:=Nat.mul_le_mul_left t (show 2≤t by have :=Tbound a;omega)
    simpa [Nat.mul_comm 2] using hh
  simp only [kw,num,Nat.mul_one,Nat.add_zero,show 10^(a+3)=t by simp [t,T,Nat.pow_succ,Nat.mul_comm],
    show 10*T a=t by rfl,Knext]
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_sub_right_distrib,Nat.one_mul]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h1 h2 ⊢
  omega

theorem Knext_clock (a:Nat):step (Knext a)=S a:=by
  let t:=T a
  have ht:100≤t:=Tbound a
  have hp:10^(a+3)=10*t:=by simp [t,T,Nat.pow_succ,Nat.mul_comm]
  have hb:=kw_full a
  have hr:=actual_reverse (kw a) hb.1 hb.2
  rw [num_kw] at hr
  have hrev:=reverse_high_zeros 1 (a+2) 1 (by decide)
  rw [show 1+(a+2)=a+3 by omega,reverse_one,show (1 : Nat)%10=1 by decide,Nat.mul_one] at hrev
  change paddedReverse (a+3) 1=t at hrev
  have hc:=reverse_complement (a+3) 1 (show 1<10^(a+3) by rw [hp];omega)
  rw [hrev,hp] at hc
  change paddedReverse (a+3) (10*t-1-1)+t+1=10*t at hc
  rw [show 10*t-1-1=10*t-2 by omega] at hc
  simp only [kw,backwards,scale,Nat.mul_one,Nat.zero_add,hp,hrev,show T a=t by rfl] at hr
  have hN:=num_kw a
  simp only [kw,num,Nat.mul_one,Nat.add_zero,hp,show T a=t by rfl] at hN
  have h1:=congrArg (fun x:Nat=>10*t*x) (show 10*t-2+2=10*t by omega)
  have hM:11*t≤110*t*t:=by
    have hh:=Nat.mul_le_mul_left (11*t) (show 1≤10*t by omega)
    rw [show 110*t*t=(11*t)*(10*t) by
      calc _=(11*10)*t*t:=rfl
           _=_:=by ac_rfl]
    simpa only [Nat.mul_one] using hh
  unfold step S
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,show 11*T a*(10*T a)=110*t*t by
    change 11*t*(10*t)=110*t*t
    calc _=(11*10)*t*t:=by ac_rfl
         _=_:=rfl]
  change Knext a+reverse10 (Knext a)=110*t*t-11*t
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at hr hN h1 hM ⊢
  omega

theorem widths (a i:Nat)(hi:i≤3):
 decimalLength (N a i)=2*(a+3) ∧ decimalLength (Knext a)=2*(a+3):=by
  have h1:=(w_full a i hi).2
  have h2:=(kw_full a).2
  have hw1:=Fusion196.PalHighTailAlias.width_from_bounds _ _ h1.1 h1.2.1 h1.2.2
  have hw2:=Fusion196.PalHighTailAlias.width_from_bounds _ _ h2.1 h2.2.1 h2.2.2
  rw [num_w a i hi] at hw1
  rw [num_kw] at hw2
  simp only [w,kw,width] at hw1 hw2
  exact ⟨hw1.trans (by omega),hw2.trans (by omega)⟩

theorem safe (a i:Nat)(hi:i≤3):
 ¬Palindrome (N a i) ∧ ¬Palindrome (Knext a):=by
  have ht:=Tbound a
  have hm:T a%10=0:=by unfold T;rw [Nat.pow_succ,Nat.mul_mod];simp
  have hS:S a%10=0:=by simp [S,Nat.mul_mod,hm]
  have hN:N a i%10=C i%10:=by
    rw [←num_w a i hi]
    simp [w,num,show 10^(a+2)=T a by rfl,Nat.mul_mod,Nat.add_mod,hm]
  have hK:Knext a%10=1:=by
    rw [←num_kw]
    simp [kw,num,show 10^(a+3)=10*T a by simp [T,Nat.pow_succ,Nat.mul_comm],Nat.mul_mod,Nat.add_mod,hm]
  constructor
  · intro hp
    unfold Palindrome at hp
    have he:=scale_clock a i hi
    unfold step at he
    rw [hp] at he
    have hh:=congrArg (fun x:Nat=>x%10) he
    change (N a i+N a i)%10=S a%10 at hh
    rw [Nat.add_mod,hN,hS] at hh
    have hc:i=0∨i=1∨i=2∨i=3:=by omega
    rcases hc with rfl|rfl|rfl|rfl <;> simp [C] at hh
  · intro hp
    unfold Palindrome at hp
    have he:=Knext_clock a
    unfold step at he
    rw [hp] at he
    have hh:=congrArg (fun x:Nat=>x%10) he
    change (Knext a+Knext a)%10=S a%10 at hh
    rw [Nat.add_mod,hK,hS] at hh
    contradiction

theorem diagonal_edge (a i:Nat)(hi:i≤3):
 step (N a i)=step (Knext a) ∧ ¬Palindrome (N a i) ∧ ¬Palindrome (Knext a) ∧
 decimalLength (N a i)=2*(a+3) ∧ decimalLength (Knext a)=2*(a+3):=by
  exact ⟨by rw [scale_clock a i hi,Knext_clock a], (safe a i hi).1,(safe a i hi).2,widths a i hi⟩
#print axioms diagonal_edge
#print axioms scale_clock
#print axioms Knext_clock
end Fusion196.ScaledSquareNext
