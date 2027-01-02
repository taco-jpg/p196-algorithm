import CompressedRankBridge
import P196.Foundations.Pal5ComplementAncestor
import P196.Foundations.PalHighTailAlias

/-! Exact finite cyclotomic same-component relay. No recurrence is asserted. -/
namespace Fusion196.CyclotomicSparseRelease
open Lychrel196 X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass DecimalDigits
open Fusion196.CompressedRankBridge
open Fusion196.Pal5ComplementAncestor (geom geom_add geom_power)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def T (a : Nat) := 10^a
def N (a d : Nat) := (T a*T a-1)*(T a*T a+d*T a+1)
def S (a : Nat) := 11*T a*(T a*(T a*T a)-1)
def w (a d : Nat) : List Block :=
  [(a,T a-1),(a,T a-d-1),(a,T a-1),(a,d-1),(1,1)]

theorem T_pos (a : Nat) : 0<T a := Nat.pow_pos (by decide)
theorem T_large (a : Nat) (ha:0<a) : 10≤T a :=
  Nat.pow_le_pow_right (by decide : 0<10) ha

theorem N_balance (a d : Nat) (_ha:0<a) (_hd:0<d) (_h9:d≤9) :
    N a d+d*T a+1=T a*T a*T a*T a+d*T a*T a*T a := by
  let z:=T a
  have hz:1≤z*z:=Nat.mul_pos (T_pos a) (T_pos a)
  have hh:=Nat.mul_le_mul_right (z*z+d*z+1) hz
  change (z*z-1)*(z*z+d*z+1)+d*z+1=z*z*z*z+d*z*z*z
  rw [Nat.mul_sub_right_distrib,Nat.one_mul]
  simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul,←Nat.mul_assoc] at hh ⊢
  rw [show z*z*d*z=d*z*z*z by ac_rfl] at hh ⊢
  omega

theorem num_w (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    num (w a d)=N a d := by
  let z:=T a
  have hz:10≤z:=T_large a ha
  have hn:=N_balance a d ha hd h9
  change N a d+d*z+1=z*z*z*z+d*z*z*z at hn
  have h0:z-1+1=z:=by omega
  have h1:z-d-1+d+1=z:=by omega
  have hd0:d-1+1=d:=by omega
  have h2:=congrArg (fun x:Nat=>z*x) h1
  change z*(z-d-1+d+1)=z*z at h2
  simp only [Nat.mul_add,Nat.mul_one] at h2
  have h3:=congrArg (fun x:Nat=>z*z*x) h0
  change z*z*(z-1+1)=z*z*z at h3
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have h4:=congrArg (fun x:Nat=>z*z*z*x) hd0
  change z*z*z*(d-1+1)=z*z*z*d at h4
  simp only [Nat.mul_add,Nat.mul_one] at h4
  simp only [w,num,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  change z-1+z*(z-d-1+z*(z-1+z*(d-1+z)))=N a d
  simp only [Nat.mul_add,←Nat.mul_assoc]
  rw [show z*d=d*z by ac_rfl] at h2
  rw [show z*z*z*d=d*z*z*z by ac_rfl] at h4
  omega

theorem full_w (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    Full (w a d) := by
  have hz:=T_large a ha
  unfold w
  refine full_cons _ _ _ (by change T a-1<T a;omega)
    (full_cons _ _ _ (by change T a-d-1<T a;omega)
      (full_cons _ _ _ (by change T a-1<T a;omega)
        (full_cons _ _ _ (by change d-1<T a;omega)
          (full_single _ _ (by decide) (by decide) (by decide)))))

theorem bound_w (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    Bounded (w a d) := by
  have hz:=T_large a ha
  change T a-1<T a ∧ T a-d-1<T a ∧ T a-1<T a ∧ d-1<T a ∧ 1<10 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by decide,trivial⟩

theorem scale10 (a : Nat) (ha:0<a) : 10*10^(a-1)=T a := by
  rw [Nat.mul_comm,T,←Nat.pow_succ,show (a-1).succ=a by omega]

theorem digit_reverse (a d : Nat) (ha:0<a) (hd:d≤9) :
    paddedReverse a d=d*10^(a-1) := by
  have he:=reverse_high_zeros 1 (a-1) d (by omega)
  rw [show 1+(a-1)=a by omega,reverse_one,Nat.mod_eq_of_lt (by omega : d<10)] at he
  simpa [Nat.mul_comm] using he

theorem n_rev (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    reverse10 (N a d) + d*T a*T a*T a + (11-d)*T a =
      10*T a*T a*T a*T a+1 := by
  have hz:=T_large a ha
  have he:=actual_reverse (w a d) (bound_w a d ha hd h9) (full_w a d ha hd h9)
  rw [num_w a d ha hd h9] at he
  have hc:=reverse_complement a d (by change d<T a;omega)
  rw [digit_reverse a d ha h9] at hc
  change paddedReverse a (T a-1-d)+d*10^(a-1)+1=T a at hc
  have hcd : T a-d-1=T a-1-d:=by omega
  simp only [w,backwards,scale,Nat.mul_one,Nat.zero_add,Nat.pow_one,reverse_one,Nat.reduceMod,show 10^a=T a by rfl,hcd] at he
  rw [show paddedReverse a (T a-1)=T a-1 by exact reverse_nines a,
      digit_reverse a (d-1) ha (by omega)] at he
  rw [he]
  let z:=T a
  let u:=10^(a-1)
  let v:=paddedReverse a (T a-1-d)
  have h10:10*u=z:=scale10 a ha
  change v+d*u+1=z at hc
  have h1:=congrArg (fun x:Nat=>10*z*z*x) hc
  change 10*z*z*(v+d*u+1)=10*z*z*z at h1
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:10*z*z*(d*u)=d*z*z*z:=by rw [←h10];ac_rfl
  rw [h2] at h1
  have h3:10*((d-1)*u)=(d-1)*z:=by rw [←h10];ac_rfl
  have h4:10*z*(z-1)=10*z*z-10*z:=by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have h5:10*z*z*z*(z-1)=10*z*z*z*z-10*z*z*z:=by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have hx:0<z:=by omega
  have hle1:10*z≤10*z*z:=by simpa using Nat.mul_le_mul_left (10*z) (show 1≤z by omega)
  have hle2:10*z*z*z≤10*z*z*z*z:=by simpa using Nat.mul_le_mul_left (10*z*z*z) (show 1≤z by omega)
  change 1+10*((d-1)*u)+z*10*(z-1)+z*(z*10)*v+z*(z*(z*10))*(z-1)+d*z*z*z+(11-d)*z=10*z*z*z*z+1
  rw [h3,show z*10*(z-1)=10*z*(z-1) by ac_rfl,h4,
      show z*(z*10)*v=10*z*z*v by ac_rfl,
      show z*(z*(z*10))*(z-1)=10*z*z*z*(z-1) by ac_rfl,h5]
  have hh:(d-1)*z+(11-d)*z=10*z:=by rw [←Nat.add_mul,show d-1+(11-d)=10 by omega]
  omega

theorem clock (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    step (N a d)=S a := by
  have hN:=N_balance a d ha hd h9
  have hR:=n_rev a d ha hd h9
  have hh:(11-d)*T a+d*T a=11*T a:=by rw [←Nat.add_mul,show 11-d+d=11 by omega]
  unfold step S
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,show 11*T a*(T a*(T a*T a))=11*T a*T a*T a*T a by ac_rfl]
  have hpos:11*T a≤11*T a*T a*T a*T a:=by
    have h:=Nat.mul_le_mul_left (11*T a) (show 1≤T a*(T a*T a) by exact Nat.mul_pos (T_pos a) (Nat.mul_pos (T_pos a) (T_pos a)))
    simpa [←Nat.mul_assoc] using h
  have hp:T a*T a*T a*T a+10*T a*T a*T a*T a=11*T a*T a*T a*T a:=by rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul,show T a+10*T a=11*T a by omega]
  omega

theorem N_width (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    decimalLength (N a d)=4*a+1 := by
  have hf:=full_w a d ha hd h9
  have h:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  rw [num_w a d ha hd h9] at h
  simp only [w,width] at h
  omega

theorem N_safe (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    ¬Palindrome (N a d) := by
  have hT:T a%10=0:=by unfold T;rw [show a=(a-1).succ by omega,Nat.pow_succ,Nat.mul_mod];simp
  have hu:N a d%10=9:=by rw [←num_w a d ha hd h9];simp [w,num,show 10^a=T a by rfl,Nat.add_mod,Nat.mul_mod,hT,show (T a-1)%10=9 by have :=T_large a ha;omega]
  have hS:S a%10=0:=by simp [S,Nat.mul_mod,hT]
  intro hp;unfold Palindrome at hp
  have h:=clock a d ha hd h9
  unfold step at h;rw [hp] at h
  have he:=congrArg (fun x:Nat=>x%10) h
  change (N a d+N a d)%10=S a%10 at he
  simp [Nat.add_mod,hu,hS] at he

theorem source_family (a d : Nat) (ha:0<a) (hd:0<d) (h9:d≤9) :
    step (N a d)=step (N a 1) ∧ ¬Palindrome (N a d) ∧ decimalLength (N a d)=4*a+1 :=
  ⟨by rw [clock a d ha hd h9,clock a 1 ha (by decide) (by decide)],N_safe a d ha hd h9,N_width a d ha hd h9⟩

def M3 (a : Nat) := T a*(T a*T a)-1
def Z9 (a : Nat) := T a*M3 a

theorem M3_eq (a : Nat) : M3 a=10^(3*a)-1 := by
  unfold M3 T
  rw [←Nat.pow_add,←Nat.pow_add,show a+(a+a)=3*a by omega]

theorem pal9_clock (a : Nat) (ha:0<a) : step (Z9 a)=N a 1 := by
  have hp:0<3*a:=by omega
  have hM:M3 a<10^(3*a):=by rw [M3_eq];have :=Nat.pow_pos (a:=10) (n:=3*a) (by decide);omega
  have hL:10^(3*a-1)≤M3 a:=by rw [M3_eq,show 10^(3*a)=10^(3*a-1)*10 by rw [←Nat.pow_succ,show (3*a-1).succ=3*a by omega]];have :=Nat.pow_pos (a:=10) (n:=3*a-1) (by decide);omega
  have hf:=full_cons a 0 [(3*a,M3 a)] (Nat.pow_pos (by decide)) (full_single _ _ hp hL hM)
  have hr:=actual_reverse [(a,0),(3*a,M3 a)] (by exact ⟨Nat.pow_pos (by decide),hM,trivial⟩) hf
  have hnum:num [(a,0),(3*a,M3 a)]=Z9 a:=by simp [num,Z9,T]
  rw [hnum] at hr
  simp [backwards,scale,reverse_zero,M3_eq,reverse_nines] at hr
  unfold step
  rw [hr,←M3_eq]
  have hN:=N_balance a 1 ha (by decide) (by decide)
  simp only [Nat.one_mul] at hN
  unfold Z9 M3
  simp only [Nat.mul_sub_left_distrib,Nat.mul_one]
  have he:T a*(T a*(T a*T a))=T a*T a*T a*T a:=by ac_rfl
  have he2:T a*(T a*T a)=T a*T a*T a:=by ac_rfl
  rw [he,he2]
  have ht:T a≤T a*T a*T a*T a:=by
    have h:=Nat.mul_le_mul_left (T a) (show 1≤T a*(T a*T a) by exact Nat.mul_pos (T_pos a) (Nat.mul_pos (T_pos a) (T_pos a)))
    simpa [←Nat.mul_assoc] using h
  have ht2:1≤T a*T a*T a:=Nat.mul_pos (Nat.mul_pos (T_pos a) (T_pos a)) (T_pos a)
  omega

theorem source9_safe (a : Nat) (ha:0<a) : ¬Palindrome (Z9 a) := by
  have hT:T a%10=0:=by unfold T;rw [show a=(a-1).succ by omega,Nat.pow_succ,Nat.mul_mod];simp
  have hZ:Z9 a%10=0:=by simp [Z9,Nat.mul_mod,hT]
  have hN:N a 1%10=9:=by rw [←num_w a 1 ha (by decide) (by decide)];simp [w,num,show 10^a=T a by rfl,Nat.add_mod,Nat.mul_mod,hT,show (T a-1)%10=9 by have :=T_large a ha;omega]
  intro hp;unfold Palindrome at hp
  have h:=pal9_clock a ha
  unfold step at h;rw [hp] at h
  have he:=congrArg (fun x:Nat=>x%10) h
  change (Z9 a+Z9 a)%10=N a 1%10 at he
  simp [Nat.add_mod,hZ,hN] at he


def sw (a : Nat) : List Block := [(a,0),(3*a+1,10^(3*a)-11),(1,1)]

theorem S_word (a : Nat) (ha:0<a) : num (sw a)=S a := by
  have h:11≤10^(3*a):=by
    have hh:10^2≤10^(3*a):=Nat.pow_le_pow_right (by decide : 0<10) (by omega)
    omega
  have hR:10^(3*a)=T a*(T a*T a):=by unfold T;rw [←Nat.pow_add,←Nat.pow_add,show a+(a+a)=3*a by omega]
  unfold sw S
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.zero_add,Nat.pow_succ]
  rw [hR,show 10^a=T a by rfl]
  have hP:11≤T a*(T a*T a):=by rw [←hR];exact h
  rw [show T a*(T a*T a)-11+T a*(T a*T a)*10=11*(T a*(T a*T a)-1) by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm (T a*(T a*T a)) 10]
      omega]
  ac_rfl

theorem S_full (a : Nat) (_ha:0<a) : Full (sw a) := by
  unfold sw
  refine full_cons _ _ _ (Nat.pow_pos (by decide)) (full_cons _ _ _ ?_ (full_single _ _ (by decide) (by decide) (by decide)))
  rw [Nat.pow_succ]
  have hh:0<10^(3*a):=Nat.pow_pos (by decide)
  omega

theorem S_width (a : Nat) (ha:0<a) : decimalLength (S a)=4*a+2 := by
  have hf:=S_full a ha
  have h:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  rw [S_word a ha] at h
  simp only [sw,width] at h
  omega

theorem S_safe (a : Nat) (ha:0<a) : ¬Palindrome (S a) := by
  have hh:10^(3*a)-11<10^(3*a+1):=by rw [Nat.pow_succ];have :=Nat.pow_pos (a:=10) (n:=3*a) (by decide);omega
  have hr:=actual_reverse (sw a) (by exact ⟨Nat.pow_pos (by decide),hh,by decide,trivial⟩) (S_full a ha)
  rw [S_word a ha] at hr
  simp only [sw,backwards,scale,reverse_zero,reverse_one,Nat.reduceMod,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.pow_one] at hr
  have hu:S a%10=0:=by
    have hT:T a%10=0:=by unfold T;rw [show a=(a-1).succ by omega,Nat.pow_succ,Nat.mul_mod];simp
    simp [S,Nat.mul_mod,hT]
  intro hp;unfold Palindrome at hp
  rw [hp] at hr
  have hm:=congrArg (fun n:Nat=>n%10) hr
  simp [hu,Nat.add_mod,Nat.mul_mod] at hm

def a0 (k : Nat) := 2*k+1
def r0 (k : Nat) := 4*k+1
def U (k : Nat) := 100^k
def G (k : Nat) := geom 100 k
def R (k : Nat) := 10^(r0 k)
def X (k : Nat) := T (a0 k)-1+T (a0 k)*(90*G k)
def Y (k : Nat) := 9*G k+U k*(T (a0 k)-1)
def P (k : Nat) := Y k+R k*(9+10*X k)

theorem U_G (k : Nat) : 99*G k+1=U k := geom_power 100 k (by decide)
theorem U_eq (k : Nat) : U k=10^(2*k) := by unfold U;rw [Nat.pow_mul]
theorem T_U (k : Nat) : T (a0 k)=10*U k := by unfold T a0;rw [Nat.pow_succ,←U_eq,Nat.mul_comm]
theorem R_U (k : Nat) : R k=U k*T (a0 k) := by unfold R T r0 a0;rw [U_eq,←Nat.pow_add];congr 1;omega
theorem R_T (k : Nat) : 10*R k=T (a0 k)*T (a0 k) := by rw [R_U,T_U];ac_rfl

theorem rev_alt (k : Nat) : paddedReverse (2*k) (90*G k)=9*G k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hG:G (k+1)=G k+100^k:=geom_add 100 k
    have h0:90*G k<10^(2*k):=by rw [←U_eq];have :=U_G k;omega
    have hnum:90*G (k+1)=90+10^2*(90*G k):=by
      unfold G;rw [geom];simp only [Nat.mul_add,Nat.mul_one,Nat.reducePow];ac_rfl
    rw [show 2*(k+1)=2+2*k by omega,hnum,reverse_blocks 2 (2*k) 90 _ (by decide) h0,ih,
      show paddedReverse 2 90=9 by decide,←U_eq,hG,Nat.mul_add,Nat.mul_comm (U k) 9]
    rfl

theorem X_rev (k : Nat) : paddedReverse (r0 k) (X k)=Y k := by
  have hG:=U_G k
  have hU:0<U k:=Nat.pow_pos (by decide)
  have h0:90*G k<10^(2*k):=by rw [←U_eq];omega
  unfold X
  rw [show r0 k=a0 k+2*k by unfold r0 a0;omega]
  change paddedReverse (a0 k+2*k) (10^(a0 k)-1+10^(a0 k)*(90*G k))=_
  rw [reverse_blocks (a0 k) (2*k) _ _ (by have :=Nat.pow_pos (a:=10) (n:=a0 k) (by decide);omega) h0,
      rev_alt,reverse_nines,←U_eq]
  rfl

theorem XY_balances (k : Nat) :
    11*X k+11=T (a0 k)*T (a0 k)+T (a0 k) ∧
    11*Y k+T (a0 k)+1=11*R k := by
  have hg:=U_G k
  have hp:0<U k:=Nat.pow_pos (by decide)
  have hmul:=congrArg (fun n:Nat=>100*U k*n) hg
  change 100*U k*(99*G k+1)=100*U k*U k at hmul
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  unfold X Y
  rw [R_U,T_U]
  have hsub:10*U k-1+1=10*U k:=by omega
  have hX:11*(10*U k-1+10*U k*(90*G k))+11=
    11*(10*U k)+100*U k*(99*G k):=by
    simp only [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_one]
    have he:11*(10*U k*(90*G k))=100*U k*(99*G k):=by rw [show 99*G k=9*11*G k by omega];ac_rfl
    rw [he];omega
  rw [hX]
  have hY:11*(9*G k+U k*(10*U k-1))+10*U k+1=
      99*G k+11*U k*(10*U k)-11*U k+10*U k+1:=by
    simp only [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_one]
    rw [show 11*U k*(10*U k)=11*(10*U k*U k) by ac_rfl,
      show 11*(U k*(10*U k))=11*(10*U k*U k) by ac_rfl,
      show 11*(9*G k)=99*G k by omega]
    have hle:11*U k≤11*(10*U k*U k):=by
      have h:=Nat.mul_le_mul_left (11*U k) (show 1≤10*U k by omega);simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
    omega
  rw [hY,show 11*U k*(10*U k)=110*(U k*U k) by ac_rfl,
      show 11*(U k*(10*U k))=110*(U k*U k) by ac_rfl,
      show (10*U k)*(10*U k)=100*(U k*U k) by ac_rfl]
  rw [show 100*U k*U k=100*(U k*U k) by ac_rfl] at hmul
  have hle:11*U k≤110*(U k*U k):=by
    have h:=Nat.mul_le_mul_left (U k) (show 11≤110*U k by omega)
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  omega

theorem X_bounds (k : Nat) : 10^(r0 k-1)≤X k ∧ X k<R k := by
  let z:=U k*U k
  have hz:0<z:=Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hR:R k=10*z:=by rw [R_U,T_U];unfold z;ac_rfl
  have h:= (XY_balances k).1
  rw [←R_T,hR,T_U] at h
  have h1:11*X k+11=100*z+10*U k:=by simpa only [show 10*(10*z)=100*z by omega] using h
  have hU:0<U k:=Nat.pow_pos (by decide)
  have hle:U k≤z:=by
    unfold z
    have hh:=Nat.mul_le_mul_left (U k) (show 1≤U k by omega)
    simpa using hh
  have hp:10^(r0 k-1)=z:=by unfold r0 z;rw [show 4*k+1-1=2*k+2*k by omega,Nat.pow_add,←U_eq]
  rw [hp,hR]
  omega

theorem P_rev (k : Nat) : reverse10 (P k)=P k := by
  have hx:=X_bounds k
  have hy:Y k<R k:=by rw [←X_rev];exact paddedReverse_lt _ _
  have h:=ordinary_reverse_three_blocks (r0 k) 1 (r0 k) (Y k) 9 (X k)
    hy (by decide) hx.2 (by unfold r0;omega) hx.1
  change reverse10 (P k)=paddedReverse (r0 k) (X k)+R k*(paddedReverse 1 9+10*paddedReverse (r0 k) (Y k)) at h
  rw [X_rev,reverse_one,show (9:Nat)%10=9 by decide,←X_rev,reverse_involution _ _ hx.2,X_rev] at h
  exact h

theorem P_full (k : Nat) : Full [(r0 k,Y k),(1,9),(r0 k,X k)] := by
  have hx:=X_bounds k
  have hy:Y k<R k:=by rw [←X_rev];exact paddedReverse_lt _ _
  exact full_cons _ _ _ hy (full_cons _ _ _ (by decide) (full_single _ _ (by unfold r0;omega) hx.1 hx.2))

theorem P_num (k : Nat) : num [(r0 k,Y k),(1,9),(r0 k,X k)]=P k := by simp [num,P,R]

theorem P_factor (k : Nat) : 11*P k=N (a0 k) 1 := by
  have hx:11*X k+11=T (a0 k)*T (a0 k)+T (a0 k):=(XY_balances k).1
  have hy:11*Y k+T (a0 k)+1=11*R k:=(XY_balances k).2
  have hN:=N_balance (a0 k) 1 (by unfold a0;omega) (by decide) (by decide)
  simp only [Nat.one_mul] at hN
  let z:=T (a0 k)
  let r:=R k
  have hr:10*r=z*z:=R_T k
  change 11*X k+11=z*z+z at hx
  change 11*Y k+z+1=11*r at hy
  change N (a0 k) 1+z+1=z*z*z*z+z*z*z at hN
  have hm:=congrArg (fun n:Nat=>10*r*n) hx
  change 10*r*(11*X k+11)=10*r*(z*z+z) at hm
  simp only [Nat.mul_add] at hm
  rw [hr] at hm
  have h1: (z*z)*(11*X k)=11*r*(10*X k):=by rw [←hr];ac_rfl
  have h2:z*z*11=110*r:=by rw [←hr];omega
  rw [h1,h2] at hm
  change 11*r*(10*X k)+110*r=z*z*(z*z)+z*z*z at hm
  rw [show z*z*(z*z)=z*z*z*z by ac_rfl] at hm
  unfold P
  change 11*(Y k+r*(9+10*X k))=N (a0 k) 1
  simp only [Nat.mul_add]
  rw [show 11*(r*9)=99*r by omega,show 11*(r*(10*X k))=11*r*(10*X k) by ac_rfl]
  omega

theorem P_clock (k : Nat) : step (10*P k)=N (a0 k) 1 := by
  let xs:List Block:=[(r0 k,Y k),(1,9),(r0 k,X k)]
  have hf:Full xs:=P_full k
  have hb:P k<10^(width xs):=by rw [←P_num];exact hf.2.2
  have hp:0<width xs:=hf.1
  have hF:=full_cons 1 0 xs (by decide) hf
  have hBound:Bounded xs:=by
    have hx:=X_bounds k
    have hy:Y k<R k:=by rw [←X_rev];exact paddedReverse_lt _ _
    exact ⟨hy,by decide,hx.2,trivial⟩
  have hr:=actual_reverse ((1,0)::xs) (by exact ⟨by decide,hBound⟩) hF
  have hnum:num ((1,0)::xs)=10*P k:=by simp [num,xs,P,R]
  rw [hnum] at hr
  simp only [backwards,reverse_one,Nat.zero_mod,Nat.mul_zero,Nat.add_zero] at hr
  have he:paddedReverse (width xs) (P k)=backwards xs:=by rw [←P_num];exact padded_num xs hBound
  have hc:reverse10 (P k)=paddedReverse (width xs) (P k):=by
    apply reverse_canonical _ _ hp _ hb
    rw [←P_num];exact hf.2.1
  rw [←he,←hc,P_rev] at hr
  unfold step
  rw [hr,show 10*P k+P k=11*P k by omega,P_factor]

theorem P_safe (k : Nat) : ¬Palindrome (10*P k) := by
  intro hp;unfold Palindrome at hp
  have h:=P_clock k;unfold step at h;rw [hp] at h
  have hm:=congrArg (fun n:Nat=>n%10) h
  change (10*P k+10*P k)%10=N (a0 k) 1%10 at hm
  have hT:T (a0 k)%10=0:=by unfold T a0;rw [Nat.pow_succ,Nat.mul_mod];simp
  have hn:N (a0 k) 1%10=9:=by
    rw [←num_w (a0 k) 1 (by unfold a0;omega) (by decide) (by decide)]
    simp [w,num,show 10^(a0 k)=T (a0 k) by rfl,Nat.add_mod,Nat.mul_mod,hT,
      show (T (a0 k)-1)%10=9 by have :=T_large (a0 k) (by unfold a0;omega);omega]
  simp [Nat.add_mod,Nat.mul_mod,hn] at hm


theorem P_width (k : Nat) : decimalLength (10*P k)=4*a0 k := by
  let xs:List Block:=[(r0 k,Y k),(1,9),(r0 k,X k)]
  have hf:Full ((1,0)::xs):=full_cons _ _ _ (by decide) (P_full k)
  have h:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  have he:num ((1,0)::xs)=10*P k:=by simp [num,xs,P,R]
  rw [he] at h
  simp only [xs,width,r0,a0] at h ⊢
  omega

theorem Z9_width (a : Nat) (ha:0<a) : decimalLength (Z9 a)=4*a := by
  have hM:M3 a<10^(3*a):=by rw [M3_eq];have :=Nat.pow_pos (a:=10) (n:=3*a) (by decide);omega
  have hL:10^(3*a-1)≤M3 a:=by
    rw [M3_eq,show 10^(3*a)=10^(3*a-1)*10 by rw [←Nat.pow_succ,show (3*a-1).succ=3*a by omega]]
    have :=Nat.pow_pos (a:=10) (n:=3*a-1) (by decide);omega
  have hf:=full_cons a 0 [(3*a,M3 a)] (Nat.pow_pos (by decide)) (full_single _ _ (by omega) hL hM)
  have h:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  have hnum:num [(a,0),(3*a,M3 a)]=Z9 a:=by simp [num,Z9,T]
  rw [hnum] at h
  simp only [width] at h
  omega

theorem N_two_factor (a : Nat) : N a 2=(T a-1)*(T a+1)^3 := by
  let z:=T a
  have hz:0<z:=T_pos a
  have hl:z≤z*z:=by simpa using Nat.mul_le_mul_left z (show 1≤z by omega)
  have he:z*z-1=(z-1)*(z+1):=by
    rw [Nat.mul_sub_right_distrib,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega
  have hp:z*z+2*z+1=(z+1)*(z+1):=by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul];omega
  change (z*z-1)*(z*z+2*z+1)=(z-1)*(z+1)^3
  rw [he,hp,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem release (a d : Nat) (ha:1<a) :
    (T a*T a-1)∣N a d ∧ M3 a∣S a ∧ ¬(T a*T a-1)∣S a := by
  refine ⟨⟨T a*T a+d*T a+1,rfl⟩,⟨11*T a,by unfold S M3;ac_rfl⟩,?_⟩
  let z:=T a
  let m:=z*z-1
  have hz:100≤z:=Nat.pow_le_pow_right (by decide : 0<10) ha
  have hp:0<z*z:=Nat.mul_pos (T_pos a) (T_pos a)
  have hr:z*z=m+1:=by unfold m;omega
  have hR:z*(z*z)-1=m*z+(z-1):=by rw [hr,Nat.mul_add,Nat.mul_one,show z*m=m*z by ac_rfl];omega
  have hs:S a=m*(11*z*z)+11*z*(z-1):=by
    unfold S
    change 11*z*(z*(z*z)-1)=_
    rw [hR,Nat.mul_add,show 11*z*(m*z)=m*(11*z*z) by ac_rfl]
  have hd:z*(z-1)+(z-1)=m:=by
    unfold m
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have h:=Nat.mul_le_mul_left z (show 1≤z by omega)
    rw [Nat.mul_one] at h
    omega
  have hh:=congrArg (fun n:Nat=>11*n) hd
  change 11*(z*(z-1)+(z-1))=11*m at hh
  rw [Nat.mul_add,show 11*(z*(z-1))=11*z*(z-1) by ac_rfl] at hh
  have hsum:S a+11*(z-1)=m*(11*z*z+11):=by rw [hs,Nat.mul_add,show m*11=11*m by ac_rfl];omega
  have hlt:11*(z-1)<m:=by
    unfold m
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have hle:100*z≤z*z:=Nat.mul_le_mul_right z hz
    omega
  have hn:0<11*(z-1):=by omega
  intro hm
  change m∣S a at hm
  have hsdiv:m∣S a+11*(z-1):=⟨11*z*z+11,hsum⟩
  have hdiv:=Nat.dvd_sub hsdiv hm
  rw [show S a+11*(z-1)-S a=11*(z-1) by omega] at hdiv
  have hmod:=Nat.dvd_iff_mod_eq_zero.mp hdiv
  rw [Nat.mod_eq_of_lt hlt] at hmod
  omega

theorem all_links (k d : Nat) (hk:0<k) (hd:0<d) (h9:d≤9) :
    step (10*P k)=N (a0 k) 1 ∧ step (Z9 (a0 k))=N (a0 k) 1 ∧
    step (N (a0 k) d)=S (a0 k) ∧ step (N (a0 k) 1)=S (a0 k) ∧
    ¬Palindrome (10*P k) ∧ ¬Palindrome (Z9 (a0 k)) ∧
    ¬Palindrome (N (a0 k) d) ∧ ¬Palindrome (N (a0 k) 1) ∧ ¬Palindrome (S (a0 k)) ∧
    decimalLength (10*P k)=4*a0 k ∧ decimalLength (Z9 (a0 k))=4*a0 k ∧
    decimalLength (N (a0 k) d)=4*a0 k+1 ∧ decimalLength (S (a0 k))=4*a0 k+2 ∧
    (T (a0 k)*T (a0 k)-1)∣N (a0 k) d ∧ M3 (a0 k)∣S (a0 k) ∧
    ¬(T (a0 k)*T (a0 k)-1)∣S (a0 k) := by
  have ha:1<a0 k:=by unfold a0;omega
  exact ⟨P_clock k,pal9_clock _ (by omega),clock _ _ (by omega) hd h9,
    clock _ 1 (by omega) (by decide) (by decide),P_safe k,source9_safe _ (by omega),
    N_safe _ _ (by omega) hd h9,N_safe _ 1 (by omega) (by decide) (by decide),S_safe _ (by omega),
    P_width k,Z9_width _ (by omega),N_width _ _ (by omega) hd h9,S_width _ (by omega),
    (release (a0 k) d ha).1,(release (a0 k) d ha).2.1,(release (a0 k) d ha).2.2⟩


#print axioms all_links
#print axioms N_two_factor
#print axioms P_factor
#print axioms P_clock
#print axioms P_safe
#print axioms S_safe
#print axioms S_width
#print axioms pal9_clock
#print axioms source_family
end Fusion196.CyclotomicSparseRelease