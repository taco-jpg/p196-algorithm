import CompressedRankBridge
import P196.Foundations.PalHighTailAlias

/-! Aligned mixed-cap reversal at common precision offset two.
Finite coalescent amplitude and scale resets; no rank renewal is asserted. -/
namespace Fusion196.AlignedResidualReset
open Lychrel196 X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
open Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def T (p : Nat) := 10^(p+1)
def H (p : Nat) := 10^p
def N (p A B : Nat) := (T p*T p-1)*(A*(T p*T p+1)-B*H p)
def D (d : Nat) := 10^d
def cap (d a : Nat) := D d-paddedReverse d (a-1)
def w (p d A B : Nat) : List Block :=
  [(p,H p-A),(2*(p+1),B-1),(p+2,10*T p-B),(d,A-1)]

theorem TH (p : Nat) : 10*H p=T p := by simp [T,H,Nat.pow_succ,Nat.mul_comm]
theorem T_pos (p : Nat) : 0<T p := Nat.pow_pos (by decide)
theorem H_pos (p : Nat) : 0<H p := Nat.pow_pos (by decide)
theorem T_large (p : Nat) : 10≤T p := by unfold T; exact Nat.pow_le_pow_right (by decide : 0<10) (show 1≤p+1 by omega)
theorem h2T (p : Nat) : 10^(2*(p+1))=T p*T p := by
  unfold T
  calc 10^(2*(p+1))=10^((p+1)+(p+1)):=by congr 1;omega
       _=_ := Nat.pow_add _ _ _
theorem h1T (p : Nat) : 10^(p+2)=10*T p := by unfold T;rw [show p+2=(p+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem N_balance (p A B : Nat) (ha:0<A) (hb:B≤10*T p) :
    N p A B+B*H p*T p*T p+A=A*T p*T p*T p*T p+B*H p := by
  let t:=T p
  let r:=H p
  have ht:0<t:=T_pos p
  have hr:10*r=t:=TH p
  change (t*t-1)*(A*(t*t+1)-B*r)+B*r*t*t+A=A*t*t*t*t+B*r
  have hBR:B*r≤t*t:=by
    have h:=Nat.mul_le_mul_right r hb
    change B*r≤10*t*r at h
    rw [show 10*t*r=t*(10*r) by ac_rfl,hr] at h
    exact h
  have hA:t*t+1≤A*(t*t+1):=by simpa using Nat.mul_le_mul_right (t*t+1) (show 1≤A by omega)
  have hle:B*r≤A*(t*t+1):=by omega
  let V:=A*(t*t+1)-B*r
  have hV:V+B*r=A*(t*t+1):=by unfold V;omega
  have hmul:=congrArg (fun n:Nat=>t*t*n) hV
  change t*t*(V+B*r)=t*t*(A*(t*t+1)) at hmul
  simp only [Nat.mul_add,Nat.mul_one] at hmul hV
  rw [show t*t*(B*r)=B*r*t*t by ac_rfl,
      show t*t*(A*(t*t))=A*t*t*t*t by ac_rfl,
      show t*t*A=A*(t*t) by ac_rfl] at hmul
  change (t*t-1)*V+B*r*t*t+A=_
  rw [Nat.mul_sub_right_distrib,Nat.one_mul]
  have ht2:1≤t*t:=Nat.mul_pos ht ht
  have hle2:V≤t*t*V:=by simpa using Nat.mul_le_mul_right V ht2
  omega

theorem w_num (p d A B : Nat) (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p) :
    num (w p d A B)=N p A B := by
  let t:=T p
  let r:=H p
  have hr:10*r=t:=TH p
  have hN:=N_balance p A B ha (by omega)
  change N p A B+B*r*t*t+A=A*t*t*t*t+B*r at hN
  simp only [w,num,Nat.mul_zero,Nat.add_zero,h2T,h1T,show 10^p=H p by rfl]
  change r-A+r*(B-1+t*t*(10*t-B+10*t*(A-1)))=N p A B
  have he:10*t-B+10*t*(A-1)=10*t*A-B:=by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have h:=Nat.mul_le_mul_left (10*t) (show 1≤A by omega);rw [Nat.mul_one] at h
    omega
  rw [he]
  have h1:=Nat.mul_le_mul_left (r*t*t) (show B≤10*t*A by
    have hh:=Nat.mul_le_mul_left (10*t) (show 1≤A by omega);rw [Nat.mul_one] at hh;omega)
  have h2:r*(B-1)=r*B-r:=by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have h3:r≤r*B:=by simpa using Nat.mul_le_mul_left r (show 1≤B by omega)
  simp only [Nat.mul_add,←Nat.mul_assoc]
  rw [h2,Nat.mul_sub_left_distrib]
  rw [show r*t*t*(10*t*A)=A*t*t*t*t by
    calc _=A*(10*r)*t*t*t := by ac_rfl
         _=_ := by rw [hr],
      show r*t*t*B=B*r*t*t by ac_rfl,show r*B=B*r by ac_rfl]
  rw [show r*t*t*B=B*r*t*t by ac_rfl,
      show r*t*t*(10*t*A)=A*t*t*t*t by
        calc _=A*(10*r)*t*t*t := by ac_rfl
             _=_ := by rw [hr]] at h1
  rw [Nat.mul_comm r B] at h3
  omega

theorem full_w (p d A B : Nat) (ha:0<A) (haR:A<H p)
    (hb:0<B) (hbT:B<10*T p) (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d)
    (hB:B-1<10^(2*(p+1))) : Full (w p d A B) := by
  unfold w
  exact full_cons _ _ _ (by change H p-A<H p;omega)
    (full_cons _ _ _ hB (full_cons _ _ _ (by rw [h1T];omega) (full_single _ _ hd hlo hhi)))

theorem align_reverse (p d A B : Nat)
    (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p)
    (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d) (hguard:d≤p)
    (hB:B-1<10^(d+2)) :
    reverse10 (N p A B)=N p (cap d A) (cap (d+2) B) := by
  have hd2:d+2≤p+2:=by omega
  have hB2:B-1<10^(2*(p+1)):=Nat.lt_of_lt_of_le hB
    (Nat.pow_le_pow_right (by decide : 0<10) (by omega))
  have hF:=full_w p d A B ha haR hb hbT hd hlo hhi hB2
  have hbound:Bounded (w p d A B):=by
    change H p-A<H p ∧ B-1<10^(2*(p+1)) ∧ 10*T p-B<10^(p+2) ∧ A-1<10^d ∧ True
    exact ⟨by omega,hB2,by rw [h1T];omega,hhi,trivial⟩
  have hr:=actual_reverse (w p d A B) hbound hF
  rw [w_num p d A B ha haR hb hbT] at hr
  let t:=T p
  let r:=H p
  let z:=10^d
  let a:=paddedReverse d (A-1)
  let b:=paddedReverse (d+2) (B-1)
  let ac:=cap d A
  let bc:=cap (d+2) B
  have hz:0<z:=Nat.pow_pos (by decide)
  have ht:0<t:=T_pos p
  have htr:10*r=t:=TH p
  have haz:a<z:=paddedReverse_lt _ _
  have hbz:b<100*z:=by unfold b z;have hh:=paddedReverse_lt (d+2) (B-1);rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm] at hh;exact hh
  have hac:ac+a=z:=by unfold ac cap D;omega
  have hbc:bc+b=100*z:=by unfold bc cap D;rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm];omega
  have hApos:0<ac:=by omega
  have hBpos:0<bc:=by omega
  have hBcap:bc≤10*t:=by
    have hh:=Nat.pow_le_pow_right (by decide : 0<10) hd2
    have he:100*z=10^(d+2):=by unfold z;rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm]
    rw [←he,h1T] at hh
    change 100*z≤10*t at hh
    omega
  have hNb:=N_balance p ac bc hApos hBcap
  change N p ac bc+bc*r*t*t+ac=ac*t*t*t*t+bc*r at hNb
  have hca:=reverse_complement p (A-1) (by change A-1<r;omega)
  rw [show 10^p-1-(A-1)=H p-A by unfold H;omega] at hca
  have hpadA:paddedReverse p (A-1)=10^(p-d)*a:=by
    have h:=reverse_high_zeros d (p-d) (A-1) hhi
    rw [show d+(p-d)=p by omega] at h
    exact h
  rw [hpadA] at hca
  change paddedReverse p (r-A)+10^(p-d)*a+1=r at hca
  have hcb:=reverse_complement (p+2) (B-1) (by rw [h1T];omega)
  rw [show 10^(p+2)-1-(B-1)=10*T p-B by rw [h1T];omega] at hcb
  have hpB:paddedReverse (p+2) (B-1)=10^(p-d)*b:=by
    have h:=reverse_high_zeros (d+2) (p-d) (B-1) hB
    rw [show d+2+(p-d)=p+2 by omega] at h
    exact h
  rw [hpB,h1T] at hcb
  change paddedReverse (p+2) (10*t-B)+10^(p-d)*b+1=10*t at hcb
  have hp2:paddedReverse (2*(p+1)) (B-1)=10^(2*p-d)*b:=by
    have h:=reverse_high_zeros (d+2) (2*p-d) (B-1) hB
    rw [show d+2+(2*p-d)=2*(p+1) by omega] at h
    exact h
  have hpow:z*10^(p-d)=r:=by unfold z r H;rw [←Nat.pow_add,show d+(p-d)=p by omega]
  have hpow2:z*10^(2*p-d)=r*r:=by unfold z r H;rw [←Nat.pow_add,←Nat.pow_add,show d+(2*p-d)=p+p by omega]
  let v:=paddedReverse p (r-A)
  let wB:=paddedReverse (p+2) (10*t-B)
  have hlow:=congrArg (fun n:Nat=>z*10*t*t*t*n) hca
  change z*10*t*t*t*(v+10^(p-d)*a+1)=z*10*t*t*t*r at hlow
  simp only [Nat.mul_add,Nat.mul_one] at hlow
  rw [show z*10*t*t*t*(10^(p-d)*a)=a*r*10*t*t*t by rw [←hpow];ac_rfl,
      show z*10*t*t*t*r=z*(10*r)*t*t*t by ac_rfl,htr,
      show a*r*10*t*t*t=a*(10*r)*t*t*t by ac_rfl,htr] at hlow
  have hmid:=congrArg (fun n:Nat=>z*n) hcb
  change z*(wB+10^(p-d)*b+1)=z*(10*t) at hmid
  simp only [Nat.mul_add,Nat.mul_one] at hmid
  rw [show z*(10^(p-d)*b)=r*b by rw [←hpow];ac_rfl,
      show z*(10*t)=100*z*r by rw [←htr];ac_rfl] at hmid
  have hcenter:z*10*t*(10^(2*p-d)*b)=b*r*t*t:=by
    rw [show z*10*t*(10^(2*p-d)*b)=10*t*b*(z*10^(2*p-d)) by ac_rfl,hpow2,←htr]
    ac_rfl
  have hcaplow:=congrArg (fun n:Nat=>n*t*t*t*t) hac
  change (ac+a)*t*t*t*t=z*t*t*t*t at hcaplow
  simp only [Nat.add_mul] at hcaplow
  have hcapmid:=congrArg (fun n:Nat=>n*r) hbc
  change (bc+b)*r=100*z*r at hcapmid
  rw [Nat.add_mul] at hcapmid
  have hcapmid2:=congrArg (fun n:Nat=>n*t*t) hcapmid
  change (bc*r+b*r)*t*t=100*z*r*t*t at hcapmid2
  simp only [Nat.add_mul] at hcapmid2
  rw [show 100*z*r*t*t=z*10*t*t*t by rw [←htr];ac_rfl] at hcapmid2
  simp only [w,backwards,scale,Nat.mul_one,Nat.one_mul,Nat.zero_add,h1T,h2T] at hr
  change reverse10 (N p A B)=a+z*wB+10*t*z*paddedReverse (2*(p+1)) (B-1)+t*t*(10*t*z)*v at hr
  rw [hp2,show 10*t*z*(10^(2*p-d)*b)=z*10*t*(10^(2*p-d)*b) by ac_rfl,hcenter,
      show t*t*(10*t*z)*v=z*10*t*t*t*v by ac_rfl] at hr
  rw [show r*b=b*r by ac_rfl] at hmid
  change reverse10 (N p A B)=N p ac bc
  clear hca hcb hp2 hpow hpow2 hpadA hpB haz hbz hF hbound hguard hB2 hB hhi hlo hd
  omega

theorem align_step (p d A B : Nat)
    (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p)
    (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d) (hguard:d≤p)
    (hB:B-1<10^(d+2)) :
    step (N p A B)=N p (A+cap d A) (B+cap (d+2) B) := by
  have hr:=align_reverse p d A B ha haR hb hbT hd hlo hhi hguard hB
  let a:=cap d A
  let b:=cap (d+2) B
  have hA:0<a:=by unfold a cap D;have :=paddedReverse_lt d (A-1);omega
  have hBcap:b≤10*T p:=by
    have hh:=Nat.pow_le_pow_right (by decide : 0<10) (show d+2≤p+2 by omega)
    have hh1:10^(p+2)=10*T p:=h1T p
    rw [hh1] at hh
    unfold b cap D
    omega
  have h0:=N_balance p A B ha (by omega)
  have h1:=N_balance p a b hA hBcap
  -- Add the balanced expansions; the sum coefficient is positive by the same bound at each source.
  unfold step
  rw [hr]
  unfold N
  change (T p*T p-1)*(A*(T p*T p+1)-B*H p)+
    (T p*T p-1)*(a*(T p*T p+1)-b*H p)=
    (T p*T p-1)*((A+a)*(T p*T p+1)-(B+b)*H p)
  rw [←Nat.mul_add]
  congr 1
  rw [Nat.add_mul,Nat.add_mul]
  have ha_le:B*H p≤A*(T p*T p+1):=by
    have hh:=Nat.mul_le_mul_right (H p) (show B≤10*T p by omega)
    rw [show 10*T p*H p=T p*(10*H p) by ac_rfl,TH] at hh
    have hj:=Nat.mul_le_mul_right (T p*T p+1) (show 1≤A by omega)
    simp only [Nat.one_mul] at hj
    omega
  have hb_le:b*H p≤a*(T p*T p+1):=by
    have hh:=Nat.mul_le_mul_right (H p) hBcap
    rw [show 10*T p*H p=T p*(10*H p) by ac_rfl,TH] at hh
    have hj:=Nat.mul_le_mul_right (T p*T p+1) (show 1≤a by omega)
    simp only [Nat.one_mul] at hj
    omega
  omega

def YY (y : Nat) := 10^y

theorem pow_scale (y l : Nat) : 10^(y+l)=10^l*YY y := by
  unfold YY;rw [Nat.pow_add,Nat.mul_comm]

theorem next_pos (y l e a u : Nat)
    (hu:0<u) (hau:a<10^l) (hz:u-1<10^e) (he:e≤l) (hey:e≤y) :
    (a*YY y+u)+cap (y+l) (a*YY y+u)+paddedReverse l a+
      (10^(l-e)*paddedReverse e (u-1))*YY y=(a+10^l)*YY y+u := by
  let z:=YY y
  have hY:0<z:=Nat.pow_pos (by decide)
  have huY:u-1<z:=Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0<10) hey)
  have hpad:=reverse_high_zeros e (y-e) (u-1) hz
  rw [show e+(y-e)=y by omega] at hpad
  have hrv:=reverse_blocks y l (u-1) a huY hau
  have hval:a*z+u-1=(u-1)+z*a:=by rw [Nat.mul_comm a z];omega
  change paddedReverse (y+l) ((u-1)+z*a)=paddedReverse l a+10^l*paddedReverse y (u-1) at hrv
  rw [←hval,hpad] at hrv
  have hpow:10^l*10^(y-e)=10^(l-e)*z:=by
    unfold z YY
    rw [←Nat.pow_add,←Nat.pow_add,show l+(y-e)=l-e+y by omega]
  rw [show 10^l*(10^(y-e)*paddedReverse e (u-1))=10^l*10^(y-e)*paddedReverse e (u-1) by ac_rfl,hpow,
      show 10^(l-e)*z*paddedReverse e (u-1)=10^(l-e)*paddedReverse e (u-1)*z by ac_rfl] at hrv
  have hlt:=paddedReverse_lt (y+l) (a*z+u-1)
  rw [pow_scale,hrv] at hlt
  change paddedReverse l a + (10^(l-e)*paddedReverse e (u-1))*z < 10^l*z at hlt
  change a*z+u+cap (y+l) (a*z+u)+paddedReverse l a+(10^(l-e)*paddedReverse e (u-1))*z=(a+10^l)*z+u
  unfold cap D
  rw [pow_scale,hrv,Nat.add_mul]
  change a*z+u+(10^l*z-(paddedReverse l a+10^(l-e)*paddedReverse e (u-1)*z))+paddedReverse l a+10^(l-e)*paddedReverse e (u-1)*z=a*z+10^l*z+u
  omega

theorem next_neg (y l e a u : Nat)
    (ha:0<a) (hau:a-1<10^l) (hz:u<10^e) (he:e≤l) (hey:e≤y) :
    (a*YY y-u)+cap (y+l) (a*YY y-u)+u+paddedReverse l (a-1)=
      (a+10^(l-e)*paddedReverse e u)*YY y+10^l := by
  let z:=YY y
  have hY:0<z:=Nat.pow_pos (by decide)
  have huY:u<z:=Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0<10) hey)
  have hmul:z≤a*z:=by simpa using Nat.mul_le_mul_right z (show 1≤a by omega)
  have hpad:=reverse_high_zeros e (y-e) u hz
  rw [show e+(y-e)=y by omega] at hpad
  have hcomp:=reverse_complement y u huY
  rw [hpad] at hcomp
  change paddedReverse y (z-1-u)+10^(y-e)*paddedReverse e u+1=z at hcomp
  have hrv:=reverse_blocks y l (z-1-u) (a-1) (by change z-1-u<z;omega) hau
  have hval:a*z-u-1=(z-u-1)+z*(a-1):=by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm z a];omega
  rw [show z-1-u=z-u-1 by omega] at hrv hcomp
  change paddedReverse (y+l) ((z-u-1)+z*(a-1))=paddedReverse l (a-1)+10^l*paddedReverse y (z-u-1) at hrv
  rw [←hval] at hrv
  have hpow:10^l*10^(y-e)=10^(l-e)*z:=by
    unfold z YY
    rw [←Nat.pow_add,←Nat.pow_add,show l+(y-e)=l-e+y by omega]
  have hmul2:=congrArg (fun n:Nat=>10^l*n) hcomp
  change 10^l*(paddedReverse y (z-u-1)+10^(y-e)*paddedReverse e u+1)=10^l*z at hmul2
  simp only [Nat.mul_add,Nat.mul_one] at hmul2
  rw [show 10^l*(10^(y-e)*paddedReverse e u)=10^l*10^(y-e)*paddedReverse e u by ac_rfl,hpow,
      show 10^(l-e)*z*paddedReverse e u=10^(l-e)*paddedReverse e u*z by ac_rfl] at hmul2
  have hlt:=paddedReverse_lt (y+l) (a*z-u-1)
  rw [pow_scale,hrv] at hlt
  change paddedReverse l (a-1)+10^l*paddedReverse y (z-u-1)<10^l*z at hlt
  change a*z-u+cap (y+l) (a*z-u)+u+paddedReverse l (a-1)=(a+10^(l-e)*paddedReverse e u)*z+10^l
  unfold cap D
  rw [pow_scale,hrv,Nat.add_mul]
  change a*z-u+(10^l*z-(paddedReverse l (a-1)+10^l*paddedReverse y (z-u-1)))+u+paddedReverse l (a-1)=a*z+10^(l-e)*paddedReverse e u*z+10^l
  omega


theorem aligned_safe (p d A B : Nat)
    (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p)
    (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d) (hguard:d<p)
    (hB:B-1<10^(d+2)) (hne:A≠cap d A) :
    ¬Palindrome (N p A B) := by
  intro hp
  unfold Palindrome at hp
  have hr:=align_reverse p d A B ha haR hb hbT hd hlo hhi (by omega) hB
  rw [hp] at hr
  let c:=cap d A
  let e:=cap (d+2) B
  have hc:0<c:=by unfold c cap D;have :=paddedReverse_lt d (A-1);omega
  have hcR:c<H p:=by
    have hh:10^d≤10^(p-1):=Nat.pow_le_pow_right (by decide : 0<10) (by omega)
    have hle:10^d<10^p:=by rw [show 10^p=10^(p-1)*10 by rw [←Nat.pow_succ,show (p-1).succ=p by omega]];have :=Nat.pow_pos (a:=10) (n:=p-1) (by decide);omega
    change 10^d<H p at hle
    unfold c cap D;omega
  have he: e≤10*T p:=by
    have hle:10^(d+2)≤10^(p+2):=Nat.pow_le_pow_right (by decide : 0<10) (by omega)
    have hh:10^(p+2)=10*T p:=h1T p
    rw [hh] at hle
    unfold e cap D;omega
  have hM:0<T p*T p-1:=by
    have h:=Nat.mul_le_mul_left (T p) (show 10≤T p from T_large p)
    have hl:=T_large p
    omega
  change (T p*T p-1)*(A*(T p*T p+1)-B*H p)=
    (T p*T p-1)*(c*(T p*T p+1)-e*H p) at hr
  have heq:=Nat.mul_left_cancel hM hr
  have hbr:B*H p≤T p*T p:=by
    have h:=Nat.mul_le_mul_right (H p) (show B≤10*T p by omega)
    rw [show 10*T p*H p=T p*(10*H p) by ac_rfl,TH] at h
    exact h
  have her:e*H p≤T p*T p:=by
    have h:=Nat.mul_le_mul_right (H p) he
    rw [show 10*T p*H p=T p*(10*H p) by ac_rfl,TH] at h
    exact h
  have hA:T p*T p+1≤A*(T p*T p+1):=by simpa using Nat.mul_le_mul_right (T p*T p+1) (show 1≤A by omega)
  have hC:T p*T p+1≤c*(T p*T p+1):=by simpa using Nat.mul_le_mul_right (T p*T p+1) (show 1≤c by omega)
  have hbal:A*(T p*T p+1)+e*H p=c*(T p*T p+1)+B*H p:=by omega
  have hmod:(T p*T p+1)%H p=1%H p:=by
    have hh:(T p)%H p=0:=by rw [←TH,Nat.mul_mod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod]
    simp [Nat.add_mod,Nat.mul_mod,hh]
  have hm:=congrArg (fun n:Nat=>n%H p) hbal
  change (A*(T p*T p+1)+e*H p)%H p=(c*(T p*T p+1)+B*H p)%H p at hm
  simp only [Nat.add_mod,Nat.mul_mod,hmod,Nat.mod_self,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at hm
  simp only [show (1:Nat)%H p=1 by exact Nat.mod_eq_of_lt (by omega),Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt haR,Nat.mod_eq_of_lt hcR] at hm
  exact hne hm

theorem aligned_width (p d A B : Nat)
    (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p)
    (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d) (hguard:d≤p)
    (hB:B-1<10^(d+2)) : decimalLength (N p A B)=4*(p+1)+d := by
  have hB2:B-1<10^(2*(p+1)):=Nat.lt_of_lt_of_le hB
    (Nat.pow_le_pow_right (by decide : 0<10) (by omega))
  have hf:=full_w p d A B ha haR hb hbT hd hlo hhi hB2
  have h:=Fusion196.PalHighTailAlias.width_from_bounds _ _ hf.1 hf.2.1 hf.2.2
  rw [w_num p d A B ha haR hb hbT] at h
  simp only [w,width] at h
  omega


theorem edge_core (p d A B A1 B1 : Nat)
    (ha:0<A) (haR:A<H p) (hb:0<B) (hbT:B<10*T p)
    (hd:0<d) (hlo:10^(d-1)≤A-1) (hhi:A-1<10^d) (hguard:d<p)
    (hB:B-1<10^(d+2)) (hA1:A+cap d A=A1) (hB1:B+cap (d+2) B=B1)
    (hs:A1≠A+A) :
    step (N p A B)=N p A1 B1 ∧ ¬Palindrome (N p A B) ∧
      decimalLength (N p A B)=4*(p+1)+d := by
  refine ⟨?_,aligned_safe p d A B ha haR hb hbT hd hlo hhi hguard hB ?_,aligned_width p d A B ha haR hb hbT hd hlo hhi (by omega) hB⟩
  · rw [align_step p d A B ha haR hb hbT hd hlo hhi (by omega) hB,hA1,hB1]
  · intro he
    rw [←he] at hA1
    exact hs hA1.symm

theorem scale_guard (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    100000≤YY y ∧ 100000*YY y≤H p := by
  constructor
  · exact Nat.pow_le_pow_right (by decide : 0<10) hy
  · have h:=Nat.pow_le_pow_right (by decide : 0<10) hp
    rw [pow_scale] at h
    exact h
theorem row0 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (10*YY y-1) (200*YY y-20))=N p (11*YY y) (220*YY y-11) ∧
    ¬Palindrome (N p (10*YY y-1) (200*YY y-20)) ∧
    decimalLength (N p (10*YY y-1) (200*YY y-20))=4*(p+1)+(y+1) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(10*YY y-1)+cap (y+1) (10*YY y-1)=11*YY y := by
    have hh:=next_neg y 1 1 10 1 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 1 9=9 by decide,show paddedReverse 1 1=1 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(200*YY y-20)+cap (y+3) (200*YY y-20)=220*YY y-11 := by
    have hh:=next_neg y 3 2 200 20 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 3 199=991 by decide,show paddedReverse 2 20=2 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+1) (10*YY y-1) (200*YY y-20) (11*YY y) (220*YY y-11)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+1-1=y+0 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+1+2=y+3 by omega,pow_scale];omega
  · exact ha
  · rw [show y+1+2=y+3 by omega];exact hb
  · omega

theorem row1 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (11*YY y) (220*YY y-11))=N p (11*YY y+99) (1320*YY y+869) ∧
    ¬Palindrome (N p (11*YY y) (220*YY y-11)) ∧
    decimalLength (N p (11*YY y) (220*YY y-11))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(11*YY y)+cap (y+2) (11*YY y)=11*YY y+99 := by
    have hh:=next_neg y 2 1 11 0 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 10=1 by decide,show paddedReverse 1 0=0 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(220*YY y-11)+cap (y+4) (220*YY y-11)=1320*YY y+869 := by
    have hh:=next_neg y 4 2 220 11 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 219=9120 by decide,show paddedReverse 2 11=11 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (11*YY y) (220*YY y-11) (11*YY y+99) (1320*YY y+869)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem row2 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (11*YY y+99) (1320*YY y+869))=N p (22*YY y+88) (2640*YY y+638) ∧
    ¬Palindrome (N p (11*YY y+99) (1320*YY y+869)) ∧
    decimalLength (N p (11*YY y+99) (1320*YY y+869))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(11*YY y+99)+cap (y+2) (11*YY y+99)=22*YY y+88 := by
    have hh:=next_pos y 2 2 11 99 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 11=11 by decide,show paddedReverse 2 98=89 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(1320*YY y+869)+cap (y+4) (1320*YY y+869)=2640*YY y+638 := by
    have hh:=next_pos y 4 3 1320 869 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 1320=231 by decide,show paddedReverse 3 868=868 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (11*YY y+99) (1320*YY y+869) (22*YY y+88) (2640*YY y+638)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem row3 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (22*YY y+88) (2640*YY y+638))=N p (44*YY y+66) (5280*YY y+176) ∧
    ¬Palindrome (N p (22*YY y+88) (2640*YY y+638)) ∧
    decimalLength (N p (22*YY y+88) (2640*YY y+638))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(22*YY y+88)+cap (y+2) (22*YY y+88)=44*YY y+66 := by
    have hh:=next_pos y 2 2 22 88 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 22=22 by decide,show paddedReverse 2 87=78 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(2640*YY y+638)+cap (y+4) (2640*YY y+638)=5280*YY y+176 := by
    have hh:=next_pos y 4 3 2640 638 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 2640=462 by decide,show paddedReverse 3 637=736 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (22*YY y+88) (2640*YY y+638) (44*YY y+66) (5280*YY y+176)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem row4 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (44*YY y+66) (5280*YY y+176))=N p (88*YY y+22) (9570*YY y-649) ∧
    ¬Palindrome (N p (44*YY y+66) (5280*YY y+176)) ∧
    decimalLength (N p (44*YY y+66) (5280*YY y+176))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(44*YY y+66)+cap (y+2) (44*YY y+66)=88*YY y+22 := by
    have hh:=next_pos y 2 2 44 66 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 44=44 by decide,show paddedReverse 2 65=56 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(5280*YY y+176)+cap (y+4) (5280*YY y+176)=9570*YY y-649 := by
    have hh:=next_pos y 4 3 5280 176 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 5280=825 by decide,show paddedReverse 3 175=571 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (44*YY y+66) (5280*YY y+176) (88*YY y+22) (9570*YY y-649)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem row5 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (88*YY y+22) (9570*YY y-649))=N p (176*YY y-66) (19030*YY y-308) ∧
    ¬Palindrome (N p (88*YY y+22) (9570*YY y-649)) ∧
    decimalLength (N p (88*YY y+22) (9570*YY y-649))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(88*YY y+22)+cap (y+2) (88*YY y+22)=176*YY y-66 := by
    have hh:=next_pos y 2 2 88 22 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 88=88 by decide,show paddedReverse 2 21=12 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(9570*YY y-649)+cap (y+4) (9570*YY y-649)=19030*YY y-308 := by
    have hh:=next_neg y 4 3 9570 649 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 9569=9659 by decide,show paddedReverse 3 649=946 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (88*YY y+22) (9570*YY y-649) (176*YY y-66) (19030*YY y-308)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem row6 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (176*YY y-66) (19030*YY y-308))=N p (836*YY y+363) (99330*YY y+7601) ∧
    ¬Palindrome (N p (176*YY y-66) (19030*YY y-308)) ∧
    decimalLength (N p (176*YY y-66) (19030*YY y-308))=4*(p+1)+(y+3) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(176*YY y-66)+cap (y+3) (176*YY y-66)=836*YY y+363 := by
    have hh:=next_neg y 3 2 176 66 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 3 175=571 by decide,show paddedReverse 2 66=66 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(19030*YY y-308)+cap (y+5) (19030*YY y-308)=99330*YY y+7601 := by
    have hh:=next_neg y 5 3 19030 308 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 5 19029=92091 by decide,show paddedReverse 3 308=803 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+3) (176*YY y-66) (19030*YY y-308) (836*YY y+363) (99330*YY y+7601)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+3-1=y+2 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+3+2=y+5 by omega,pow_scale];omega
  · exact ha
  · rw [show y+3+2=y+5 by omega];exact hb
  · omega

theorem rep12 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (22*YY y) (2640*YY y))=N p (22*YY y+88) (2640*YY y+638) ∧
    ¬Palindrome (N p (22*YY y) (2640*YY y)) ∧
    decimalLength (N p (22*YY y) (2640*YY y))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(22*YY y)+cap (y+2) (22*YY y)=22*YY y+88 := by
    have hh:=next_neg y 2 1 22 0 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 21=12 by decide,show paddedReverse 1 0=0 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(2640*YY y)+cap (y+4) (2640*YY y)=2640*YY y+638 := by
    have hh:=next_neg y 4 1 2640 0 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 2639=9362 by decide,show paddedReverse 1 0=0 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (22*YY y) (2640*YY y) (22*YY y+88) (2640*YY y+638)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem rep21 (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (12*YY y-1) (2520*YY y-210))=N p (22*YY y+88) (2640*YY y+638) ∧
    ¬Palindrome (N p (12*YY y-1) (2520*YY y-210)) ∧
    decimalLength (N p (12*YY y-1) (2520*YY y-210))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(12*YY y-1)+cap (y+2) (12*YY y-1)=22*YY y+88 := by
    have hh:=next_neg y 2 1 12 1 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 11=11 by decide,show paddedReverse 1 1=1 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(2520*YY y-210)+cap (y+4) (2520*YY y-210)=2640*YY y+638 := by
    have hh:=next_neg y 4 3 2520 210 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 2519=9152 by decide,show paddedReverse 3 210=12 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (12*YY y-1) (2520*YY y-210) (22*YY y+88) (2640*YY y+638)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem repDebt (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (22*YY y-22) (440*YY y-484))=N p (44*YY y+66) (5280*YY y+176) ∧
    ¬Palindrome (N p (22*YY y-22) (440*YY y-484)) ∧
    decimalLength (N p (22*YY y-22) (440*YY y-484))=4*(p+1)+(y+2) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(22*YY y-22)+cap (y+2) (22*YY y-22)=44*YY y+66 := by
    have hh:=next_neg y 2 2 22 22 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 2 21=12 by decide,show paddedReverse 2 22=22 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(440*YY y-484)+cap (y+4) (440*YY y-484)=5280*YY y+176 := by
    have hh:=next_neg y 4 3 440 484 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 4 439=9340 by decide,show paddedReverse 3 484=484 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+2) (22*YY y-22) (440*YY y-484) (44*YY y+66) (5280*YY y+176)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+2-1=y+1 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+2+2=y+4 by omega,pow_scale];omega
  · exact ha
  · rw [show y+2+2=y+4 by omega];exact hb
  · omega

theorem repScale (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (150*YY y+414) (3000*YY y+7631))=N p (836*YY y+363) (99330*YY y+7601) ∧
    ¬Palindrome (N p (150*YY y+414) (3000*YY y+7631)) ∧
    decimalLength (N p (150*YY y+414) (3000*YY y+7631))=4*(p+1)+(y+3) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(150*YY y+414)+cap (y+3) (150*YY y+414)=836*YY y+363 := by
    have hh:=next_pos y 3 3 150 414 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 3 150=51 by decide,show paddedReverse 3 413=314 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(3000*YY y+7631)+cap (y+5) (3000*YY y+7631)=99330*YY y+7601 := by
    have hh:=next_pos y 5 4 3000 7631 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 5 3000=30 by decide,show paddedReverse 4 7630=367 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+3) (150*YY y+414) (3000*YY y+7631) (836*YY y+363) (99330*YY y+7601)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+3-1=y+2 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+3+2=y+5 by omega,pow_scale];omega
  · exact ha
  · rw [show y+3+2=y+5 by omega];exact hb
  · omega

theorem last (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (836*YY y+363) (99330*YY y+7601))=N p (1573*YY y-275) (198660*YY y+4202) ∧
    ¬Palindrome (N p (836*YY y+363) (99330*YY y+7601)) ∧
    decimalLength (N p (836*YY y+363) (99330*YY y+7601))=4*(p+1)+(y+3) := by
  obtain ⟨hY,hpY⟩:=scale_guard y p hy hp
  have ht:100000*YY y≤10*T p:=by
    have h:=TH p
    omega
  have ha:(836*YY y+363)+cap (y+3) (836*YY y+363)=1573*YY y-275 := by
    have hh:=next_pos y 3 3 836 363 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 3 836=638 by decide,show paddedReverse 3 362=263 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  have hb:(99330*YY y+7601)+cap (y+5) (99330*YY y+7601)=198660*YY y+4202 := by
    have hh:=next_pos y 5 4 99330 7601 (by decide) (by decide) (by decide) (by decide) (by omega)
    simp only [show paddedReverse 5 99330=3399 by decide,show paddedReverse 4 7600=67 by decide,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,Nat.add_mul,Nat.sub_zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero] at hh
    omega
  apply edge_core p (y+3) (836*YY y+363) (99330*YY y+7601) (1573*YY y-275) (198660*YY y+4202)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [show y+3-1=y+2 by omega,pow_scale];omega
  · rw [pow_scale];omega
  · omega
  · rw [show y+3+2=y+5 by omega,pow_scale];omega
  · exact ha
  · rw [show y+3+2=y+5 by omega];exact hb
  · omega


def Q (p l : Nat) := (T p*T p-1)*(T p*T p-l*T p+1)

theorem primitive (p A l : Nat) (hl:l≤T p) :
    N p A (10*l*A)=A*Q p l := by
  unfold N Q
  have he:10*l*A*H p=A*l*T p:=by rw [←TH];ac_rfl
  rw [he,show A*(T p*T p+1)-A*l*T p=A*(T p*T p-l*T p+1) by
    have hh:l*T p≤T p*T p:=Nat.mul_le_mul_right (T p) hl
    rw [show A*l*T p=A*(l*T p) by ac_rfl,←Nat.mul_sub_left_distrib,show T p*T p+1-l*T p=T p*T p-l*T p+1 by omega]]
  ac_rfl

theorem lambda_role (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (11*YY y+99) (1320*YY y+869))=
      step (22*YY y*Q p 12) ∧
    step (22*YY y*Q p 12)=step ((12*YY y-1)*Q p 21) ∧
    ¬Palindrome ((12*YY y-1)*Q p 21) ∧
    decimalLength ((12*YY y-1)*Q p 21)=4*(p+1)+(y+2) := by
  have ht:21≤T p:=by
    unfold T
    have hh:10^2≤10^(p+1):=Nat.pow_le_pow_right (by decide : 0<10) (show 2≤p+1 by omega)
    omega
  have h12:10*12*(22*YY y)=2640*YY y:=by omega
  have h21:10*21*(12*YY y-1)=2520*YY y-210:=by have :=scale_guard y p hy hp;omega
  have hP:=primitive p (22*YY y) 12 (by omega)
  have hQ:=primitive p (12*YY y-1) 21 ht
  rw [h12] at hP
  rw [h21] at hQ
  rw [←hP,←hQ]
  exact ⟨by rw [(row2 y p hy hp).1,(rep12 y p hy hp).1],
    by rw [(rep12 y p hy hp).1,(rep21 y p hy hp).1],(rep21 y p hy hp).2.1,(rep21 y p hy hp).2.2⟩

theorem debt_reset (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (22*YY y-22) (440*YY y-484))=
      step (N p (22*YY y+88) (2640*YY y+638)) ∧
    440*YY y-484+44=20*(22*YY y-22) ∧
    ¬Palindrome (N p (22*YY y-22) (440*YY y-484)) ∧
    decimalLength (N p (22*YY y-22) (440*YY y-484))=4*(p+1)+(y+2) := by
  obtain ⟨hh,_⟩:=scale_guard y p hy hp
  exact ⟨by rw [(repDebt y p hy hp).1,(row3 y p hy hp).1],by omega,
    (repDebt y p hy hp).2.1,(repDebt y p hy hp).2.2⟩

theorem scale_reset (y p : Nat) (hy:5≤y) (hp:y+5≤p) :
    step (N p (15*YY (y+1)+414) (300*YY (y+1)+7631))=
      step (N p (176*YY y-66) (19030*YY y-308)) ∧
    300*YY (y+1)+7631+649=20*(15*YY (y+1)+414) ∧
    ¬Palindrome (N p (15*YY (y+1)+414) (300*YY (y+1)+7631)) ∧
    decimalLength (N p (15*YY (y+1)+414) (300*YY (y+1)+7631))=4*(p+1)+(y+3) := by
  have he:YY (y+1)=10*YY y:=by unfold YY;rw [Nat.pow_succ,Nat.mul_comm]
  rw [he,show 15*(10*YY y)=150*YY y by omega,show 300*(10*YY y)=3000*YY y by omega]
  exact ⟨by rw [(repScale y p hy hp).1,(row6 y p hy hp).1],by omega,
    (repScale y p hy hp).2.1,(repScale y p hy hp).2.2⟩


#print axioms lambda_role
#print axioms debt_reset
#print axioms scale_reset
#print axioms rep21
#print axioms repDebt
#print axioms repScale
#print axioms row0
#print axioms row6
#print axioms aligned_safe
#print axioms aligned_width
#print axioms next_pos
#print axioms next_neg
#print axioms align_reverse
#print axioms align_step
end Fusion196.AlignedResidualReset
