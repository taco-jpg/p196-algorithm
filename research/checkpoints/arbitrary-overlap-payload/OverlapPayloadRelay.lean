import ReverseMaskPalRelay
import NearPalindromeEleven
import P196.Foundations.PlusRankCrossing
import P196.Foundations.SafeComponent

namespace Fusion196.OverlapPayloadRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge
open Fusion196.PlusRankCrossing (evalB eval_zip eval_scale Rel rel_eval)
open DecimalDigits

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def T (k : Nat) : Nat := 10^(k+2)
def U (k : Nat) : Nat := 10^(k+1)
def V (k : Nat) : Nat := 10^k
def D (k c : Nat) : Nat := paddedReverse (k+1) c
def A (c d : Nat) : Nat := 10*c+d
def m (b : Nat) : Nat := if b≤5 then 11-2*b else 20-2*b
def kap (b : Nat) : Nat := if b≤5 then 20*b-20 else 20*b-119
def Good (k c b : Nat) : Prop :=
  c < U k ∧ 1≤c%10 ∧ c%10≤8 ∧ (6≤b → D k c % 10 ≤8)

theorem pow_rel (k : Nat) : T k=10*U k ∧ U k=10*V k := by
  simp [T,U,V,Nat.pow_succ,Nat.mul_comm]

theorem pp (k : Nat) : 0<V k := Nat.pow_pos (by decide)

theorem bounds (k c b : Nat) (hg:Good k c b) :
    0<c ∧ c+1<U k ∧ D k c<U k ∧ D k c<9*V k := by
  obtain ⟨hc,h0,h1,h2⟩:=hg
  have hp:=pp k
  have hu:U k=10*V k := (pow_rel k).2
  have hd:D k c<U k := paddedReverse_lt _ _
  have hq:c/10<V k := by
    rw [hu] at hc
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr (by omega)
  have hr:paddedReverse k (c/10)<V k := paddedReverse_lt _ _
  have hrev:D k c=paddedReverse k (c/10)+(c%10)*V k := by
    exact reverse_succ k c
  have h8:(c%10)*V k≤8*V k := Nat.mul_le_mul_right _ h1
  have heu:U k%10=0 := by rw [hu];simp
  have hcu:c+1<U k := by omega
  omega

theorem rev_c_pred (k c b : Nat) (hg:Good k c b) :
    paddedReverse (k+1) (c-1)+V k=D k c := by
  exact reverse_predecessor_unit k c (by have := hg.2.1;omega)

theorem rev_c_succ (k c b : Nat) (hg:Good k c b) :
    paddedReverse (k+1) (c+1)=D k c+V k := by
  have h:=reverse_predecessor_unit k (c+1) (by have := hg.2.2.1;omega)
  simpa [D,V] using h.symm

theorem rev_d (k c b : Nat) (hg:Good k c b) :
    paddedReverse (k+1) (D k c)=c :=
  reverse_involution _ _ hg.1

theorem rev_d_succ (k c b : Nat) (hg:Good k c b) (hb:6≤b) :
    paddedReverse (k+1) (D k c+1)=c+V k := by
  have hd:=hg.2.2.2 hb
  have h:=reverse_predecessor_unit k (D k c+1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [rev_d k c b hg] at h
  exact h.symm

theorem rev_ten (k c d : Nat) (_hc:c<U k)(hd:d<10) :
    paddedReverse (k+2) (10*c+d)=paddedReverse (k+1) c+d*U k := by
  rw [reverse_succ]
  have h1:(10*c+d)/10=c := by omega
  have h2:(10*c+d)%10=d := by omega
  rw [h1,h2]
  rfl

theorem one_top_rev (b : Nat)(hb:b<10) : paddedReverse 1 b=b := by
  rw [reverse_one,Nat.mod_eq_of_lt hb]

theorem two_top_rev (b : Nat)(hb:b<10) : paddedReverse 2 (b+10)=10*b+1 := by
  rw [show 2=1+1 by decide,reverse_succ,reverse_one]
  omega

theorem reverse_b (k b : Nat)(h1:1≤b)(h9:b≤9) :
    paddedReverse (k+2) (T k-b)+1=(11-b)*U k := by
  have hT: T k=10*U k := (pow_rel k).1
  have hU:0<U k := Nat.pow_pos (by decide)
  have he:T k-b=T k-1-(b-1) := by omega
  rw [he]
  have hb:b-1<T k := by omega
  have hr:=reverse_complement (k+2) (b-1) hb
  have hpad: paddedReverse (k+2) (b-1)=(b-1)*U k := by
    rw [show k+2=1+(k+1) by omega,reverse_high_zeros 1 (k+1) (b-1) (by omega),one_top_rev _ (by omega)]
    exact Nat.mul_comm _ _
  change paddedReverse (k+2) (T k-1-(b-1))+paddedReverse (k+2) (b-1)+1=T k at hr
  rw [hpad] at hr
  have hm:(b-1)*U k+(11-b)*U k=10*U k := by rw [←Nat.add_mul];congr 1;omega
  omega

def e0 (k c b d : Nat) : List Block :=
 [(k+2,T k-1),(k+2,T k-A c d-1),(k+2,T k-b),(k+2,A c d-1),(1,b)]
def e1 (k c b : Nat) : List Block :=
 [(k+2,10*D k c+b-1),(k+2,T k-10*c-11),(k+2,T k-10*D k c+1-2*b),(k+2,10*c-1),(2,b+10)]
def ep (k c b : Nat) : List Block :=
 [(k+2,10*D k c+b),(k+2,T k-10*c-2),(k+2,T k-10*D k c+m b-10),(k+2,10*c+8),(1,b)]
def N (k c b d : Nat) := num (e0 k c b d)
def Y0 (k c b : Nat) := num (e1 k c b)
def P (k c b : Nat) := num (ep k c b)

theorem e0_bounded (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    Bounded (e0 k c b d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  have hT: T k=10*U k := (pow_rel k).1
  have hU:0<U k := Nat.pow_pos (by decide)
  simp [e0,Bounded,A,T] at *
  all_goals omega

theorem e1_bounded (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9) :
    Bounded (e1 k c b) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  simp [e1,Bounded,T] at *
  all_goals omega

theorem ep_bounded (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9) :
    Bounded (ep k c b) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hm:m b≤9 := by unfold m;split <;> omega
  simp [ep,Bounded,T] at *
  all_goals omega

theorem all_full0 (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    Full (e0 k c b d) := by
  have h:=e0_bounded k c b d hg hb hb9 hd hd9
  simp only [e0,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by simpa) (by omega)))))

theorem all_full1 (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    Full (e1 k c b) := by
  have h:=e1_bounded k c b hg hb hb9
  simp only [e1,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 2 (b+10) (by decide) (by simp) (by omega)))))

theorem all_fullp (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    Full (ep k c b) := by
  have h:=ep_bounded k c b hg hb hb9
  simp only [ep,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by simpa) (by omega)))))

theorem e0_rev (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    reverse10 (N k c b d)=b+10*evalB (T k)
      [paddedReverse (k+2) (A c d-1),paddedReverse (k+2) (T k-b),
        paddedReverse (k+2) (T k-A c d-1),T k-1] := by
  unfold N
  rw [actual_reverse _ (e0_bounded k c b d hg hb hb9 hd hd9) (all_full0 k c b d hg hb hb9 hd hd9)]
  simp only [e0,backwards,scale,reverse_nines,one_top_rev b (by omega),evalB,T,Nat.mul_add,
   Nat.mul_one,Nat.add_zero,Nat.mul_zero]
  ac_rfl

theorem e1_rev (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    reverse10 (Y0 k c b)=10*b+1+100*evalB (T k)
      [paddedReverse (k+2) (10*c-1),
        paddedReverse (k+2) (T k-10*D k c+1-2*b),
        paddedReverse (k+2) (T k-10*c-11),
        paddedReverse (k+2) (10*D k c+b-1)] := by
  unfold Y0
  rw [actual_reverse _ (e1_bounded k c b hg hb hb9) (all_full1 k c b hg hb hb9)]
  simp only [e1,backwards,scale,two_top_rev b (by omega),evalB,T,Nat.mul_add,
    Nat.mul_one,Nat.add_zero,Nat.mul_zero,show (10:Nat)^2=100 by decide]
  simp only [Nat.zero_add,Nat.one_mul]
  ac_rfl

theorem num0_eval (k c b d : Nat) : N k c b d=evalB (T k)
 [T k-1,T k-A c d-1,T k-b,A c d-1,b] := by
  simp [N,e0,num,evalB,T]
theorem num1_eval (k c b : Nat) : Y0 k c b=evalB (T k)
 [10*D k c+b-1,T k-10*c-11,T k-10*D k c+1-2*b,10*c-1,b+10] := by
  simp [Y0,e1,num,evalB,T]
theorem nump_eval (k c b : Nat) : P k c b=evalB (T k)
 [10*D k c+b,T k-10*c-2,T k-10*D k c+m b-10,10*c+8,b] := by
  simp [P,ep,num,evalB,T]

theorem n0_ra (k c b d : Nat)(hg:Good k c b)(hd:1≤d)(hd9:d≤9):
    paddedReverse (k+2) (A c d-1)=D k c+(d-1)*U k := by
  rw [show A c d-1=10*c+(d-1) by unfold A;omega,rev_ten k c (d-1) hg.1 (by omega)]
  rfl

theorem n0_rac (k c b d : Nat)(hg:Good k c b)(hd9:d≤9):
    paddedReverse (k+2) (T k-A c d-1)+D k c+d*U k+1=T k := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  have hT: T k=10*U k := (pow_rel k).1
  have hA:A c d<T k := by unfold A;omega
  have hrc:=reverse_complement (k+2) (A c d) hA
  rw [show T k-A c d-1=T k-1-A c d by omega] 
  change paddedReverse (k+2) (T k-1-A c d)+paddedReverse (k+2) (A c d)+1=T k at hrc
  have he:paddedReverse (k+2) (A c d)=D k c+d*U k := rev_ten _ _ _ hg.1 (by omega)
  rw [he] at hrc
  omega

theorem e1_ra0 (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    paddedReverse (k+2) (10*D k c+b-1)=c+(b-1)*U k := by
  have hd:= (bounds k c b hg).2.2.1
  rw [show 10*D k c+b-1=10*D k c+(b-1) by omega,rev_ten _ _ _ hd (by omega),rev_d _ _ _ hg]

theorem e1_ra1 (k c b : Nat)(hg:Good k c b):
    paddedReverse (k+2) (T k-10*c-11)+D k c+V k+1=T k := by
  have hc: c+1<U k := (bounds k c b hg).2.1
  have hT: T k=10*U k := (pow_rel k).1
  have hq:10*(c+1)<T k := by omega
  have h:=reverse_complement (k+2) (10*(c+1)) hq
  have hr:paddedReverse (k+2) (10*(c+1))=D k c+V k := by
    rw [show 10*(c+1)=10*(c+1)+0 by simp,rev_ten _ _ _ hc (by decide),rev_c_succ _ _ _ hg]
    simp
  change paddedReverse (k+2) (T k-1-10*(c+1))+paddedReverse (k+2) (10*(c+1))+1=T k at h
  rw [hr,show T k-1-10*(c+1)=T k-10*c-11 by omega] at h
  omega

theorem e1_ra2 (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    100*paddedReverse (k+2) (T k-10*D k c+1-2*b)+100*c+100+kap b*T k=100*T k := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  by_cases h5:b≤5
  · have he:10*D k c+(2*b-2)<T k := by omega
    have h:=reverse_complement (k+2) (10*D k c+(2*b-2)) he
    have hr:paddedReverse (k+2) (10*D k c+(2*b-2))=c+(2*b-2)*U k := by
      rw [rev_ten _ _ _ hD (by omega),rev_d _ _ _ hg]
    change paddedReverse (k+2) (T k-1-(10*D k c+(2*b-2)))+paddedReverse (k+2) (10*D k c+(2*b-2))+1=T k at h
    rw [hr,show T k-1-(10*D k c+(2*b-2))=T k-10*D k c+1-2*b by omega] at h
    have hmul:kap b*T k=100*((2*b-2)*U k) := by
      rw [kap,if_pos h5,hT,show 20*b-20=10*(2*b-2) by omega]
      rw [show (100:Nat)=10*10 by decide]
      ac_rfl
    rw [hmul];omega
  · have h6:6≤b:=by omega
    have hds:D k c+1<U k := by omega
    have he:10*(D k c+1)+(2*b-12)<T k := by omega
    have h:=reverse_complement (k+2) (10*(D k c+1)+(2*b-12)) he
    have hr:paddedReverse (k+2) (10*(D k c+1)+(2*b-12))=c+V k+(2*b-12)*U k := by
      rw [rev_ten _ _ _ hds (by omega),rev_d_succ _ _ _ hg h6]
    change paddedReverse (k+2) (T k-1-(10*(D k c+1)+(2*b-12)))+paddedReverse (k+2) (10*(D k c+1)+(2*b-12))+1=T k at h
    rw [hr,show T k-1-(10*(D k c+1)+(2*b-12))=T k-10*D k c+1-2*b by omega] at h
    have hmul:kap b*T k=100*((2*b-12)*U k)+100*V k := by
      rw [kap,if_neg h5,show 20*b-119=10*(2*b-12)+1 by omega,hT]
      simp only [Nat.add_mul,Nat.one_mul]
      rw [show (10*(2*b-12))*(10*U k)=100*((2*b-12)*U k) by rw [show (100:Nat)=10*10 by decide];ac_rfl]
      omega
    rw [hmul];omega

theorem e1_ra3 (k c b : Nat)(hg:Good k c b):
    paddedReverse (k+2) (10*c-1)+V k=D k c+9*U k := by
  have hc: c<U k := hg.1
  have hpos:0<c := (bounds k c b hg).1
  rw [show 10*c-1=10*(c-1)+9 by omega,rev_ten _ _ _ (by omega: c-1<U k) (by decide)]
  have h:=rev_c_pred k c b hg
  omega

theorem first (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    step (N k c b d)=Y0 k c b := by
  let z:=T k
  let a:=A c d
  let rh:=paddedReverse (k+2) (a-1)
  let rb:=paddedReverse (k+2) (z-b)
  let rl:=paddedReverse (k+2) (z-a-1)
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  have hT:z=10*U k := (pow_rel k).1
  have hU:0<U k := Nat.pow_pos (by decide)
  have hA:a=10*c+d:=rfl
  have haz:a<z := by omega
  have hcz:10*c+11<z := by omega
  have hDz:10*D k c+2*b<z := by have hU:= (pow_rel k).2;have hp:=pp k;omega
  have h1:rh=D k c+(d-1)*U k:=n0_ra _ _ _ _ hg hd hd9
  have h2:rb+1=(11-b)*U k:=reverse_b _ _ hb hb9
  have h3:rl+D k c+d*U k+1=z:=n0_rac _ _ _ _ hg hd9
  have hm1:10*((d-1)*U k)+z=d*z := by
    rw [show 10*((d-1)*U k)=(d-1)*z by rw [hT];ac_rfl]
    calc
      _ = ((d-1)+1)*z := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel hd]
  have hm2:10*((11-b)*U k)=(11-b)*z := by rw [hT];ac_rfl
  have hm3: d*z+(10-d)*z=10*z := by rw [←Nat.add_mul];congr 1;omega
  have hm4: (11-b)*z+b*z=11*z := by rw [←Nat.add_mul];congr 1;omega
  have hmul:=congrArg (fun n:Nat=>10*n) h3
  simp only [Nat.mul_add,Nat.mul_one] at hmul
  rw [show 10*(d*U k)=d*z by rw [hT];ac_rfl] at hmul
  have hrel:Rel z 0 0 [z-1+10*rh+b,z-a-1+10*rb,z-b+10*rl,a-1+10*(z-1),b]
      [10*D k c+b-1,z-10*c-11,z-10*D k c+1-2*b,10*c-1,b+10] := by
    refine .cons (dl:=d) (dr:=0) ?_ ?_
    · rw [h1,Nat.mul_add,Nat.mul_comm z d];omega
    refine .cons (dl:=11-b) (dr:=0) ?_ ?_
    · have hh:=congrArg (fun n:Nat=>10*n) h2
      simp only [Nat.mul_add,Nat.mul_one] at hh
      rw [hm2] at hh
      simp only [Nat.mul_comm z (11-b)]
      omega
    refine .cons (dl:=10-d) (dr:=0) ?_ ?_
    · simp only [Nat.mul_comm z (10-d)];omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · simp only [Nat.mul_comm z 10,Nat.mul_sub_left_distrib,Nat.mul_one];omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [e0_rev k c b d hg hb hb9 hd hd9,num0_eval,num1_eval]
  change evalB z [z-1,z-a-1,z-b,a-1,b]+(b+10*evalB z [rh,rb,rl,z-1])=_
  calc
    _=evalB z [z-1+10*rh+b,z-a-1+10*rb,z-b+10*rl,a-1+10*(z-1),b] := by
      simp only [evalB,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one];ac_rfl
    _=_ := he

theorem kap_mid (b : Nat)(hb:1≤b)(hb9:b≤9) :
    kap b≤90 ∧ kap b+2*b+11*m b=101 := by
  unfold kap m
  split <;> omega

theorem second (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    step (Y0 k c b)=11*P k c b := by
  let z:=T k
  let r0:=paddedReverse (k+2) (10*D k c+b-1)
  let r1:=paddedReverse (k+2) (z-10*c-11)
  let r2:=paddedReverse (k+2) (z-10*D k c+1-2*b)
  let r3:=paddedReverse (k+2) (10*c-1)
  let M:=m b
  let K:=kap b
  let L:=90-K
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hz: z=100*V k := by unfold z;omega
  have hp:=pp k
  have hC:10*c+11<z := by unfold z;omega
  have hD':10*D k c+2*b<z := by unfold z;omega
  have h01:r0=c+(b-1)*U k:=e1_ra0 _ _ _ hg hb hb9
  have h11:r1+D k c+V k+1=z:=e1_ra1 _ _ _ hg
  have h21:100*r2+100*c+100+K*z=100*z:=e1_ra2 _ _ _ hg hb hb9
  have h31:r3+V k=D k c+9*U k:=e1_ra3 _ _ _ hg
  have hK:K≤90 ∧ K+2*b+11*M=101:=kap_mid b hb hb9
  have hL:L+K=90:=Nat.sub_add_cancel hK.1
  have h0:=congrArg (fun u:Nat=>100*u) h01
  simp only [Nat.mul_add] at h0
  rw [show 100*((b-1)*U k)=10*(b-1)*z by rw [hz,hU,show (100:Nat)=10*10 by decide];ac_rfl] at h0
  have h1:=congrArg (fun u:Nat=>100*u) h11
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun u:Nat=>100*u) h31
  simp only [Nat.mul_add] at h2
  rw [show 100*(9*U k)=90*z by rw [hz,hU,show (100:Nat)=10*10 by decide,show (90:Nat)=9*10 by decide];ac_rfl] at h2
  have hLK:L*z+K*z=90*z:=by rw [←Nat.add_mul,hL]
  have htop:10*(b-1)=10*b-10 := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have htop2:z*(10*(b-1))=10*(b-1)*z:=Nat.mul_comm _ _
  have hM: M≤9 := by unfold M m;split <;> omega
  have hrel:Rel z 0 0
    [10*D k c+b-1+100*r3+10*b+1,z-10*c-11+100*r2,
     z-10*D k c+1-2*b+100*r1,10*c-1+100*r0,b+10]
    [11*(10*D k c+b),11*(z-10*c-2),11*(z-10*D k c+M-10),11*(10*c+8),11*b] := by
    refine .cons (dl:=89) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=L) (dr:=0) ?_ ?_
    · rw [Nat.mul_comm z L];omega
    refine .cons (dl:=89) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10*(b-1)) (dr:=0) ?_ ?_
    · rw [htop2];omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [e1_rev k c b hg hb hb9,num1_eval,nump_eval]
  change evalB z [10*D k c+b-1,z-10*c-11,z-10*D k c+1-2*b,10*c-1,b+10]+
    (10*b+1+100*evalB z [r3,r2,r1,r0])=_
  calc
    _=evalB z [10*D k c+b-1+100*r3+10*b+1,z-10*c-11+100*r2,
        z-10*D k c+1-2*b+100*r1,10*c-1+100*r0,b+10] := by
      simp only [evalB,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one]
      ac_rfl
    _=_ := he
    _=_ := by
      change evalB z ([10*D k c+b,z-10*c-2,z-10*D k c+M-10,10*c+8,b].map (fun x=>11*x))=_
      exact eval_scale _ _ _ 

theorem p_rev (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    reverse10 (P k c b)=P k c b := by
  let z:=T k
  let M:=m b
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hM:1≤M ∧ M≤9 := by unfold M m;split <;> omega
  have r0:paddedReverse (k+2) (10*D k c+b)=c+b*U k := by
    rw [rev_ten _ _ _ hD (by omega),rev_d _ _ _ hg]
  have r1:paddedReverse (k+2) (z-10*c-2)+D k c+U k+1=z := by
    have hh:10*c+1<z := by unfold z;omega
    have h:=reverse_complement (k+2) (10*c+1) hh
    change paddedReverse (k+2) (z-1-(10*c+1))+paddedReverse (k+2) (10*c+1)+1=z at h
    rw [rev_ten _ _ _ hg.1 (by decide)] at h
    simp only [Nat.one_mul] at h
    rw [show z-1-(10*c+1)=z-10*c-2 by omega] at h
    simpa [D,Nat.add_assoc] using h
  have r2:paddedReverse (k+2) (z-10*D k c+M-10)+c+(9-M)*U k+1=z := by
    have hh:10*D k c+(9-M)<z := by unfold z;omega
    have h:=reverse_complement (k+2) (10*D k c+(9-M)) hh
    change paddedReverse (k+2) (z-1-(10*D k c+(9-M)))+paddedReverse (k+2) (10*D k c+(9-M))+1=z at h
    rw [rev_ten _ _ _ hD (by omega),rev_d _ _ _ hg] at h
    rw [show z-1-(10*D k c+(9-M))=z-10*D k c+M-10 by omega] at h
    omega
  have r3:paddedReverse (k+2) (10*c+8)=D k c+8*U k := rev_ten _ _ _ hg.1 (by decide)
  let a:=paddedReverse (k+2) (10*D k c+b)
  let d:=paddedReverse (k+2) (z-10*c-2)
  let e:=paddedReverse (k+2) (z-10*D k c+M-10)
  let g:=paddedReverse (k+2) (10*c+8)
  have h0:10*a=10*c+b*z:=by
    rw [show a=c+b*U k from r0,Nat.mul_add]
    rw [show 10*(b*U k)=b*z by unfold z;rw [hT];ac_rfl]
  have h1:=congrArg (fun n:Nat=>10*n) r1
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h10:10*U k=z:=hT.symm
  rw [h10] at h1
  change 10*d+10*D k c+z+10=10*z at h1
  have h2:=congrArg (fun n:Nat=>10*n) r2
  simp only [Nat.mul_add,Nat.mul_one] at h2
  rw [show 10*((9-M)*U k)=(9-M)*z by rw [←h10];ac_rfl] at h2
  change 10*e+10*c+(9-M)*z+10=10*z at h2
  have hM2:(9-M)*z+M*z=9*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel hM.2]
  have h3:10*g=10*D k c+8*z:=by
    rw [show g=D k c+8*U k from r3,Nat.mul_add]
    omega
  have hrel:Rel z 0 0 [b+10*g,10*e,10*d,10*a,0]
      [10*D k c+b,z-10*c-2,z-10*D k c+M-10,10*c+8,b] := by
    refine .cons (dl:=8) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=M) (dr:=0) ?_ ?_
    · rw [Nat.mul_comm z M];omega
    refine .cons (dl:=8) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=b) (dr:=0) ?_ ?_
    · rw [Nat.mul_comm z b];omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold P at *
  rw [actual_reverse _ (ep_bounded k c b hg hb hb9) (all_fullp k c b hg hb hb9)]
  change backwards (ep k c b)=num (ep k c b)
  have hback:backwards (ep k c b)=b+10*evalB z [g,e,d,a] := by
    unfold ep
    simp only [backwards,scale,one_top_rev b (by omega),evalB,z,a,d,e,g,T,Nat.mul_add,Nat.mul_one,Nat.add_zero,Nat.mul_zero]
    simp only [Nat.zero_add,Nat.one_mul]
    ac_rfl
  rw [hback]
  change b+10*evalB z [g,e,d,a]=num (ep k c b)
  calc
    _=evalB z [b+10*g,10*e,10*d,10*a,0] := by simp only [evalB,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.zero_add];ac_rfl
    _=_ := by rw [he];rfl

theorem evalB_mod10 (k : Nat)(a : Nat)(as : List Nat) :
    evalB (T k) (a::as)%10=a%10 := by
  have hT:T k%10=0:=by rw [(pow_rel k).1];simp
  simp only [evalB]
  rw [Nat.add_mod,Nat.mul_mod,hT,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

theorem evalB_mod_self (z a : Nat)(as : List Nat)(ha:a<z) :
    evalB z (a::as)%z=a := by
  simp only [evalB]
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt ha]

theorem source_safe (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    ¬Palindrome (N k c b d) := by
  intro hpal
  have h:=first k c b d hg hb hb9 hd hd9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have hclaim:2*N k c b d=Y0 k c b:=by omega
  rw [num0_eval,num1_eval] at hclaim
  let z:=T k
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hz:2<z:=by unfold z;omega
  have hn:10*D k c+b-1<z-2:=by unfold z;omega
  have hm:=congrArg (fun n:Nat=>n%z) hclaim
  change (2*evalB z [z-1,z-A c d-1,z-b,A c d-1,b])%z=evalB z [10*D k c+b-1,z-10*c-11,z-10*D k c+1-2*b,10*c-1,b+10]%z at hm
  rw [evalB_mod_self _ _ _ (by omega:10*D k c+b-1<z),Nat.mul_mod,evalB_mod_self _ _ _ (by omega:z-1<z)] at hm
  rw [Nat.mod_eq_of_lt hz] at hm
  have hsplit:2*(z-1)=z+(z-2):=by omega
  rw [hsplit,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:z-2<z)] at hm
  omega

theorem mod_sub11 (z c : Nat)(hz:z%10=0)(hc:10*c+11≤z) : (z-10*c-11)%10=9 := by omega
theorem mod_sub2 (z c : Nat)(hz:z%10=0)(hc:10*c+2≤z) : (z-10*c-2)%10=8 := by omega
theorem diff_mod_zero (x y : Nat)(h:y≤x)(hm:x%10=y%10) : (x-y)%10=0 := by omega
set_option maxHeartbeats 1000000 in
theorem y0_safe (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    ¬Palindrome (Y0 k c b) := by
  intro hpal
  have h:=second k c b hg hb hb9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have heq:2*Y0 k c b=11*P k c b:=by omega
  rw [num1_eval,nump_eval] at heq
  have hm:=congrArg (fun n:Nat=>n%10) heq
  change (2*evalB (T k) [10*D k c+b-1,T k-10*c-11,T k-10*D k c+1-2*b,10*c-1,b+10])%10=(11*evalB (T k) [10*D k c+b,T k-10*c-2,T k-10*D k c+m b-10,10*c+8,b])%10 at hm
  rw [Nat.mul_mod,Nat.mul_mod 11 _,evalB_mod10,evalB_mod10] at hm
  have hb2:b=2:=by omega
  subst b
  let z:=T k
  let x:=evalB z [z-10*D k c+1-4,10*c-1,12]
  let y:=evalB z [z-10*D k c+m 2-10,10*c+8,2]
  let L:=2*(z-10*c-11+z*x)
  let R:=11*(z-10*c-2+z*y)
  change 2*(10*D k c+2-1+z*(z-10*c-11+z*x))=
    11*(10*D k c+2+z*(z-10*c-2+z*y)) at heq
  have heq' : 2*(10*D k c+2-1)+z*L=11*(10*D k c+2)+z*R := by
    unfold L R
    calc
      _=2*(10*D k c+2-1+z*(z-10*c-11+z*x)) := by simp only [Nat.mul_add];ac_rfl
      _=_ := heq
      _=_ := by simp only [Nat.mul_add];ac_rfl
  have hdiff:z*L=z*R+(90*D k c+20):=by omega
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k c 2 hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hz0:0<z:=by unfold z;omega
  have hlt:R<L:=by
    by_cases he:R<L
    · exact he
    · have hn:=Nat.mul_le_mul_left z (show L≤R by omega)
      omega
  let q:=L-R
  have hq:z*q=90*D k c+20:=by
    unfold q
    rw [Nat.mul_sub_left_distrib]
    omega
  have hq0:0<q:=by unfold q;omega
  have hq9:q<9:=by
    by_cases hh:q<9
    · exact hh
    · have hh':9*z≤q*z:=Nat.mul_le_mul_right z (by omega)
      rw [Nat.mul_comm q z,hq] at hh'
      unfold z at *
      omega
  have hqrem:q%10=0:=by
    have hzmod:z%10=0:=by unfold z;rw [hT];simp
    have hlmod:L%10=8:=by
      unfold L
      have hx:(z*x)%10=0:=by rw [Nat.mul_mod,hzmod];simp
      rw [Nat.mul_mod,Nat.add_mod,hx,Nat.add_zero,Nat.mod_mod]
      have hh:(z-10*c-11)%10=9:=mod_sub11 z c hzmod (by unfold z;omega)
      rw [hh]
    have hrmod:R%10=8:=by
      unfold R
      have hy:(z*y)%10=0:=by rw [Nat.mul_mod,hzmod];simp
      rw [Nat.mul_mod,Nat.add_mod,hy,Nat.add_zero,Nat.mod_mod]
      have hh:(z-10*c-2)%10=8:=mod_sub2 z c hzmod (by unfold z;omega)
      rw [hh]
    exact diff_mod_zero L R (by omega) (hlmod.trans hrmod.symm)
  have hm0:q%10=q:=Nat.mod_eq_of_lt (by omega)
  omega

theorem rep_clock (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    step (10*P k c b)=11*P k c b := by
  have hf:=all_fullp k c b hg hb hb9
  have hrev:=Fusion196.ReverseMaskPalRelay.reverse_actual_mul10 (width (ep k c b)) (P k c b)
    hf.1 hf.2.1 hf.2.2
  rw [p_rev k c b hg hb hb9] at hrev
  unfold step
  omega

theorem rep_safe (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    ¬Palindrome (10*P k c b) := by
  intro hpal
  have h:=rep_clock k c b hg hb hb9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have hf:=all_fullp k c b hg hb hb9
  have hp:0<P k c b:=Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hf.2.1
  omega

open ExactLengthResidues
open Fusion196.AdjacentBlockAlias (cat valCat catBound)

def bw : List Block → Nat → Nat
 | [] => fun _=>0
 | (n,a)::xs => cat (paddedDigits a) n (bw xs)

theorem bw_val (xs : List Block)(h:Bounded xs) :
    value (bw xs) (width xs)=num xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨n,a⟩
    obtain ⟨ha,ht⟩:=h
    simp only [bw,width,num,valCat,paddedDigits_value a n ha,ih ht]

theorem bw_bound (xs : List Block) : ∀ i,i<width xs→bw xs i≤9 := by
  induction xs with
  | nil => intro i hi; simp [width] at hi
  | cons x xs ih =>
    rcases x with ⟨n,a⟩
    exact catBound (fun i _=>paddedDigits_bound a i) ih

theorem bw_canonical (xs : List Block)(hb:Bounded xs)(hf:Full xs):
    Canonical (num xs) (bw xs) (width xs) := by
  have hval:=bw_val xs hb
  have hp:=padded_leading_positive (width xs) (num xs) hf.1 hf.2.1 hf.2.2
  have hv:=paddedDigits_value (num xs) (width xs) hf.2.2
  have he:=value_injective (paddedDigits (num xs)) (bw xs) (width xs)
    (fun i _=>paddedDigits_bound _ i) (bw_bound xs) (by rw [hv,hval])
  exact ⟨hf.1,bw_bound xs,by rwa [←he (width xs-1) (by have := hf.1;omega)],hval⟩

theorem d_digit_high (k c b : Nat)(hg:Good k c b) :
    paddedDigits (D k c) k=c%10 := by
  have hD:= (bounds k c b hg).2.2.1
  have hv:=paddedDigits_value (D k c) (k+1) hD
  have hi:=value_injective (paddedDigits (D k c)) (reflected (paddedDigits c) (k+1)) (k+1)
    (fun i _=>paddedDigits_bound _ i) (fun i _=>paddedDigits_bound _ _) (by rw [hv];rfl)
  rw [hi k (by omega)]
  simp [reflected,paddedDigits]

theorem p_digit_lo (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    bw (ep k c b) (k+1)=c%10 := by
  have hh:(10*D k c+b)/10=D k c := by omega
  simp only [bw,ep,cat,show k+1<k+2 by omega,if_true,paddedDigits,hh]
  exact d_digit_high k c b hg

theorem p_digit_marker (k c b : Nat)(hg:Good k c b) :
    bw (ep k c b) (k+2)=8 := by
  have hc:10*c+11<T k := by have := (bounds k c b hg).2.1;have := (pow_rel k).1;omega
  have hmod:T k%10=0:=by rw [(pow_rel k).1];simp
  simp only [bw,ep,cat,show ¬k+2<k+2 by omega,if_false,Nat.sub_self,show 0<k+2 by omega,if_true,paddedDigits]
  omega

theorem p_digit_comp (k c b : Nat)(hg:Good k c b) :
    bw (ep k c b) (k+3)=9-c%10 := by
  have hc: c+1<U k := (bounds k c b hg).2.1
  have hT:= (pow_rel k).1
  have hU:= (pow_rel k).2
  have hq:(T k-10*c-2)/10=U k-c-1:=by omega
  simp only [bw,ep,cat,show ¬k+3<k+2 by omega,if_false,show k+3-(k+2)=1 by omega,
    show 1<k+2 by omega,if_true,paddedDigits,hq]
  omega

theorem endpoint_safe (k c b : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9):
    ¬Palindrome (11*P k c b) := by
  let ds:=bw (ep k c b)
  let L:=width (ep k c b)
  have hc:Canonical (P k c b) ds L:=bw_canonical _ (ep_bounded k c b hg hb hb9) (all_fullp k c b hg hb hb9)
  have hsym:∀i,i<L→ds i=ds (L-1-i):= (palindrome_value_iff ds L hc.2.1 (Or.inr hc.2.2.1)).mp
    (by rw [hc.2.2.2];exact p_rev k c b hg hb hb9)
  have hn:Fusion196.NearPalindromeEleven.NearPal ds L:=by
    intro i hi;exact Or.inl (hsym i hi)
  intro hp
  have hh:=(Fusion196.NearPalindromeEleven.eleven_near_pal_iff (P k c b) ds L hc hn).mp hp
  have hL:L=4*(k+2)+1:=by simp [L,ep,width];omega
  have h1:=hh.2 (k+2) (by omega)
  have h2:=hh.2 (k+3) (by omega)
  unfold Fusion196.NearPalindromeEleven.raw at h1 h2
  rw [if_pos (by omega:k+2<L),if_neg (by omega:k+2≠0),show k+2-1=k+1 by omega] at h1
  rw [if_pos (by omega:k+3<L),if_neg (by omega:k+3≠0),show k+3-1=k+2 by omega] at h2
  change bw (ep k c b) (k+2)+bw (ep k c b) (k+1)≤9 at h1
  change bw (ep k c b) (k+3)+bw (ep k c b) (k+2)≤9 at h2
  rw [p_digit_marker k c b hg,p_digit_lo k c b hg hb hb9] at h1
  rw [p_digit_comp k c b hg,p_digit_marker k c b hg] at h2
  omega

theorem even_safe_relay (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
    step (N k c b d)=Y0 k c b ∧ step (Y0 k c b)=11*P k c b ∧
    step (10*P k c b)=11*P k c b ∧ Palindrome (P k c b) ∧
    ¬Palindrome (N k c b d) ∧ ¬Palindrome (Y0 k c b) ∧
    ¬Palindrome (11*P k c b) ∧ ¬Palindrome (10*P k c b) :=
  ⟨first k c b d hg hb hb9 hd hd9,second k c b hg hb hb9,rep_clock k c b hg hb hb9,
   p_rev k c b hg hb hb9,source_safe k c b d hg hb hb9 hd hd9,y0_safe k c b hg hb hb9,
   endpoint_safe k c b hg hb hb9,rep_safe k c b hg hb hb9⟩

#print axioms even_safe_relay
theorem source_factor (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
  N k c b d=(T k^2-1)*(b*T k^2+A c d*T k+1) := by
  let z:=T k
  let a:=A c d
  let u:=b*z^2+a*z+1
  have hz:0<z:=Nat.pow_pos (by decide)
  have ha:a<z:=by have hT: z=10*U k:=(pow_rel k).1; have h: c+1<U k:=(bounds k c b hg).2.1; unfold a A;omega
  have hz9:9<z:=by
    unfold z
    have h:=pp k
    have h1: T k=100*V k := by rw [(pow_rel k).1,(pow_rel k).2] <;> omega
    omega
  have ha0:0<a:=by unfold a A;omega
  have hrel:Rel z 0 0 [z,z-a-1+a,z-b+b,a-1,b] [0,0,1,a,b] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero,Nat.sub_add_cancel (by omega:1≤z)] at he
  have hu:evalB z [1,a,b,0,0]=u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have hu2:evalB z [0,0,1,a,b]=z^2*u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have hsum:N k c b d+u=z^2*u := by
    rw [num0_eval,←hu]
    change evalB z [z-1,z-a-1,z-b,a-1,b]+evalB z [1,a,b,0,0]=_
    rw [←eval_zip _ _ _ (by rfl)]
    simp only [List.zipWith,Nat.add_zero,Nat.sub_add_cancel (by omega:1≤z)]
    rw [he,hu2,hu]
  have hprod:(z^2-1)*u+u=z^2*u := by
    calc _=((z^2-1)+1)*u := by simp [Nat.add_mul]
         _=_ := by rw [Nat.sub_add_cancel (Nat.pow_pos hz)]
  change N k c b d=(z^2-1)*u
  omega

theorem even_bounds (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
  10^(4*(k+2))≤N k c b d ∧ N k c b d<10^(4*(k+2)+1) ∧
  10^(4*(k+2)+1)≤Y0 k c b ∧ Y0 k c b<10^(4*(k+2)+2) ∧
  10^(4*(k+2))≤P k c b ∧ P k c b<10^(4*(k+2)+1) := by
  have hn:=all_full0 k c b d hg hb hb9 hd hd9
  have hy:=all_full1 k c b hg hb hb9
  have hp:=all_fullp k c b hg hb hb9
  have en:width (e0 k c b d)=4*(k+2)+1:=by simp [e0,width];omega
  have ey:width (e1 k c b)=4*(k+2)+2:=by simp [e1,width];omega
  have epw:width (ep k c b)=4*(k+2)+1:=by simp [ep,width];omega
  unfold Full at hn hy hp
  rw [en] at hn
  rw [ey] at hy
  rw [epw] at hp
  exact ⟨by simpa using hn.2.1,hn.2.2,by simpa using hy.2.1,hy.2.2,by simpa using hp.2.1,hp.2.2⟩

theorem even_component (k c b d : Nat)(hg:Good k c b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hd9:d≤9):
  SafeComponent.Connected step Palindrome (N k c b d) (10*P k c b) := by
  have h:=even_safe_relay k c b d hg hb hb9 hd hd9
  have h1:SafeComponent.Connected step Palindrome (N k c b d) (Y0 k c b):=by
    rw [←h.1]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl h.2.2.2.2.1
  have h2:SafeComponent.Connected step Palindrome (N k c b d) (11*P k c b):=by
    rw [←h.2.1]
    exact SafeComponent.Connected.forward h1 h.2.2.2.2.2.1
  rw [←h.2.2.1] at h2
  exact SafeComponent.Connected.backward h2 h.2.2.2.2.2.2.2

#print axioms source_factor
#print axioms even_bounds
#print axioms even_component

end Fusion196.OverlapPayloadRelay
