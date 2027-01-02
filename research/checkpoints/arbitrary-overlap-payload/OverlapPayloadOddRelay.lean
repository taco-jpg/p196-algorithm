import OverlapPayloadRelay

namespace Fusion196.OverlapPayloadRelay
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.PlusRankCrossing (evalB eval_zip eval_scale Rel rel_eval)
open DecimalDigits ExactLengthResidues
open Fusion196.AdjacentBlockAlias (cat valCat catBound)
set_option autoImplicit false
set_option linter.unusedVariables false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def H (k : Nat) : Nat := 10^(k+3)
theorem H_eq (k : Nat) : H k=10*T k := by simp [H,T,Nat.pow_succ,Nat.mul_comm]

def oa (j e d : Nat) := 100*j+10*e+d
def od (e d : Nat) := e-d
def o0 (k j b e d : Nat) : List Block :=
 [(k+2,T k-1),(k+3,H k-oa j e d-1),(k+2,T k-b),(k+3,oa j e d-1),(1,b)]
def o1 (k j b e d : Nat) : List Block :=
 [(k+3,od e d*T k+10*D k j+b-1),(k+2,T k-10*j-od e d-11),
  (k+3,(10-od e d)*T k-10*D k j+1-2*b),(k+2,10*j+od e d-1),(2,b+10)]
def op (k j b e d : Nat) : List Block :=
 [(k+3,od e d*T k+10*D k j+b),(k+2,T k-10*j-od e d-2),
  (k+3,(9-od e d)*T k-10*D k j+m b-10),(k+2,10*j+od e d),(1,b)]
def ON (k j b e d : Nat) := num (o0 k j b e d)
def OY (k j b e d : Nat) := num (o1 k j b e d)
def OP (k j b e d : Nat) := num (op k j b e d)

theorem o0_bounded (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (o0 k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  simp [o0,Bounded,oa,T,H] at *
  all_goals omega

theorem o1_bounded (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (o1 k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have h0:od e d*T k≤8*T k:=Nat.mul_le_mul_right _ hδ.2
  have h1:1*T k≤od e d*T k:=Nat.mul_le_mul_right _ hδ.1
  have h2:2*T k≤(10-od e d)*T k:=Nat.mul_le_mul_right _ (by omega)
  have h3:(10-od e d)*T k≤9*T k:=Nat.mul_le_mul_right _ (by omega)
  simp [o1,Bounded,T,H] at *
  all_goals omega

theorem op_bounded (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (op k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have h0:od e d*T k≤8*T k:=Nat.mul_le_mul_right _ hδ.2
  have h1:1*T k≤od e d*T k:=Nat.mul_le_mul_right _ hδ.1
  have h2:1*T k≤(9-od e d)*T k:=Nat.mul_le_mul_right _ (by omega)
  have h3:(9-od e d)*T k≤8*T k:=Nat.mul_le_mul_right _ (by omega)
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  simp [op,Bounded,T,H] at *
  all_goals omega

theorem ofull0 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (o0 k j b e d) := by
  have h:=o0_bounded k j b e d hg hb hb9 hd hde he9
  simp only [o0,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by omega) (by omega)))))

theorem ofull1 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (o1 k j b e d) := by
  have h:=o1_bounded k j b e d hg hb hb9 hd hde he9
  simp only [o1,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 2 (b+10) (by decide) (by simp) (by omega)))))

theorem ofullp (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (op k j b e d) := by
  have h:=op_bounded k j b e d hg hb hb9 hd hde he9
  simp only [op,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by omega) (by omega)))))

theorem on_eval (k j b e d : Nat) :
    ON k j b e d=evalB (T k) [T k-1,H k-oa j e d-1,10*(T k-b),10*(oa j e d-1),100*b] := by
  simp only [ON,o0,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem oy_eval (k j b e d : Nat) :
    OY k j b e d=evalB (T k) [od e d*T k+10*D k j+b-1,10*(T k-10*j-od e d-11),
      10*((10-od e d)*T k-10*D k j+1-2*b),100*(10*j+od e d-1),100*(b+10)] := by
  simp only [OY,o1,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem op_eval (k j b e d : Nat) :
    OP k j b e d=evalB (T k) [od e d*T k+10*D k j+b,10*(T k-10*j-od e d-2),
      10*((9-od e d)*T k-10*D k j+m b-10),100*(10*j+od e d),100*b] := by
  simp only [OP,op,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem on_rev (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (ON k j b e d)=evalB (T k)
      [b+10*paddedReverse (k+3) (oa j e d-1),100*paddedReverse (k+2) (T k-b),
       100*paddedReverse (k+3) (H k-oa j e d-1),1000*(T k-1),0] := by
  unfold ON
  rw [actual_reverse _ (o0_bounded k j b e d hg hb hb9 hd hde he9) (ofull0 k j b e d hg hb hb9 hd hde he9)]
  simp only [o0,backwards,scale,one_top_rev b (by omega),reverse_nines,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (100:Nat)=10*10 by decide,show (1000:Nat)=10*10*10 by decide]
  simp only [Nat.one_mul,Nat.mul_one,Nat.pow_one,show paddedReverse (k+2) (T k-1)=T k-1 by unfold T;exact reverse_nines _]
  ac_rfl

theorem oy_rev (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (OY k j b e d)=evalB (T k)
      [10*b+1+100*paddedReverse (k+2) (10*j+od e d-1),
       100*paddedReverse (k+3) ((10-od e d)*T k-10*D k j+1-2*b),
       1000*paddedReverse (k+2) (T k-10*j-od e d-11),
       1000*paddedReverse (k+3) (od e d*T k+10*D k j+b-1),0] := by
  unfold OY
  rw [actual_reverse _ (o1_bounded k j b e d hg hb hb9 hd hde he9) (ofull1 k j b e d hg hb hb9 hd hde he9)]
  simp only [o1,backwards,scale,two_top_rev b (by omega),evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (10:Nat)^2=100 by decide,show (100:Nat)=10*10 by decide,show (1000:Nat)=10*10*10 by decide]
  simp only [Nat.one_mul,Nat.mul_one]
  ac_rfl

theorem rev_oa (k j b e d : Nat)(hg:Good k j b)(hd:1≤d)(hd9:d≤9)(he9:e≤9):
    paddedReverse (k+3) (oa j e d-1)=(d-1)*T k+e*U k+D k j := by
  have h : oa j e d-1=10*(10*j+e)+(d-1):=by unfold oa;omega
  rw [h,show k+3=(k+2)+1 by omega,reverse_succ]
  rw [show (10*(10*j+e)+(d-1))/10=10*j+e by omega,
      show (10*(10*j+e)+(d-1))%10=d-1 by omega,rev_ten _ _ _ hg.1 (by omega)]
  unfold T
  ac_rfl

theorem rev_oac (k j b e d : Nat)(hg:Good k j b)(hd9:d≤9)(he9:e≤9):
    paddedReverse (k+3) (H k-oa j e d-1)+d*T k+e*U k+D k j+1=H k := by
  have hc: j+1<U k:=(bounds k j b hg).2.1
  have ht:= (pow_rel k).1
  have hh:=H_eq k
  have ha:oa j e d<H k := by unfold oa;omega
  have h:=reverse_complement (k+3) (oa j e d) ha
  have hr:paddedReverse (k+3) (oa j e d)=d*T k+e*U k+D k j:=by
    rw [show oa j e d=10*(10*j+e)+d by unfold oa;omega,show k+3=(k+2)+1 by omega,reverse_succ]
    rw [show (10*(10*j+e)+d)/10=10*j+e by omega,
      show (10*(10*j+e)+d)%10=d by omega,rev_ten _ _ _ hg.1 (by omega)]
    unfold T
    ac_rfl
  change paddedReverse (k+3) (H k-1-oa j e d)+paddedReverse (k+3) (oa j e d)+1=H k at h
  rw [hr,show H k-1-oa j e d=H k-oa j e d-1 by omega] at h
  omega

theorem ofirst (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (ON k j b e d)=OY k j b e d := by
  let z:=T k
  let h:=H k
  let a:=oa j e d
  let K:=D k j
  let D:=od e d
  let rh:=paddedReverse (k+3) (a-1)
  let rb:=paddedReverse (k+2) (z-b)
  let rl:=paddedReverse (k+3) (h-a-1)
  obtain ⟨hj0,hj2,hK,hK9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:h=10*z := H_eq k
  have hp:=pp k
  have hD:D=e-d:=rfl
  have hd8:d≤8:=by omega
  have hD1:1≤D ∧ D≤8:=by omega
  have hA:a=100*j+10*e+d:=rfl
  have hK1:10*K+2*b<z:=by dsimp [K,z];omega
  have hJ1:10*j+D+11<z:=by dsimp [z];omega
  have h1:rh=(d-1)*z+e*U k+K:=rev_oa k j b e d hg hd (by omega) he9
  have h2:rb+1=(11-b)*U k:=reverse_b k b hb hb9
  have h3:rl+d*z+e*U k+K+1=h:=rev_oac k j b e d hg (by omega) he9
  have hzD:D*z+d*z=e*z:=by rw [←Nat.add_mul];congr 1;omega
  have hμ:(d-1)*z+z=d*z:=by
    calc _=((d-1)+1)*z:=by simp [Nat.add_mul]
         _=_:=by rw [Nat.sub_add_cancel hd]
  have hscale:10*(U k)=z:=ht.symm
  have hμ1:10*(e*U k)=e*z:=by rw [←hscale];ac_rfl
  have hμ2:100*((11-b)*U k)=10*(11-b)*z:=by rw [←hscale,show (100:Nat)=10*10 by decide];ac_rfl
  have hμ3:100*(e*U k)=10*e*z:=by rw [←hscale,show (100:Nat)=10*10 by decide];ac_rfl
  have hy0: D*z+10*K+b-1<h:=by
    have ht0:=Nat.mul_le_mul_right z hD1.2
    omega
  have hy2:10*K+2*b≤(10-D)*z:=by
    have hh0:=Nat.mul_le_mul_right z (show 1≤10-D by omega)
    simp only [Nat.one_mul] at hh0
    omega
  have hrel:Rel z 0 0 [z-1+b+10*rh,h-a-1+100*rb,10*(z-b)+100*rl,10*(a-1)+1000*(z-1),100*b]
    [D*z+10*K+b-1,10*(z-10*j-D-11),10*((10-D)*z-10*K+1-2*b),100*(10*j+D-1),100*(b+10)] := by
    refine .cons (dl:=11*d-9) (dr:=0) ?_ ?_
    · rw [h1]
      simp only [Nat.mul_add]
      rw [hμ1,show z*(11*d-9)=11*(d*z)-9*z by rw [Nat.mul_sub_left_distrib];congr 1 <;> ac_rfl]
      have hm:=congrArg (fun n:Nat=>10*n) hμ
      simp only [Nat.mul_add] at hm
      omega
    refine .cons (dl:=10*(11-b)) (dr:=0) ?_ ?_
    · have hb':=congrArg (fun n:Nat=>100*n) h2
      simp only [Nat.mul_add,Nat.mul_one] at hb'
      rw [hμ2] at hb'
      rw [show z*(10*(11-b))=10*(11-b)*z by ac_rfl]
      omega
    refine .cons (dl:=910-110*d) (dr:=0) ?_ ?_
    · have hr':=congrArg (fun n:Nat=>100*n) h3
      simp only [Nat.mul_add,Nat.mul_one] at hr'
      rw [hμ3,show 100*h=1000*z by rw [hh];rw [show (1000:Nat)=100*10 by decide];ac_rfl] at hr'
      have hm0:(10-D)*z=10*z-D*z:=by rw [Nat.mul_sub_right_distrib]
      have hmul0:(10-D)*z+D*z=10*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤10)]
      have hmcarry:z*(910-110*d)+110*(d*z)=910*z:=by rw [Nat.mul_comm z,show 110*(d*z)=(110*d)*z by ac_rfl,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have hcb:10*(11-b)=110-10*b:=by rw [Nat.mul_sub_left_distrib]
      rw [hcb]
      omega
    refine .cons (dl:=1000) (dr:=0) ?_ ?_
    · simp only [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm z 1000];omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [on_rev k j b e d hg hb hb9 hd hde he9,on_eval,oy_eval]
  rw [←eval_zip _ _ _ (by rfl)]
  simpa only [List.zipWith,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] using he

theorem oy_r0 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+3) (od e d*T k+10*D k j+b-1)=od e d+10*(j+(b-1)*U k) := by
  have hd0:10*D k j+b-1<T k:=by have h:=bounds k j b hg;have hp:=pp k;rw [(pow_rel k).1,(pow_rel k).2];omega
  have hd1:od e d<10:=by unfold od;omega
  have he:od e d*T k+10*D k j+b-1=(10*D k j+b-1)+T k*od e d:=by
    rw [Nat.mul_comm (T k) (od e d)]
    have hh:1≤10*D k j+b:=by omega
    calc _=od e d*T k+(10*D k j+b)-1:=by ac_rfl
         _=od e d*T k+(10*D k j+b-1):=by rw [Nat.add_sub_assoc hh]
         _=_:=by ac_rfl
  rw [he]
  have hrev:=reverse_blocks (k+2) 1 (10*D k j+b-1) (od e d) hd0 hd1
  change paddedReverse (k+3) (10*D k j+b-1+T k*od e d)=_ at hrev
  rw [hrev,one_top_rev _ hd1,e1_ra0 k j b hg hb hb9,Nat.pow_one]
theorem oy_r1 (k j b e d : Nat)(hg:Good k j b)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+2) (T k-10*j-od e d-11)+od e d*U k+D k j+V k+1=T k := by
  have hj: j+1<U k:=(bounds k j b hg).2.1
  have hT: T k=10*U k:=(pow_rel k).1
  have hδ:od e d<10:=by unfold od;omega
  have hlt:10*(j+1)+od e d<T k:=by omega
  have h:=reverse_complement (k+2) (10*(j+1)+od e d) hlt
  change paddedReverse (k+2) (T k-1-(10*(j+1)+od e d))+paddedReverse (k+2) (10*(j+1)+od e d)+1=T k at h
  rw [rev_ten _ _ _ hj hδ,rev_c_succ _ _ _ hg,show T k-1-(10*(j+1)+od e d)=T k-10*j-od e d-11 by omega] at h
  omega

theorem oy_r2 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+3) ((10-od e d)*T k-10*D k j+1-2*b)=
      (9-od e d)+10*paddedReverse (k+2) (T k-10*D k j+1-2*b) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  have hp:=pp k
  have ht:= (pow_rel k).1
  have hu:= (pow_rel k).2
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have hr:T k-10*D k j+1-2*b<T k:=by omega
  have he: (10-od e d)*T k-10*D k j+1-2*b=(T k-10*D k j+1-2*b)+T k*(9-od e d) := by
    have hh:(9-od e d)*T k+T k=(10-od e d)*T k:=by
      calc _=((9-od e d)+1)*T k:=by simp [Nat.add_mul]
           _=_:=by congr 1;omega
    have h0:1≤(9-od e d):=by omega
    have h1:=Nat.mul_le_mul_right (T k) h0
    simp only [Nat.one_mul] at h1
    rw [Nat.mul_comm (T k) (9-od e d)]
    omega
  rw [he]
  have hδ9:9-od e d<10:=by omega
  have hrev:=reverse_blocks (k+2) 1 (T k-10*D k j+1-2*b) (9-od e d) hr hδ9
  change paddedReverse (k+3) (T k-10*D k j+1-2*b+T k*(9-od e d))=_ at hrev
  rw [hrev,one_top_rev _ hδ9,Nat.pow_one]

theorem oy_r3 (k j b e d : Nat)(hg:Good k j b)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+2) (10*j+od e d-1)=D k j+(od e d-1)*U k := by
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  rw [show 10*j+od e d-1=10*j+(od e d-1) by omega,rev_ten _ _ _ hg.1 (by omega)]
  rfl

theorem osecond (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (OY k j b e d)=11*OP k j b e d := by
  let z:=T k
  let c:=D k j
  let D:=od e d
  let M:=m b
  let K:=kap b
  let L:=90-K
  let r0:=paddedReverse (k+3) (D*z+10*c+b-1)
  let r1:=paddedReverse (k+2) (z-10*j-D-11)
  let r2:=paddedReverse (k+3) ((10-D)*z-10*c+1-2*b)
  let r3:=paddedReverse (k+2) (10*j+D-1)
  obtain ⟨hj0,hj2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hp:=pp k
  have hz:z=100*V k:=by unfold z;omega
  have hz0:0<z:=by omega
  have hδ:1≤D ∧ D≤8:=by unfold D od;omega
  have hM:1≤M ∧ M≤9:=by unfold M m;split<;>omega
  have hK:K≤90 ∧ K+2*b+11*M=101:=kap_mid b hb hb9
  have hL:L+K=90:=Nat.sub_add_cancel hK.1
  have hj1:10*j+D+11<z:=by unfold z;omega
  have hy2:10*c+2*b≤(10-D)*z:=by
    have hx:=Nat.mul_le_mul_right z (show 1≤10-D by omega)
    simp only [Nat.one_mul] at hx
    unfold z c at *
    omega
  have hp2:10*c+10≤(9-D)*z+M:=by
    have hx:=Nat.mul_le_mul_right z (show 1≤9-D by omega)
    simp only [Nat.one_mul] at hx
    unfold z c at *
    omega
  have g0:r0=D+10*(j+(b-1)*U k):=oy_r0 k j b e d hg hb hb9 hd hde he9
  have g1:r1+D*U k+c+V k+1=z:=oy_r1 k j b e d hg hd hde he9
  have g2:r2=(9-D)+10*paddedReverse (k+2) (z-10*c+1-2*b):=oy_r2 k j b e d hg hb hb9 hd hde he9
  have g3:r3=c+(D-1)*U k:=oy_r3 k j b e d hg hd hde he9
  have h0:1000*r0=1000*D+10000*j+1000*(b-1)*z:=by
    rw [g0];simp only [Nat.mul_add]
    rw [show 1000*(10*((b-1)*U k))=1000*(b-1)*z by rw [←show 10*U k=z from ht.symm];ac_rfl]
    omega
  have h1:1000*r1+100*D*z+1000*c+10*z+1000=1000*z:=by
    have h:=congrArg (fun n:Nat=>1000*n) g1
    simp only [Nat.mul_add,Nat.mul_one] at h
    rw [show 1000*(D*U k)=100*D*z by rw [←show 10*U k=z from ht.symm];ac_rfl,
      show 1000*V k=10*z by omega] at h
    exact h
  have h2:100*r2+1000*j+100+100*D+10*K*z=1000*z:=by
    have h:=e1_ra2 k j b hg hb hb9
    change 100*paddedReverse (k+2) (z-10*c+1-2*b)+100*j+100+K*z=100*z at h
    have h':=congrArg (fun n:Nat=>10*n) h
    simp only [Nat.mul_add,Nat.mul_one] at h'
    rw [g2];simp only [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_assoc]
    omega
  have h3:100*r3+10*z=100*c+10*D*z:=by
    rw [g3,Nat.mul_add,show 100*((D-1)*U k)=10*(D-1)*z by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl]
    have hh0:(D-1)*z+z=D*z:=by
      calc _=((D-1)+1)*z:=by simp [Nat.add_mul]
           _=_:=by rw [Nat.sub_add_cancel hδ.1]
    have hh1:=congrArg (fun n:Nat=>10*n) hh0
    simp only [Nat.mul_add,←Nat.mul_assoc] at hh1
    omega
  have hLK:L*z+K*z=90*z:=by rw [←Nat.add_mul,hL]
  simp only [Nat.mul_assoc] at h0 h1 h2 h3
  have hDmul:(10-D)*z=D*z * 0+(9-D)*z+z:=by
    simp only [Nat.mul_zero,Nat.zero_add]
    calc _=((9-D)+1)*z:=by congr 1;omega
         _=_:=by simp [Nat.add_mul]
  have hj20:10*j+D+2≤z:=by omega
  have hy0:1≤D*z+10*c+b:=by omega
  have hp20:10≤(9-D)*z-10*c+M:=by omega
  have hpd:(9-D)*z≥10*c := by
    have h0:=Nat.mul_le_mul_right z (show 1≤9-D by omega)
    simp only [Nat.one_mul] at h0
    unfold c z at *
    omega
  have hrel:Rel z 0 0
    [D*z+10*c+b-1+100*r3+10*b+1,10*(z-10*j-D-11)+100*r2,
     10*((10-D)*z-10*c+1-2*b)+1000*r1,100*(10*j+D-1)+1000*r0,100*(b+10)]
    [11*(D*z+10*c+b),110*(z-10*j-D-2),110*((9-D)*z-10*c+M-10),1100*(10*j+D),1100*b] := by
    refine .cons (dl:=0) (dr:=10) ?_ ?_
    · omega
    refine .cons (dl:=10*L) (dr:=0) ?_ ?_
    · rw [show z*(10*L)=10*(L*z) by ac_rfl]
      omega
    refine .cons (dl:=100) (dr:=0) ?_ ?_
    · have hm:(10-D)*z=(9-D)*z+z:=by
        calc _=((9-D)+1)*z:=by congr 1;omega
             _=_ := by simp [Nat.add_mul]
      rw [hm]
      have hcross:(9-D)*z+D*z=9*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤9)]
      simp only [Nat.mul_assoc] at *
      omega
    refine .cons (dl:=1000*(b-1)) (dr:=0) ?_ ?_
    · rw [show z*(1000*(b-1))=1000*((b-1)*z) by ac_rfl]
      omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [oy_rev k j b e d hg hb hb9 hd hde he9,oy_eval,op_eval]
  change evalB z [D*z+10*c+b-1,10*(z-10*j-D-11),10*((10-D)*z-10*c+1-2*b),100*(10*j+D-1),100*(b+10)]+evalB z [10*b+1+100*r3,100*r2,1000*r1,1000*r0,0]=11*evalB z [D*z+10*c+b,10*(z-10*j-D-2),10*((9-D)*z-10*c+M-10),100*(10*j+D),100*b]
  rw [←eval_zip _ _ _ (by rfl)]
  calc
    _=evalB z [11*(D*z+10*c+b),110*(z-10*j-D-2),110*((9-D)*z-10*c+M-10),1100*(10*j+D),1100*b] := by
      simpa only [List.zipWith,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] using he
    _=_:=by
      have hh:=eval_scale z 11 [D*z+10*c+b,10*(z-10*j-D-2),10*((9-D)*z-10*c+M-10),100*(10*j+D),100*b]
      simp only [List.map_cons,List.map_nil,←Nat.mul_assoc,show (11:Nat)*10=110 by decide,show (11:Nat)*100=1100 by decide] at hh
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

theorem op_r0 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+3) (od e d*T k+10*D k j+b)=od e d+10*(j+b*U k) := by
  have hd0:10*D k j+b<T k:=by have h:=bounds k j b hg;have hp:=pp k;rw [(pow_rel k).1,(pow_rel k).2];omega
  have hd1:od e d<10:=by unfold od;omega
  rw [show od e d*T k+10*D k j+b=10*D k j+b+T k*od e d by ac_rfl]
  have hrev:=reverse_blocks (k+2) 1 (10*D k j+b) (od e d) hd0 hd1
  change paddedReverse (k+3) (10*D k j+b+T k*od e d)=_ at hrev
  rw [hrev,one_top_rev _ hd1,Nat.pow_one,rev_ten _ _ _ (bounds k j b hg).2.2.1 (by omega),rev_d _ _ _ hg]

theorem op_r1 (k j b e d : Nat)(hg:Good k j b)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+2) (T k-10*j-od e d-2)+(od e d+1)*U k+D k j+1=T k := by
  have hj:=hg.1
  have hT:= (pow_rel k).1
  have hδ:od e d+1<10:=by unfold od;omega
  have hlt:10*j+(od e d+1)<T k:=by omega
  have h:=reverse_complement (k+2) (10*j+(od e d+1)) hlt
  change paddedReverse (k+2) (T k-1-(10*j+(od e d+1)))+paddedReverse (k+2) (10*j+(od e d+1))+1=T k at h
  rw [rev_ten _ _ _ hj hδ,show T k-1-(10*j+(od e d+1))=T k-10*j-od e d-2 by omega] at h
  unfold D
  omega
theorem op_r2 (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+3) ((9-od e d)*T k-10*D k j+m b-10)+10*j+od e d+2=(m b+1)*T k := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  have hp:=pp k
  have ht:= (pow_rel k).1
  have hu:= (pow_rel k).2
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  have hL:10*D k j+(9-m b)<T k:=by omega
  have hp1:T k-10*D k j+m b-10<T k:=by omega
  have hr:=reverse_complement (k+2) (10*D k j+(9-m b)) hL
  change paddedReverse (k+2) (T k-1-(10*D k j+(9-m b)))+paddedReverse (k+2) (10*D k j+(9-m b))+1=T k at hr
  rw [rev_ten _ _ _ hD (by omega),rev_d _ _ _ hg,
    show T k-1-(10*D k j+(9-m b))=T k-10*D k j+m b-10 by omega] at hr
  have hmul:(8-od e d)*T k+T k=(9-od e d)*T k:=by
    calc _=((8-od e d)+1)*T k:=by simp [Nat.add_mul]
         _=_:=by congr 1;omega
  have he: (9-od e d)*T k-10*D k j+m b-10=(T k-10*D k j+m b-10)+T k*(8-od e d) := by
    rw [Nat.mul_comm (T k) (8-od e d)]
    omega
  rw [he]
  have hδ9:8-od e d<10:=by omega
  have hrev:=reverse_blocks (k+2) 1 (T k-10*D k j+m b-10) (8-od e d) hp1 hδ9
  change paddedReverse (k+3) (T k-10*D k j+m b-10+T k*(8-od e d))=_ at hrev
  rw [hrev,one_top_rev _ hδ9,Nat.pow_one]
  have hm0:(9-m b)*T k+m b*T k=9*T k:=by rw [←Nat.add_mul,Nat.sub_add_cancel hm.2]
  have hm1:=congrArg (fun n:Nat=>10*n) hr
  simp only [Nat.mul_add,Nat.mul_one] at hm1
  rw [show 10*((9-m b)*U k)=(9-m b)*T k by rw [ht];ac_rfl] at hm1
  simp only [Nat.add_mul,Nat.one_mul]
  omega
theorem op_rev (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (OP k j b e d)=OP k j b e d := by
  let z:=T k
  let c:=D k j
  let D:=od e d
  let M:=m b
  let r0:=paddedReverse (k+3) (D*z+10*c+b)
  let r1:=paddedReverse (k+2) (z-10*j-D-2)
  let r2:=paddedReverse (k+3) ((9-D)*z-10*c+M-10)
  let r3:=paddedReverse (k+2) (10*j+D)
  have h0:r0=D+10*(j+b*U k):=op_r0 _ _ _ _ _ hg hb hb9 hd hde he9
  have h1:r1+(D+1)*U k+c+1=z:=op_r1 _ _ _ _ _ hg hd hde he9
  have h2:r2+10*j+D+2=(M+1)*z:=op_r2 _ _ _ _ _ hg hb hb9 hd hde he9
  have hD: D<10:=by unfold D od;omega
  have h3:r3=c+D*U k:=rev_ten _ _ _ hg.1 hD
  obtain ⟨hj0,hj2,hK,hK9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hp:=pp k
  have hz:z=100*V k:=by unfold z;omega
  have hδ:1≤D ∧ D≤8:=by unfold D od;omega
  have hM:1≤M ∧ M≤9:=by unfold M m;split<;>omega
  have hJ:10*j+D+2≤z:=by unfold z;omega
  have hP2:10*c+10≤(9-D)*z+M:=by
    have hh:=Nat.mul_le_mul_right z (show 1≤9-D by omega)
    simp only [Nat.one_mul] at hh
    unfold z c at *
    omega
  have he0:10*r3=10*c+D*z:=by rw [h3,Nat.mul_add,show 10*(D*U k)=D*z by rw [←show 10*U k=z from ht.symm];ac_rfl]
  have he1:=congrArg (fun n:Nat=>100*n) h1
  simp only [Nat.mul_add,Nat.mul_one] at he1
  rw [show 100*((D+1)*U k)=10*(D+1)*z by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl] at he1
  have he2:=congrArg (fun n:Nat=>10*n) h2
  simp only [Nat.mul_add,Nat.mul_one] at he2
  have he3:100*r0=100*D+1000*j+100*b*z:=by
    rw [h0];simp only [Nat.mul_add,Nat.mul_assoc]
    have hh:1000*(b*U k)=100*b*z:=by rw [←show 10*U k=z from ht.symm,show (1000:Nat)=100*10 by decide];ac_rfl
    simp only [Nat.mul_assoc] at hh ⊢
    omega
  have hsum:(9-D)*z+D*z=9*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤9)]
  have hprod1:10*(D+1)*z=10*(D*z)+10*z:=by simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  have hprod2:10*((M+1)*z)=10*(M*z)+10*z:=by simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  have hrel:Rel z 0 0 [b+10*r3,10*r2,100*r1,100*r0,0]
       [D*z+10*c+b,10*(z-10*j-D-2),10*((9-D)*z-10*c+M-10),100*(10*j+D),100*b] := by
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10*M) (dr:=0) ?_ ?_
    · rw [show z*(10*M)=10*(M*z) by ac_rfl]
      rw [hprod2] at he2
      omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · rw [hprod1] at he1
      omega
    refine .cons (dl:=100*b) (dr:=0) ?_ ?_
    · rw [show z*(100*b)=100*(b*z) by ac_rfl]
      simp only [Nat.mul_assoc] at he3 ⊢
      omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold OP
  rw [actual_reverse _ (op_bounded k j b e d hg hb hb9 hd hde he9) (ofullp k j b e d hg hb hb9 hd hde he9)]
  have hback:backwards (op k j b e d)=evalB z [b+10*r3,10*r2,100*r1,100*r0,0] := by
    unfold op
    simp only [backwards,scale,one_top_rev b (by omega),evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (10:Nat)^1=10 by decide,show (100:Nat)=10*10 by decide,z,r0,r1,r2,r3,c,D,M]
    simp only [Nat.one_mul,Nat.mul_one]
    ac_rfl
  rw [hback,←show OP k j b e d=num (op k j b e d) from rfl,op_eval]
  exact he

theorem odd_pad_formula (n i : Nat) : paddedDigits n i=n/10^i%10 := by
  induction i generalizing n with
  | zero=> simp [paddedDigits]
  | succ i ih=> rw [paddedDigits,ih,Nat.div_div_eq_div_mul,Nat.pow_succ];rw [Nat.mul_comm]

theorem odd_rev_units (k j b : Nat)(hg:Good k j b) :
    D k j%10=j/V k%10 := by
  have hD:= (bounds k j b hg).2.2.1
  have hv:=paddedDigits_value (D k j) (k+1) hD
  have hi:=value_injective (paddedDigits (D k j)) (reflected (paddedDigits j) (k+1)) (k+1)
    (fun i _=>paddedDigits_bound _ i) (fun i _=>paddedDigits_bound _ _) (by rw [hv];rfl)
  have hh:=hi 0 (by omega)
  simpa [reflected,odd_pad_formula,V] using hh

theorem odd_source_safe (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (ON k j b e d) := by
  intro hpal
  have h:=ofirst k j b e d hg hb hb9 hd hde he9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have hclaim:2*ON k j b e d=OY k j b e d:=by omega
  rw [on_eval,oy_eval] at hclaim
  let z:=T k
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hz:2<z:=by unfold z;omega
  have hn:10*D k j+b-1<z-2:=by unfold z;omega
  have hm:=congrArg (fun n:Nat=>n%z) hclaim
  change (2*evalB z [z-1,H k-oa j e d-1,10*(z-b),10*(oa j e d-1),100*b])%z=
    evalB z [od e d*z+10*D k j+b-1,10*(z-10*j-od e d-11),10*((10-od e d)*z-10*D k j+1-2*b),100*(10*j+od e d-1),100*(b+10)]%z at hm
  have hsplit:2*(z-1)=z+(z-2):=by omega
  have hL:(2*evalB z [z-1,H k-oa j e d-1,10*(z-b),10*(oa j e d-1),100*b])%z=z-2:=by
    rw [Nat.mul_mod,evalB_mod_self _ _ _ (by omega:z-1<z),Nat.mod_eq_of_lt hz,hsplit,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:z-2<z)]
  have hR:evalB z [od e d*z+10*D k j+b-1,10*(z-10*j-od e d-11),10*((10-od e d)*z-10*D k j+1-2*b),100*(10*j+od e d-1),100*(b+10)]%z=10*D k j+b-1:=by
    have he:od e d*z+10*D k j+b-1=(10*D k j+b-1)+z*od e d:=by
      rw [Nat.mul_comm z (od e d)]
      omega
    rw [he]
    simp only [evalB]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,
      Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:10*D k j+b-1<z)]
  rw [hL,hR] at hm
  omega

theorem odd_y_safe_high (k j b e d : Nat)(hg:Good k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (OY k j b e d) := by
  intro hpal
  have h:=osecond k j b e d hg (by omega) hb9 hd hde he9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have heq:2*OY k j b e d=11*OP k j b e d:=by omega
  rw [oy_eval,op_eval] at heq
  have hm:=congrArg (fun n:Nat=>n%10) heq
  dsimp only at hm
  rw [Nat.mul_mod,Nat.mul_mod 11 _,evalB_mod10,evalB_mod10] at hm
  have hz:T k%10=0:=by rw [(pow_rel k).1];simp
  have hδ:od e d*T k%10=0:=by rw [Nat.mul_mod,hz];simp
  omega

theorem op_digit_lo (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    bw (op k j b e d) 0=b ∧ bw (op k j b e d) 1=D k j%10 := by
  have hδ:od e d*T k=10*(od e d*U k):=by rw [(pow_rel k).1];ac_rfl
  rw [show bw (op k j b e d) 0=paddedDigits (od e d*T k+10*D k j+b) 0 by simp [bw,op,cat],
    show bw (op k j b e d) 1=paddedDigits (od e d*T k+10*D k j+b) 1 by simp [bw,op,cat]]
  simp only [odd_pad_formula,Nat.pow_zero,Nat.div_one,Nat.pow_one]
  rw [hδ]
  have hu:U k%10=0:=by rw [(pow_rel k).2];simp
  have hm:(od e d*U k)%10=0:=by rw [Nat.mul_mod,hu];simp
  omega

theorem op_digit_center (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    bw (op k j b e d) (2*(k+2)+1)=m b ∧
    bw (op k j b e d) (2*(k+2))=9-D k j%10 := by
  have hT: T k=10*U k:=(pow_rel k).1
  have hU: U k=10*V k:=(pow_rel k).2
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  obtain ⟨hj0,hj2,hD,hD9⟩:=bounds k j b hg
  have hR:10*D k j+10≤(9-od e d)*T k+m b:=by
    have hh:=Nat.mul_le_mul_right (T k) (show 1≤9-od e d by omega)
    simp only [Nat.one_mul] at hh
    omega
  have hp1:(9-od e d)*T k=10*((9-od e d)*U k):=by rw [hT];ac_rfl
  have hV:0<V k:=pp k
  have hp2:j/V k<10:=(Nat.div_lt_iff_lt_mul hV).mpr (by omega)
  have hp3:j%V k<V k:=Nat.mod_lt _ hV
  have hJ:j=(j/V k)*V k+j%V k:=by
    have h:=Nat.div_add_mod j (V k)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hL:10*j+od e d+2≤T k:=by omega
  have hrev:=odd_rev_units k j b hg
  rw [show bw (op k j b e d) (2*(k+2)+1)=paddedDigits ((9-od e d)*T k-10*D k j+m b-10) 0 by simp [bw,op,cat,show ¬2*(k+2)+1<k+3 by omega,show 2*(k+2)+1-(k+3)=k+2 by omega,show ¬k+2<k+2 by omega] <;> omega,
      show bw (op k j b e d) (2*(k+2))=paddedDigits (T k-10*j-od e d-2) (k+1) by simp [bw,op,cat,show ¬2*(k+2)<k+3 by omega,show 2*(k+2)-(k+3)=k+1 by omega,show k+1<k+2 by omega] <;> omega]
  simp only [odd_pad_formula,Nat.pow_zero,Nat.div_one,show 10^(k+1)=U k from rfl]
  constructor
  · rw [hp1] at hR ⊢
    omega
  · rw [hrev,Nat.mod_eq_of_lt hp2]
    have he1:(T k-10*j-od e d-2)=U k*(9-j/V k)+(U k-10*(j%V k)-od e d-2):=by
      rw [Nat.mul_sub_left_distrib]
      have hh:U k*(j/V k)=10*((j/V k)*V k):=by rw [hU];ac_rfl
      have hx:10*(j%V k)+od e d+2≤U k:=by omega
      have hMul:U k*(j/V k)≤9*U k:=by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega)
      rw [hh] at *
      omega
    rw [he1,Nat.add_comm,Nat.add_mul_div_left _ _ (show 0<U k by omega)]
    rw [Nat.div_eq_of_lt (by omega:U k-10*(j%V k)-od e d-2<U k),Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 9 _) (by decide))]

theorem odd_endpoint_safe_high (k j b e d : Nat)(hg:Good k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (11*OP k j b e d) := by
  let ds:=bw (op k j b e d)
  let L:=width (op k j b e d)
  have hc:Canonical (OP k j b e d) ds L:=bw_canonical _ (op_bounded k j b e d hg (by omega) hb9 hd hde he9) (ofullp k j b e d hg (by omega) hb9 hd hde he9)
  have hsym:∀i,i<L→ds i=ds (L-1-i):= (palindrome_value_iff ds L hc.2.1 (Or.inr hc.2.2.1)).mp
    (by rw [hc.2.2.2];exact op_rev k j b e d hg (by omega) hb9 hd hde he9)
  have hn:Fusion196.NearPalindromeEleven.NearPal ds L:=by
    intro i hi;exact Or.inl (hsym i hi)
  intro hp
  have hh:=(Fusion196.NearPalindromeEleven.eleven_near_pal_iff (OP k j b e d) ds L hc hn).mp hp
  have hL:L=4*(k+2)+3:=by simp [L,op,width];omega
  have h1:=hh.2 1 (by omega)
  have h2:=hh.2 (2*(k+2)+1) (by omega)
  unfold Fusion196.NearPalindromeEleven.raw at h1 h2
  rw [if_pos (by omega:1<L),if_neg (by decide:1≠0),Nat.sub_self] at h1
  rw [if_pos (by omega:2*(k+2)+1<L),if_neg (by omega:2*(k+2)+1≠0),show 2*(k+2)+1-1=2*(k+2) by omega] at h2
  change bw (op k j b e d) 1+bw (op k j b e d) 0≤9 at h1
  change bw (op k j b e d) (2*(k+2)+1)+bw (op k j b e d) (2*(k+2))≤9 at h2
  obtain ⟨h0,ha⟩:=op_digit_lo k j b e d hg (by omega) hb9 hd hde he9
  obtain ⟨hm,hc⟩:=op_digit_center k j b e d hg (by omega) hb9 hd hde he9
  rw [ha,h0] at h1
  rw [hm,hc] at h2
  unfold m at h2
  rw [if_neg (by omega:¬b≤5)] at h2
  omega

def GoodR (k j b : Nat) : Prop := Good k j b ∧ 6≤b ∧ 1≤k ∧ D k j%10≤7

theorem good_shift (k j b : Nat)(hg:GoodR k j b):
    Good k (j+V k) b ∧ D k (j+V k)=D k j+1 := by
  obtain ⟨hj,hb,hk,hd7⟩:=hg
  have hD:= (bounds k j b hj).2.2.1
  have hD1:D k j+1<U k:=by
    have hu:U k%10=0:=by rw [(pow_rel k).2];simp
    omega
  have hr:=rev_d_succ k j b hj hb
  have hnew:j+V k<U k:=by rw [←hr];exact paddedReverse_lt _ _
  have hinv:=reverse_involution (k+1) (D k j+1) hD1
  rw [hr] at hinv
  change D k (j+V k)=D k j+1 at hinv
  have hv:V k%10=0:=by
    obtain ⟨n,rfl⟩:∃n,k=n+1:=⟨k-1,by omega⟩
    simp [V,Nat.pow_succ]
  have hjmod:(j+V k)%10=j%10:=by omega
  exact ⟨⟨hnew,by rw [hjmod];exact hj.2.1,by rw [hjmod];exact hj.2.2.1,fun _=>by rw [hinv];omega⟩,hinv⟩

def or0 (k j b e d : Nat) : List Block :=
 [(k+2,T k-11),(k+3,H k-oa j e d-T k-1),(k+2,10-b),(k+3,oa j e d+T k),(1,b)]
def or1 (k j b e d : Nat) : List Block :=
 [(k+3,od e d*T k+10*D k j+b-1),(k+2,T k-10*j-od e d-U k),
  (k+3,(10-od e d)*T k-10*D k j-2*b),(k+2,10*j+od e d-1),(2,b+10)]
def orp (k j b e d : Nat) : List Block :=
 [(k+3,od e d*T k+10*D k j+b),(k+2,T k-10*j-od e d-1-U k),
  (k+3,(10-od e d)*T k-10*D k j+m b-20),(k+2,10*j+od e d),(1,b)]
def ORN (k j b e d : Nat) := num (or0 k j b e d)
def ORY (k j b e d : Nat) := num (or1 k j b e d)
def ORP (k j b e d : Nat) := num (orp k j b e d)

theorem or0_bounded (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (or0 k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg.1
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  have hJ:= (bounds k (j+V k) b (good_shift k j b hg).1).2.1
  have hb:=hg.2.1
  simp [or0,Bounded,oa,T,H] at *
  all_goals omega

theorem or1_bounded (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (or1 k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg.1
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  have hJ:= (bounds k (j+V k) b (good_shift k j b hg).1).2.1
  have hb:=hg.2.1
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have h0:od e d*T k≤8*T k:=Nat.mul_le_mul_right _ hδ.2
  have h1:1*T k≤od e d*T k:=Nat.mul_le_mul_right _ hδ.1
  have h2:2*T k≤(10-od e d)*T k:=Nat.mul_le_mul_right _ (by omega)
  have h3:(10-od e d)*T k≤9*T k:=Nat.mul_le_mul_right _ (by omega)
  simp [or1,Bounded,T,H] at *
  all_goals omega

theorem orp_bounded (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Bounded (orp k j b e d) := by
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg.1
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:=H_eq k
  have hp:=pp k
  have hJ:= (bounds k (j+V k) b (good_shift k j b hg).1).2.1
  have hb:=hg.2.1
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have h0:od e d*T k≤8*T k:=Nat.mul_le_mul_right _ hδ.2
  have h1:1*T k≤od e d*T k:=Nat.mul_le_mul_right _ hδ.1
  have h2:2*T k≤(10-od e d)*T k:=Nat.mul_le_mul_right _ (by omega)
  have h3:(10-od e d)*T k≤9*T k:=Nat.mul_le_mul_right _ (by omega)
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  simp [orp,Bounded,T,H] at *
  all_goals omega

theorem orfull0 (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (or0 k j b e d) := by
  have hb:=hg.2.1
  have h:=or0_bounded k j b e d hg hb9 hd hde he9
  simp only [or0,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by omega) (by omega)))))

theorem orfull1 (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (or1 k j b e d) := by
  have hb:=hg.2.1
  have h:=or1_bounded k j b e d hg hb9 hd hde he9
  simp only [or1,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 2 (b+10) (by decide) (by simp) (by omega)))))

theorem orfullp (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    Full (orp k j b e d) := by
  have hb:=hg.2.1
  have h:=orp_bounded k j b e d hg hb9 hd hde he9
  simp only [orp,Bounded] at h
  exact full_cons _ _ _ h.1 (full_cons _ _ _ h.2.1 (full_cons _ _ _ h.2.2.1
    (full_cons _ _ _ h.2.2.2.1 (full_single 1 b (by decide) (by omega) (by omega)))))

theorem orn_eval (k j b e d : Nat) :
    ORN k j b e d=evalB (T k) [T k-11,H k-oa j e d-T k-1,10*(10-b),10*(oa j e d+T k),100*b] := by
  simp only [ORN,or0,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem ory_eval (k j b e d : Nat) :
    ORY k j b e d=evalB (T k) [od e d*T k+10*D k j+b-1,10*(T k-10*j-od e d-U k),
      10*((10-od e d)*T k-10*D k j-2*b),100*(10*j+od e d-1),100*(b+10)] := by
  simp only [ORY,or1,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem orp_eval (k j b e d : Nat) :
    ORP k j b e d=evalB (T k) [od e d*T k+10*D k j+b,10*(T k-10*j-od e d-1-U k),
      10*((10-od e d)*T k-10*D k j+m b-20),100*(10*j+od e d),100*b] := by
  simp only [ORP,orp,num,evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_zero,Nat.add_zero,show (100:Nat)=10*10 by decide]
  ac_rfl

theorem orn_rev (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (ORN k j b e d)=evalB (T k)
      [b+10*paddedReverse (k+3) (oa j e d+T k),100*paddedReverse (k+2) (10-b),
       100*paddedReverse (k+3) (H k-oa j e d-T k-1),1000*paddedReverse (k+2) (T k-11),0] := by
  have hb:=hg.2.1
  unfold ORN
  rw [actual_reverse _ (or0_bounded k j b e d hg hb9 hd hde he9) (orfull0 k j b e d hg hb9 hd hde he9)]
  simp only [or0,backwards,scale,one_top_rev b (by omega),evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (100:Nat)=10*10 by decide,show (1000:Nat)=10*10*10 by decide]
  simp only [Nat.one_mul,Nat.mul_one,Nat.pow_one]
  ac_rfl

theorem ory_rev (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (ORY k j b e d)=evalB (T k)
      [10*b+1+100*paddedReverse (k+2) (10*j+od e d-1),
       100*paddedReverse (k+3) ((10-od e d)*T k-10*D k j-2*b),
       1000*paddedReverse (k+2) (T k-10*j-od e d-U k),
       1000*paddedReverse (k+3) (od e d*T k+10*D k j+b-1),0] := by
  have hb:=hg.2.1
  unfold ORY
  rw [actual_reverse _ (or1_bounded k j b e d hg hb9 hd hde he9) (orfull1 k j b e d hg hb9 hd hde he9)]
  simp only [or1,backwards,scale,two_top_rev b (by omega),evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (10:Nat)^2=100 by decide,show (100:Nat)=10*10 by decide,show (1000:Nat)=10*10*10 by decide]
  simp only [Nat.one_mul,Nat.mul_one]
  ac_rfl

theorem orfirst (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (ORN k j b e d)=ORY k j b e d := by
  let z:=T k
  let h:=H k
  let a:=oa j e d+z
  let K:=D k j
  let D:=od e d
  let rh:=paddedReverse (k+3) a
  let rb:=paddedReverse (k+2) (10-b)
  let rl:=paddedReverse (k+3) (h-a-1)
  let rt:=paddedReverse (k+2) (z-11)
  obtain ⟨hj0,hj2,hK,hK9⟩:=bounds k j b hg.1
  obtain ⟨ht,hu⟩:=pow_rel k
  have hb:=hg.2.1
  have hp:=pp k
  have hh:h=10*z:=H_eq k
  have hz:z=100*V k:=by unfold z;omega
  obtain ⟨hjs,hKs⟩:=good_shift k j b hg
  have hj2s: j+V k+1<U k:=(bounds k (j+V k) b hjs).2.1
  have hδ:1≤D ∧ D≤8:=by unfold D od;omega
  have ha:a=oa (j+V k) e d:=by unfold a oa;omega
  have h1:rh=d*z+e*U k+K+1:=by
    have hr:=rev_oa k (j+V k) b e (d+1) hjs (by omega) (by omega) he9
    rw [show oa (j+V k) e (d+1)-1=a by rw [ha];unfold oa;omega,hKs] at hr
    simpa [rh,K,z,Nat.add_assoc] using hr
  have h2:rb=(10-b)*U k:=by
    unfold rb
    rw [show k+2=1+(k+1) by omega,reverse_high_zeros 1 (k+1) _ (by omega),one_top_rev _ (by omega)]
    rw [Nat.mul_comm];rfl
  have h3:rl+d*z+e*U k+K+2=h:=by
    have hr:=rev_oac k (j+V k) b e d hjs (by omega) he9
    rw [←ha,hKs] at hr
    simpa [rl,K,z,h,Nat.add_assoc] using hr
  have h4:rt+V k+1=z:=by
    have hr:=reverse_complement (k+2) 10 (by unfold T at *;omega:10<T k)
    have hh:paddedReverse (k+2) 10=V k:=by
      rw [rev_ten k 1 0 (by omega) (by omega)]
      simp only [Nat.zero_mul,Nat.add_zero]
      rw [show k+1=1+k by omega,reverse_high_zeros 1 k 1 (by decide),one_top_rev _ (by decide),Nat.mul_one]
      rfl
    change paddedReverse (k+2) (z-1-10)+paddedReverse (k+2) 10+1=z at hr
    rw [hh,show z-1-10=z-11 by omega] at hr
    exact hr
  have heμ:e*z=d*z+D*z:=by unfold D od;rw [←Nat.add_mul];congr 1;omega
  have hμ1:10*(e*U k)=e*z:=by rw [←show 10*U k=z from ht.symm];ac_rfl
  have hμ2:100*((10-b)*U k)=10*((10-b)*z):=by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl
  have hμ3:100*(e*U k)=10*(e*z):=by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl
  have hA: a<h:=by unfold a oa;omega
  have hA0:0<a:=by unfold a oa;omega
  have hy0:1≤D*z+10*K+b:=by omega
  have hy1:10*j+D+U k≤z:=by omega
  have hy2:10*K+2*b≤(10-D)*z:=by
    have hn:=Nat.mul_le_mul_right z (show 1≤10-D by omega)
    simp only [Nat.one_mul] at hn
    unfold z K at *;omega
  have hrel:Rel z 0 0 [z-11+b+10*rh,h-a-1+100*rb,10*(10-b)+100*rl,10*a+1000*rt,100*b]
    [D*z+10*K+b-1,10*(z-10*j-D-U k),10*((10-D)*z-10*K-2*b),100*(10*j+D-1),100*(b+10)] := by
    refine .cons (dl:=11*d+1) (dr:=0) ?_ ?_
    · rw [h1]
      simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
      rw [hμ1,show z*(11*d)=11*(d*z) by ac_rfl]
      omega
    refine .cons (dl:=10*(10-b)) (dr:=0) ?_ ?_
    · rw [h2,hμ2,show z*(10*(10-b))=10*((10-b)*z) by ac_rfl]
      have haeq:a=100*j+10*e+d+z:=rfl
      have hδ0:D=e-d:=rfl
      omega
    refine .cons (dl:=900-110*d) (dr:=0) ?_ ?_
    · have hr':=congrArg (fun n:Nat=>100*n) h3
      simp only [Nat.mul_add,Nat.mul_one] at hr'
      rw [hμ3,show 100*h=1000*z by rw [hh];rw [show (1000:Nat)=100*10 by decide];ac_rfl] at hr'
      have hmul0:(10-D)*z+D*z=10*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤10)]
      have hmcarry:z*(900-110*d)+110*(d*z)=900*z:=by rw [Nat.mul_comm z,show 110*(d*z)=(110*d)*z by ac_rfl,←Nat.add_mul,Nat.sub_add_cancel (by omega)]
      have hcb:10*(10-b)=100-10*b:=by rw [Nat.mul_sub_left_distrib]
      rw [hcb]
      simp only [Nat.mul_assoc] at *
      omega
    refine .cons (dl:=1000) (dr:=0) ?_ ?_
    · have hr:=congrArg (fun n:Nat=>1000*n) h4
      simp only [Nat.mul_add,Nat.mul_one] at hr
      rw [show a=100*j+10*e+d+z from rfl,Nat.mul_comm z 1000]
      have heq:d+D=e:=by unfold D od;omega
      omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [orn_rev k j b e d hg hb9 hd hde he9,orn_eval,ory_eval]
  rw [Nat.sub_sub (H k) (oa j e d) (T k)]
  change evalB z [z-11,h-a-1,10*(10-b),10*a,100*b]+evalB z [b+10*rh,100*rb,100*rl,1000*rt,0]=evalB z [D*z+10*K+b-1,10*(z-10*j-D-U k),10*((10-D)*z-10*K-2*b),100*(10*j+D-1),100*(b+10)]
  rw [←eval_zip _ _ _ (by rfl)]
  simpa only [List.zipWith,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] using he

theorem orsecond (k j b e d : Nat)(hgR:GoodR k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (ORY k j b e d)=11*ORP k j b e d := by
  have hg:=hgR.1
  have hb6:=hgR.2.1
  obtain ⟨hjs,hKs⟩:=good_shift k j b hgR
  let z:=T k
  let c:=D k j
  let D:=od e d
  let M:=m b
  let K:=kap b
  let L:=90-K
  let r0:=paddedReverse (k+3) (D*z+10*c+b-1)
  let r1:=paddedReverse (k+2) (z-10*j-D-U k)
  let r2:=paddedReverse (k+3) ((10-D)*z-10*c-2*b)
  let r3:=paddedReverse (k+2) (10*j+D-1)
  obtain ⟨hj0,hj2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hp:=pp k
  have hz:z=100*V k:=by unfold z;omega
  have hz0:0<z:=by omega
  have hδ:1≤D ∧ D≤8:=by unfold D od;omega
  have hM:1≤M ∧ M≤9:=by unfold M m;split<;>omega
  have hK:K≤90 ∧ K+2*b+11*M=101:=kap_mid b hb hb9
  have hL:L+K=90:=Nat.sub_add_cancel hK.1
  have hj1:10*j+D+U k+1<z:=by have h:=(bounds k (j+V k) b hjs).2.1;unfold z;omega
  have hy2:10*c+2*b≤(10-D)*z:=by
    have hx:=Nat.mul_le_mul_right z (show 1≤10-D by omega)
    simp only [Nat.one_mul] at hx
    unfold z c at *
    omega
  have hp2:10*c+20≤(10-D)*z+M:=by
    have hx:=Nat.mul_le_mul_right z (show 2≤10-D by omega)
    unfold z c at *
    omega
  have g0:r0=D+10*(j+(b-1)*U k):=oy_r0 k j b e d hg hb hb9 hd hde he9
  have g1:r1+D*U k+c+2=z+U k:=by
    have hc0:10*(j+V k)+(D-1)<z:=by have h:=(bounds k (j+V k) b hjs).2.1;omega
    have hr:=reverse_complement (k+2) (10*(j+V k)+(D-1)) hc0
    change paddedReverse (k+2) (z-1-(10*(j+V k)+(D-1)))+paddedReverse (k+2) (10*(j+V k)+(D-1))+1=z at hr
    rw [rev_ten _ _ _ hjs.1 (by omega)] at hr
    change paddedReverse (k+2) (z-1-(10*(j+V k)+(D-1)))+(Fusion196.OverlapPayloadRelay.D k (j+V k)+(D-1)*U k)+1=z at hr
    rw [hKs,show z-1-(10*(j+V k)+(D-1))=z-10*j-D-U k by omega] at hr
    have hdμ:(D-1)*U k+U k=D*U k:=by
      calc _=((D-1)+1)*U k:=by simp [Nat.add_mul]
           _=_:=by rw [Nat.sub_add_cancel hδ.1]
    unfold r1 c;omega
  have g2:r2+z=(9-D)+10*paddedReverse (k+2) (z-10*c+1-2*b):=by
    let y:=(10-D)*z-10*c+1-2*b
    have hy:y%10≠0:=by
      have hz0:z%10=0:=by unfold z;rw [ht];simp
      have hm:(10-D)*z%10=0:=by rw [Nat.mul_mod,hz0];simp
      unfold y
      omega
    have hpred:=reverse_predecessor_unit (k+2) y hy
    have hh:y-1=(10-D)*z-10*c-2*b:=by omega
    rw [hh] at hpred
    change r2+z=paddedReverse (k+3) y at hpred
    rw [hpred]
    exact oy_r2 _ _ _ _ _ hg hb hb9 hd hde he9
  have g3:r3=c+(D-1)*U k:=oy_r3 k j b e d hg hd hde he9
  have h0:1000*r0=1000*D+10000*j+1000*(b-1)*z:=by
    rw [g0];simp only [Nat.mul_add]
    rw [show 1000*(10*((b-1)*U k))=1000*(b-1)*z by rw [←show 10*U k=z from ht.symm];ac_rfl]
    omega
  have h1:1000*r1+100*D*z+1000*c+2000=1100*z:=by
    have h:=congrArg (fun n:Nat=>1000*n) g1
    simp only [Nat.mul_add,Nat.mul_one] at h
    rw [show 1000*(D*U k)=100*D*z by rw [←show 10*U k=z from ht.symm];ac_rfl,
      show 1000*U k=100*z by omega] at h
    omega
  have h2:100*r2+1000*j+100+100*D+10*K*z=900*z:=by
    have h:=e1_ra2 k j b hg hb hb9
    change 100*paddedReverse (k+2) (z-10*c+1-2*b)+100*j+100+K*z=100*z at h
    have h':=congrArg (fun n:Nat=>10*n) h
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h'
    have hs:1000*paddedReverse (k+2) (z-10*c+1-2*b)+1000*j+1000+10*(K*z)=1000*z:=by
      omega
    have hg2:=congrArg (fun n:Nat=>100*n) g2
    simp only [Nat.mul_add,Nat.mul_sub_left_distrib,Nat.mul_assoc] at hg2
    rw [show 10*K*z=10*(K*z) by ac_rfl]
    omega
  have h3:100*r3+10*z=100*c+10*D*z:=by
    rw [g3,Nat.mul_add,show 100*((D-1)*U k)=10*(D-1)*z by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl]
    have hh0:(D-1)*z+z=D*z:=by
      calc _=((D-1)+1)*z:=by simp [Nat.add_mul]
           _=_:=by rw [Nat.sub_add_cancel hδ.1]
    have hh1:=congrArg (fun n:Nat=>10*n) hh0
    simp only [Nat.mul_add,←Nat.mul_assoc] at hh1
    omega
  have hLK:L*z+K*z=90*z:=by rw [←Nat.add_mul,hL]
  simp only [Nat.mul_assoc] at h0 h1 h2 h3
  have hDmul:(10-D)*z=D*z * 0+(9-D)*z+z:=by
    simp only [Nat.mul_zero,Nat.zero_add]
    calc _=((9-D)+1)*z:=by congr 1;omega
         _=_:=by simp [Nat.add_mul]
  have hj20:10*j+D+1+U k≤z:=by omega
  have hy0:1≤D*z+10*c+b:=by omega
  have hp20:20≤(10-D)*z-10*c+M:=by omega
  have hpd:(9-D)*z≥10*c := by
    have h0:=Nat.mul_le_mul_right z (show 1≤9-D by omega)
    simp only [Nat.one_mul] at h0
    unfold c z at *
    omega
  have hrel:Rel z 0 0
    [D*z+10*c+b-1+100*r3+10*b+1,10*(z-10*j-D-U k)+100*r2,
     10*((10-D)*z-10*c-2*b)+1000*r1,100*(10*j+D-1)+1000*r0,100*(b+10)]
    [11*(D*z+10*c+b),110*(z-10*j-D-1-U k),110*((10-D)*z-10*c+M-20),1100*(10*j+D),1100*b] := by
    refine .cons (dl:=0) (dr:=10) ?_ ?_
    · omega
    refine .cons (dl:=10*L-90) (dr:=0) ?_ ?_
    · rw [show z*(10*L-90)=10*(L*z)-90*z by rw [Nat.mul_sub_left_distrib];congr 1 <;> ac_rfl]
      have hl:9≤L:=by unfold L K kap;rw [if_neg (by omega:¬b≤5)];omega
      have hLz:9*z≤L*z:=Nat.mul_le_mul_right z hl
      omega
    refine .cons (dl:=100) (dr:=0) ?_ ?_
    · have hm:(10-D)*z=(9-D)*z+z:=by
        calc _=((9-D)+1)*z:=by congr 1;omega
             _=_ := by simp [Nat.add_mul]
      rw [hm]
      have hcross:(9-D)*z+D*z=9*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤9)]
      simp only [Nat.mul_assoc] at *
      omega
    refine .cons (dl:=1000*(b-1)) (dr:=0) ?_ ?_
    · rw [show z*(1000*(b-1))=1000*((b-1)*z) by ac_rfl]
      omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [ory_rev k j b e d hgR hb9 hd hde he9,ory_eval,orp_eval]
  change evalB z [D*z+10*c+b-1,10*(z-10*j-D-U k),10*((10-D)*z-10*c-2*b),100*(10*j+D-1),100*(b+10)]+evalB z [10*b+1+100*r3,100*r2,1000*r1,1000*r0,0]=11*evalB z [D*z+10*c+b,10*(z-10*j-D-1-U k),10*((10-D)*z-10*c+M-20),100*(10*j+D),100*b]
  rw [←eval_zip _ _ _ (by rfl)]
  calc
    _=evalB z [11*(D*z+10*c+b),110*(z-10*j-D-1-U k),110*((10-D)*z-10*c+M-20),1100*(10*j+D),1100*b] := by
      simpa only [List.zipWith,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.zero_add,Nat.add_zero] using he
    _=_:=by
      have hh:=eval_scale z 11 [D*z+10*c+b,10*(z-10*j-D-1-U k),10*((10-D)*z-10*c+M-20),100*(10*j+D),100*b]
      simp only [List.map_cons,List.map_nil,←Nat.mul_assoc,show (11:Nat)*10=110 by decide,show (11:Nat)*100=1100 by decide] at hh
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh


theorem orp_r1 (k j b e d : Nat)(hg:GoodR k j b)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+2) (T k-10*j-od e d-1-U k)+od e d*U k+D k j+2=T k := by
  obtain ⟨hjs,hKs⟩:=good_shift k j b hg
  have hJ: j+V k+1<U k:=(bounds k (j+V k) b hjs).2.1
  have hT:= (pow_rel k).1
  have hU:= (pow_rel k).2
  have hδ:od e d<10:=by unfold od;omega
  have hlt:10*(j+V k)+od e d<T k:=by omega
  have h:=reverse_complement (k+2) (10*(j+V k)+od e d) hlt
  change paddedReverse (k+2) (T k-1-(10*(j+V k)+od e d))+paddedReverse (k+2) (10*(j+V k)+od e d)+1=T k at h
  rw [rev_ten _ _ _ hjs.1 hδ,show T k-1-(10*(j+V k)+od e d)=T k-10*j-od e d-1-U k by omega] at h
  change paddedReverse (k+2) (T k-10*j-od e d-1-U k)+(D k (j+V k)+od e d*U k)+1=T k at h
  rw [hKs] at h
  omega

theorem orp_r2 (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    paddedReverse (k+3) ((10-od e d)*T k-10*D k j+m b-20)+10*j+od e d+1+U k=(m b+1)*T k := by
  obtain ⟨hjs,hKs⟩:=good_shift k j b hg
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k (j+V k) b hjs
  have hb:=hg.2.1
  have hp:=pp k
  have ht:= (pow_rel k).1
  have hu:= (pow_rel k).2
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  have hL:10*D k (j+V k)+(9-m b)<T k:=by omega
  have hp1:T k-10*D k (j+V k)+m b-10<T k:=by omega
  have hr:=reverse_complement (k+2) (10*D k (j+V k)+(9-m b)) hL
  change paddedReverse (k+2) (T k-1-(10*D k (j+V k)+(9-m b)))+paddedReverse (k+2) (10*D k (j+V k)+(9-m b))+1=T k at hr
  rw [rev_ten _ _ _ hD (by omega),rev_d _ _ _ hjs,
    show T k-1-(10*D k (j+V k)+(9-m b))=T k-10*D k (j+V k)+m b-10 by omega] at hr
  have hmul:(9-od e d)*T k+T k=(10-od e d)*T k:=by
    calc _=((9-od e d)+1)*T k:=by simp [Nat.add_mul]
         _=_:=by congr 1;omega
  have he: (10-od e d)*T k-10*D k j+m b-20=(T k-10*D k (j+V k)+m b-10)+T k*(9-od e d) := by
    rw [Nat.mul_comm (T k) (9-od e d)]
    rw [hKs] at *
    omega
  rw [he]
  have hδ9:9-od e d<10:=by omega
  have hrev:=reverse_blocks (k+2) 1 (T k-10*D k (j+V k)+m b-10) (9-od e d) hp1 hδ9
  change paddedReverse (k+3) (T k-10*D k (j+V k)+m b-10+T k*(9-od e d))=_ at hrev
  rw [hrev,one_top_rev _ hδ9,Nat.pow_one]
  have hm0:(9-m b)*T k+m b*T k=9*T k:=by rw [←Nat.add_mul,Nat.sub_add_cancel hm.2]
  have hm1:=congrArg (fun n:Nat=>10*n) hr
  simp only [Nat.mul_add,Nat.mul_one] at hm1
  rw [show 10*((9-m b)*U k)=(9-m b)*T k by rw [ht];ac_rfl] at hm1
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem orp_rev (k j b e d : Nat)(hgR:GoodR k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    reverse10 (ORP k j b e d)=ORP k j b e d := by
  have hg:=hgR.1
  have hb6:=hgR.2.1
  obtain ⟨hjs,hKs⟩:=good_shift k j b hgR
  let z:=T k
  let c:=D k j
  let D:=od e d
  let M:=m b
  let r0:=paddedReverse (k+3) (D*z+10*c+b)
  let r1:=paddedReverse (k+2) (z-10*j-D-1-U k)
  let r2:=paddedReverse (k+3) ((10-D)*z-10*c+M-20)
  let r3:=paddedReverse (k+2) (10*j+D)
  have h0:r0=D+10*(j+b*U k):=op_r0 _ _ _ _ _ hg hb hb9 hd hde he9
  have h1:r1+D*U k+c+2=z:=orp_r1 _ _ _ _ _ hgR hd hde he9
  have h2:r2+10*j+D+1+U k=(M+1)*z:=orp_r2 _ _ _ _ _ hgR hb9 hd hde he9
  have hD: D<10:=by unfold D od;omega
  have h3:r3=c+D*U k:=rev_ten _ _ _ hg.1 hD
  obtain ⟨hj0,hj2,hK,hK9⟩:=bounds k j b hg
  obtain ⟨ht,hu⟩:=pow_rel k
  have hp:=pp k
  have hz:z=100*V k:=by unfold z;omega
  have hδ:1≤D ∧ D≤8:=by unfold D od;omega
  have hM:1≤M ∧ M≤9:=by unfold M m;split<;>omega
  have hJ:10*j+D+1+U k≤z:=by have h:=(bounds k (j+V k) b hjs).2.1;unfold z;omega
  have hP2:10*c+20≤(10-D)*z+M:=by
    have hh:=Nat.mul_le_mul_right z (show 2≤10-D by omega)
    unfold z c at *
    omega
  have he0:10*r3=10*c+D*z:=by rw [h3,Nat.mul_add,show 10*(D*U k)=D*z by rw [←show 10*U k=z from ht.symm];ac_rfl]
  have he1:=congrArg (fun n:Nat=>100*n) h1
  simp only [Nat.mul_add,Nat.mul_one] at he1
  rw [show 100*(D*U k)=10*(D*z) by rw [←show 10*U k=z from ht.symm,show (100:Nat)=10*10 by decide];ac_rfl] at he1
  have he2:=congrArg (fun n:Nat=>10*n) h2
  simp only [Nat.mul_add,Nat.mul_one] at he2
  rw [show 10*U k=z from ht.symm] at he2
  have he3:100*r0=100*D+1000*j+100*b*z:=by
    rw [h0];simp only [Nat.mul_add,Nat.mul_assoc]
    have hh:1000*(b*U k)=100*b*z:=by rw [←show 10*U k=z from ht.symm,show (1000:Nat)=100*10 by decide];ac_rfl
    simp only [Nat.mul_assoc] at hh ⊢
    omega
  have hsum:(10-D)*z+D*z=10*z:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega:D≤10)]
  have hprod1:10*(D+1)*z=10*(D*z)+10*z:=by simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  have hprod2:10*((M+1)*z)=10*(M*z)+10*z:=by simp [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  have hrel:Rel z 0 0 [b+10*r3,10*r2,100*r1,100*r0,0]
       [D*z+10*c+b,10*(z-10*j-D-1-U k),10*((10-D)*z-10*c+M-20),100*(10*j+D),100*b] := by
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10*M) (dr:=0) ?_ ?_
    · rw [show z*(10*M)=10*(M*z) by ac_rfl]
      rw [hprod2] at he2
      omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=100*b) (dr:=0) ?_ ?_
    · rw [show z*(100*b)=100*(b*z) by ac_rfl]
      simp only [Nat.mul_assoc] at he3 ⊢
      omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold ORP
  rw [actual_reverse _ (orp_bounded k j b e d hgR hb9 hd hde he9) (orfullp k j b e d hgR hb9 hd hde he9)]
  have hback:backwards (orp k j b e d)=evalB z [b+10*r3,10*r2,100*r1,100*r0,0] := by
    unfold orp
    simp only [backwards,scale,one_top_rev b (by omega),evalB,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl,H_eq,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,show (10:Nat)^1=10 by decide,show (100:Nat)=10*10 by decide,z,r0,r1,r2,r3,c,D,M]
    simp only [Nat.one_mul,Nat.mul_one]
    ac_rfl
  rw [hback,←show ORP k j b e d=num (orp k j b e d) from rfl,orp_eval]
  exact he


theorem or_source_safe (k j b e d : Nat)(hgR:GoodR k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (ORN k j b e d) := by
  have hg:=hgR.1
  intro hpal
  have h:=orfirst k j b e d hgR hb9 hd hde he9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have hclaim:2*ORN k j b e d=ORY k j b e d:=by omega
  rw [orn_eval,ory_eval] at hclaim
  let z:=T k
  obtain ⟨hc0,hc2,hD,hD9⟩:=bounds k j b hg
  obtain ⟨hT,hU⟩:=pow_rel k
  have hp:=pp k
  have hv10:10≤V k:=by
    obtain ⟨n,rfl⟩:∃n,k=n+1:=⟨k-1,by have :=hgR.2.2.1;omega⟩
    simp only [V,Nat.pow_succ]
    have h:0<10^n:=Nat.pow_pos (by decide)
    omega
  have hz:22<z:=by unfold z;omega
  have hn:10*D k j+b-1<z-22:=by unfold z;omega
  have hm:=congrArg (fun n:Nat=>n%z) hclaim
  change (2*evalB z [z-11,H k-oa j e d-z-1,10*(10-b),10*(oa j e d+z),100*b])%z=
    evalB z [od e d*z+10*D k j+b-1,10*(z-10*j-od e d-U k),10*((10-od e d)*z-10*D k j-2*b),100*(10*j+od e d-1),100*(b+10)]%z at hm
  have hsplit:2*(z-11)=z+(z-22):=by omega
  have hL:(2*evalB z [z-11,H k-oa j e d-z-1,10*(10-b),10*(oa j e d+z),100*b])%z=z-22:=by
    rw [Nat.mul_mod,evalB_mod_self _ _ _ (by omega:z-11<z),Nat.mod_eq_of_lt (by omega:2<z),hsplit,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:z-22<z)]
  have hR:evalB z [od e d*z+10*D k j+b-1,10*(z-10*j-od e d-U k),10*((10-od e d)*z-10*D k j-2*b),100*(10*j+od e d-1),100*(b+10)]%z=10*D k j+b-1:=by
    have he:od e d*z+10*D k j+b-1=(10*D k j+b-1)+z*od e d:=by
      rw [Nat.mul_comm z (od e d)]
      omega
    rw [he]
    simp only [evalB]
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,
      Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega:10*D k j+b-1<z)]
  rw [hL,hR] at hm
  omega

theorem or_y_safe_high (k j b e d : Nat)(hgR:GoodR k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (ORY k j b e d) := by
  intro hpal
  have h:=orsecond k j b e d hgR (by omega) hb9 hd hde he9
  unfold Palindrome at hpal
  unfold step at h
  rw [hpal] at h
  have heq:2*ORY k j b e d=11*ORP k j b e d:=by omega
  rw [ory_eval,orp_eval] at heq
  have hm:=congrArg (fun n:Nat=>n%10) heq
  dsimp only at hm
  rw [Nat.mul_mod,Nat.mul_mod 11 _,evalB_mod10,evalB_mod10] at hm
  have hz:T k%10=0:=by rw [(pow_rel k).1];simp
  have hδ:od e d*T k%10=0:=by rw [Nat.mul_mod,hz];simp
  omega

theorem orp_digit_center (k j b e d : Nat)(hgR:GoodR k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    bw (orp k j b e d) (2*(k+2)+1)=m b ∧
    bw (orp k j b e d) (2*(k+2))=8-D k j%10 := by
  have hg:=hgR.1
  have hD7:=hgR.2.2.2
  obtain ⟨hjs,hKs⟩:=good_shift k j b hgR
  have hT: T k=10*U k:=(pow_rel k).1
  have hU: U k=10*V k:=(pow_rel k).2
  have hδ:1≤od e d ∧ od e d≤8:=by unfold od;omega
  have hm:1≤m b ∧ m b≤9:=by unfold m;split<;>omega
  obtain ⟨hj0,hj2,hD,hD9⟩:=bounds k j b hg
  have hR:10*D k j+20≤(10-od e d)*T k+m b:=by
    have hh:=Nat.mul_le_mul_right (T k) (show 2≤10-od e d by omega)
    omega
  have hp1:(10-od e d)*T k=10*((10-od e d)*U k):=by rw [hT];ac_rfl
  have hV:0<V k:=pp k
  have hp2:j/V k<10:=(Nat.div_lt_iff_lt_mul hV).mpr (by omega)
  have hp3:j%V k<V k:=Nat.mod_lt _ hV
  have hJ:j=(j/V k)*V k+j%V k:=by
    have h:=Nat.div_add_mod j (V k)
    rw [Nat.mul_comm] at h
    exact h.symm
  have hL:10*j+od e d+1+U k≤T k:=by have h:=(bounds k (j+V k) b hjs).2.1;omega
  have hrev:=odd_rev_units k j b hg
  rw [show bw (orp k j b e d) (2*(k+2)+1)=paddedDigits ((10-od e d)*T k-10*D k j+m b-20) 0 by simp [bw,orp,cat,show ¬2*(k+2)+1<k+3 by omega,show 2*(k+2)+1-(k+3)=k+2 by omega,show ¬k+2<k+2 by omega] <;> omega,
      show bw (orp k j b e d) (2*(k+2))=paddedDigits (T k-10*j-od e d-1-U k) (k+1) by simp [bw,orp,cat,show ¬2*(k+2)<k+3 by omega,show 2*(k+2)-(k+3)=k+1 by omega,show k+1<k+2 by omega] <;> omega]
  simp only [odd_pad_formula,Nat.pow_zero,Nat.div_one,show 10^(k+1)=U k from rfl]
  constructor
  · rw [hp1] at hR ⊢
    omega
  · rw [hrev,Nat.mod_eq_of_lt hp2]
    rw [hrev,Nat.mod_eq_of_lt hp2] at hD7
    have he1:(T k-10*j-od e d-1-U k)=U k*(8-j/V k)+(U k-10*(j%V k)-od e d-1):=by
      rw [Nat.mul_sub_left_distrib]
      have hh:U k*(j/V k)=10*((j/V k)*V k):=by rw [hU];ac_rfl
      have hx:10*(j%V k)+od e d+1≤U k:=by omega
      have hMul:U k*(j/V k)≤8*U k:=by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega)
      rw [hh] at *
      omega
    rw [he1,Nat.add_comm,Nat.add_mul_div_left _ _ (show 0<U k by omega)]
    rw [Nat.div_eq_of_lt (by omega:U k-10*(j%V k)-od e d-1<U k),Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le 8 _) (by decide))]

theorem or_endpoint_safe_high (k j b e d : Nat)(hgR:GoodR k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    ¬Palindrome (11*ORP k j b e d) := by
  have hg:=hgR.1
  let ds:=bw (orp k j b e d)
  let L:=width (orp k j b e d)
  have hc:Canonical (ORP k j b e d) ds L:=bw_canonical _ (orp_bounded k j b e d hgR hb9 hd hde he9) (orfullp k j b e d hgR hb9 hd hde he9)
  have hsym:∀i,i<L→ds i=ds (L-1-i):= (palindrome_value_iff ds L hc.2.1 (Or.inr hc.2.2.1)).mp
    (by rw [hc.2.2.2];exact orp_rev k j b e d hgR (by omega) hb9 hd hde he9)
  have hn:Fusion196.NearPalindromeEleven.NearPal ds L:=by
    intro i hi;exact Or.inl (hsym i hi)
  intro hp
  have hh:=(Fusion196.NearPalindromeEleven.eleven_near_pal_iff (ORP k j b e d) ds L hc hn).mp hp
  have hL:L=4*(k+2)+3:=by simp [L,orp,width];omega
  have h1:=hh.2 1 (by omega)
  have h2:=hh.2 (2*(k+2)+1) (by omega)
  unfold Fusion196.NearPalindromeEleven.raw at h1 h2
  rw [if_pos (by omega:1<L),if_neg (by decide:1≠0),Nat.sub_self] at h1
  rw [if_pos (by omega:2*(k+2)+1<L),if_neg (by omega:2*(k+2)+1≠0),show 2*(k+2)+1-1=2*(k+2) by omega] at h2
  change bw (orp k j b e d) 1+bw (orp k j b e d) 0≤9 at h1
  change bw (orp k j b e d) (2*(k+2)+1)+bw (orp k j b e d) (2*(k+2))≤9 at h2
  obtain ⟨h0,ha⟩:=op_digit_lo k j b e d hg (by omega) hb9 hd hde he9
  obtain ⟨hm,hc⟩:=orp_digit_center k j b e d hgR (by omega) hb9 hd hde he9
  change bw (op k j b e d) 0=b at h0
  change bw (op k j b e d) 1=D k j%10 at ha
  have h0':bw (orp k j b e d) 0=b:=by simpa [bw,op,orp,cat] using h0
  have ha':bw (orp k j b e d) 1=D k j%10:=by simpa [bw,op,orp,cat] using ha
  rw [ha',h0'] at h1
  rw [hm,hc] at h2
  unfold m at h2
  rw [if_neg (by omega:¬b≤5)] at h2
  omega


theorem odd_safe_relay (k j b e d : Nat)(hg:Good k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (ON k j b e d)=OY k j b e d ∧ step (OY k j b e d)=11*OP k j b e d ∧
    step (10*OP k j b e d)=11*OP k j b e d ∧ Palindrome (OP k j b e d) ∧
    ¬Palindrome (ON k j b e d) ∧ ¬Palindrome (OY k j b e d) ∧
    ¬Palindrome (11*OP k j b e d) ∧ ¬Palindrome (10*OP k j b e d) := by
  have hf:=ofullp k j b e d hg (by omega) hb9 hd hde he9
  have hp:=op_rev k j b e d hg (by omega) hb9 hd hde he9
  have hrev:=Fusion196.ReverseMaskPalRelay.reverse_actual_mul10 (width (op k j b e d)) (OP k j b e d) hf.1 hf.2.1 hf.2.2
  rw [hp] at hrev
  have hclock:step (10*OP k j b e d)=11*OP k j b e d:=by unfold step;omega
  have hsafe:¬Palindrome (10*OP k j b e d):=by
    intro h
    unfold Palindrome at h
    unfold step at hclock
    rw [h] at hclock
    have hpos:0<OP k j b e d:=Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hf.2.1
    omega
  exact ⟨ofirst k j b e d hg (by omega) hb9 hd hde he9,osecond k j b e d hg (by omega) hb9 hd hde he9,hclock,hp,
    odd_source_safe k j b e d hg (by omega) hb9 hd hde he9,odd_y_safe_high k j b e d hg hb hb9 hd hde he9,
    odd_endpoint_safe_high k j b e d hg hb hb9 hd hde he9,hsafe⟩

theorem odd_repair_safe_relay (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
    step (ORN k j b e d)=ORY k j b e d ∧ step (ORY k j b e d)=11*ORP k j b e d ∧
    step (10*ORP k j b e d)=11*ORP k j b e d ∧ Palindrome (ORP k j b e d) ∧
    ¬Palindrome (ORN k j b e d) ∧ ¬Palindrome (ORY k j b e d) ∧
    ¬Palindrome (11*ORP k j b e d) ∧ ¬Palindrome (10*ORP k j b e d) := by
  have hb:=hg.2.1
  have hf:=orfullp k j b e d hg hb9 hd hde he9
  have hp:=orp_rev k j b e d hg (by omega) hb9 hd hde he9
  have hrev:=Fusion196.ReverseMaskPalRelay.reverse_actual_mul10 (width (orp k j b e d)) (ORP k j b e d) hf.1 hf.2.1 hf.2.2
  rw [hp] at hrev
  have hclock:step (10*ORP k j b e d)=11*ORP k j b e d:=by unfold step;omega
  have hsafe:¬Palindrome (10*ORP k j b e d):=by
    intro h
    unfold Palindrome at h
    unfold step at hclock
    rw [h] at hclock
    have hpos:0<ORP k j b e d:=Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hf.2.1
    omega
  exact ⟨orfirst k j b e d hg hb9 hd hde he9,orsecond k j b e d hg (by omega) hb9 hd hde he9,hclock,hp,
    or_source_safe k j b e d hg (by omega) hb9 hd hde he9,or_y_safe_high k j b e d hg hb hb9 hd hde he9,
    or_endpoint_safe_high k j b e d hg hb hb9 hd hde he9,hsafe⟩

theorem odd_component (k j b e d : Nat)(hg:Good k j b)(hb:6≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  SafeComponent.Connected step Palindrome (ON k j b e d) (10*OP k j b e d) := by
  have h:=odd_safe_relay k j b e d hg hb hb9 hd hde he9
  have h1:SafeComponent.Connected step Palindrome (ON k j b e d) (OY k j b e d):=by
    rw [←h.1]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl h.2.2.2.2.1
  have h2:SafeComponent.Connected step Palindrome (ON k j b e d) (11*OP k j b e d):=by
    rw [←h.2.1]
    exact SafeComponent.Connected.forward h1 h.2.2.2.2.2.1
  rw [←h.2.2.1] at h2
  exact SafeComponent.Connected.backward h2 h.2.2.2.2.2.2.2

theorem odd_repair_component (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  SafeComponent.Connected step Palindrome (ORN k j b e d) (10*ORP k j b e d) := by
  have h:=odd_repair_safe_relay k j b e d hg hb9 hd hde he9
  have h1:SafeComponent.Connected step Palindrome (ORN k j b e d) (ORY k j b e d):=by
    rw [←h.1]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl h.2.2.2.2.1
  have h2:SafeComponent.Connected step Palindrome (ORN k j b e d) (11*ORP k j b e d):=by
    rw [←h.2.1]
    exact SafeComponent.Connected.forward h1 h.2.2.2.2.2.1
  rw [←h.2.2.1] at h2
  exact SafeComponent.Connected.backward h2 h.2.2.2.2.2.2.2

theorem odd_bounds (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  10^(4*(k+2)+2)≤ON k j b e d ∧ ON k j b e d<10^(4*(k+2)+3) ∧
  10^(4*(k+2)+3)≤OY k j b e d ∧ OY k j b e d<10^(4*(k+2)+4) ∧
  10^(4*(k+2)+2)≤OP k j b e d ∧ OP k j b e d<10^(4*(k+2)+3) := by
  have hn:=ofull0 k j b e d hg hb hb9 hd hde he9
  have hy:=ofull1 k j b e d hg hb hb9 hd hde he9
  have hp:=ofullp k j b e d hg hb hb9 hd hde he9
  have en:width (o0 k j b e d)=4*(k+2)+3:=by simp [o0,width];omega
  have ey:width (o1 k j b e d)=4*(k+2)+4:=by simp [o1,width];omega
  have epw:width (op k j b e d)=4*(k+2)+3:=by simp [op,width];omega
  unfold Full at hn hy hp
  rw [en] at hn
  rw [ey] at hy
  rw [epw] at hp
  exact ⟨by simpa using hn.2.1,hn.2.2,by simpa using hy.2.1,hy.2.2,by simpa using hp.2.1,hp.2.2⟩

theorem odd_repair_bounds (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  10^(4*(k+2)+2)≤ORN k j b e d ∧ ORN k j b e d<10^(4*(k+2)+3) ∧
  10^(4*(k+2)+3)≤ORY k j b e d ∧ ORY k j b e d<10^(4*(k+2)+4) ∧
  10^(4*(k+2)+2)≤ORP k j b e d ∧ ORP k j b e d<10^(4*(k+2)+3) := by
  have hn:=orfull0 k j b e d hg hb9 hd hde he9
  have hy:=orfull1 k j b e d hg hb9 hd hde he9
  have hp:=orfullp k j b e d hg hb9 hd hde he9
  have en:width (or0 k j b e d)=4*(k+2)+3:=by simp [or0,width];omega
  have ey:width (or1 k j b e d)=4*(k+2)+4:=by simp [or1,width];omega
  have epw:width (orp k j b e d)=4*(k+2)+3:=by simp [orp,width];omega
  unfold Full at hn hy hp
  rw [en] at hn
  rw [ey] at hy
  rw [epw] at hp
  exact ⟨by simpa using hn.2.1,hn.2.2,by simpa using hy.2.1,hy.2.2,by simpa using hp.2.1,hp.2.2⟩

theorem odd_source_factor (k j b e d : Nat)(hg:Good k j b)(hb:1≤b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  ON k j b e d=(10*T k^2-1)*(10*b*T k^2+oa j e d*T k+1) := by
  let z:=T k
  let a:=oa j e d
  let u:=10*b*z^2+a*z+1
  have hz:0<z:=Nat.pow_pos (by decide)
  have hT:= (pow_rel k).1
  have hh:H k=10*z:=H_eq k
  have hj: j+1<U k:=(bounds k j b hg).2.1
  have hp:=pp k
  have hZ:z=100*V k:=by have :=(pow_rel k).2;omega
  have ha:a<H k:=by unfold a oa;omega
  have ha0:0<a:=by unfold a oa;omega
  have hrel:Rel z 0 0 [z-1+1,H k-a-1+a,10*(z-b)+10*b,10*(a-1),100*b] [0,0,10,10*a,100*b] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  have hu:evalB z [1,a,10*b,0,0]=u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have hu2:evalB z [0,0,10,10*a,100*b]=(10*z^2)*u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,show (100:Nat)=10*10 by decide]
    simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    ac_rfl
  have hsum:ON k j b e d+u=(10*z^2)*u := by
    rw [on_eval,←hu]
    change evalB z [z-1,H k-a-1,10*(z-b),10*(a-1),100*b]+evalB z [1,a,10*b,0,0]=_
    rw [←eval_zip _ _ _ (by rfl)]
    simp only [List.zipWith,Nat.add_zero]
    rw [he,hu2,hu]
  have hprod:(10*z^2-1)*u+u=(10*z^2)*u := by
    calc _=((10*z^2-1)+1)*u := by simp [Nat.add_mul]
         _=_ := by rw [Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.pow_pos hz))]
  change ON k j b e d=(10*z^2-1)*u
  omega

theorem odd_repair_factor (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  ORN k j b e d=(10*T k^2-1)*(10*b*T k^2+(oa j e d+T k)*T k+11) := by
  let z:=T k
  let a:=oa j e d+z
  let u:=10*b*z^2+a*z+11
  have hb:=hg.2.1
  have hz:0<z:=Nat.pow_pos (by decide)
  have hh:H k=10*z:=H_eq k
  obtain ⟨hjs,hKs⟩:=good_shift k j b hg
  have hj: j+V k+1<U k:=(bounds k (j+V k) b hjs).2.1
  obtain ⟨ht,hu⟩:=pow_rel k
  have hp:=pp k
  have hZ:z=100*V k:=by omega
  have ha:a<H k:=by unfold a oa;omega
  have hrel:Rel z 0 0 [z-11+11,H k-a-1+a,10*(10-b)+10*b,10*a,100*b] [0,0,110,10*a,100*b] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  have hu0:evalB z [11,a,10*b,0,0]=u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  have hu2:evalB z [0,0,110,10*a,100*b]=(10*z^2)*u := by
    simp only [evalB,u,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,show (100:Nat)=10*10 by decide,show (110:Nat)=10*11 by decide]
    ac_rfl
  have hsum:ORN k j b e d+u=(10*z^2)*u := by
    rw [orn_eval,←hu0,Nat.sub_sub (H k) (oa j e d) (T k)]
    change evalB z [z-11,H k-a-1,10*(10-b),10*a,100*b]+evalB z [11,a,10*b,0,0]=_
    rw [←eval_zip _ _ _ (by rfl)]
    simp only [List.zipWith,Nat.add_zero]
    rw [he,hu2,hu0]
  have hprod:(10*z^2-1)*u+u=(10*z^2)*u := by
    calc _=((10*z^2-1)+1)*u := by simp [Nat.add_mul]
         _=_ := by rw [Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.pow_pos hz))]
  change ORN k j b e d=(10*z^2-1)*u
  omega

theorem odd_repair_center (k j b e d : Nat)(hg:GoodR k j b)(hb9:b≤9)(hd:1≤d)(hde:d<e)(he9:e≤9):
  ORP k j b e d/(100*T k^2)=(b*T k+10*j+od e d)*T k+(10-od e d)*U k-D k j-2 ∧
  ORP k j b e d/(10*T k^2)%10=m b := by
  let z:=T k
  let D0:=od e d
  let a:=D0*z+10*D k j+b
  let p:=z-10*j-D0-1-U k
  let q:=(10-D0)*z-10*D k j+m b-20
  let c:=10*j+D0
  let L:=a+H k*p
  let X:=c+z*b
  let M:=m b
  obtain ⟨ht,hu⟩:=pow_rel k
  have hh:H k=10*z:=H_eq k
  have hz:0<z:=Nat.pow_pos (by decide)
  have hH:0<H k:=Nat.pow_pos (by decide)
  have hδ:1≤D0 ∧ D0≤8:=by unfold D0 od;omega
  have hb:=hg.2.1
  obtain ⟨hjs,hKs⟩:=good_shift k j b hg
  have hj:= (bounds k (j+V k) b hjs).2.1
  have hD:= (bounds k j b hg.1).2.2.2
  have hp:=pp k
  have hm:1≤M ∧ M≤9:=by unfold M m;split<;>omega
  have ha:a<H k:=by
    have ha: D0*z≤8*z:=Nat.mul_le_mul_right _ hδ.2
    unfold a z at *;omega
  have hpp:p<z:=by unfold p;omega
  have hL:L<H k*z:=by
    unfold L
    have hn:H k*p+H k≤H k*z:=by
      calc _=H k*(p+1):=by simp [Nat.mul_add]
           _≤_:=Nat.mul_le_mul_left _ (by omega)
    omega
  have hq0:10*D k j+20≤(10-D0)*z:=by
    have h:=Nat.mul_le_mul_right z (by omega:2≤10-D0)
    unfold z at *;omega
  have hq:q=10*((10-D0)*U k-D k j-2)+M:=by
    have hμ:(10-D0)*z=10*((10-D0)*U k):=by rw [←show 10*U k=z from ht.symm];ac_rfl
    rw [hμ] at hq0
    unfold q
    rw [hμ]
    omega
  let Y:=(10-D0)*U k-D k j-2
  have hv:ORP k j b e d=L+(H k*z)*(q+H k*X):=by
    unfold ORP orp L X q a p c z D0
    simp only [num,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_zero,Nat.add_zero,show 10^(k+2)=T k from rfl,show 10^(k+3)=H k from rfl]
    ac_rfl
  have hr:H k*z=10*z^2:=by rw [hh];simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
  have hR:0<H k*z:=Nat.mul_pos hH hz
  have hdiv:ORP k j b e d/(H k*z)=q+H k*X:=by rw [hv,Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt hL,Nat.zero_add]
  have hdiv2:ORP k j b e d/(100*z^2)=(q+H k*X)/10:=by
    rw [show 100*z^2=(H k*z)*10 by rw [hr,show (100:Nat)=10*10 by decide];ac_rfl,←Nat.div_div_eq_div_mul,hdiv]
  have hprod:H k*X=10*(z*X):=by rw [hh];ac_rfl
  rw [hprod,hq] at hdiv2
  have he: (10*Y+M+10*(z*X))/10=Y+z*X:=by omega
  change ORP k j b e d/(100*z^2)=(b*z+10*j+D0)*z+(10-D0)*U k-D k j-2 ∧ ORP k j b e d/(10*z^2)%10=M
  constructor
  · rw [hdiv2]
    change (10*Y+M+10*(z*X))/10=_
    rw [he,show z*X=(b*z+10*j+D0)*z by unfold X c;ac_rfl]
    unfold Y
    have hs:D k j+2≤(10-D0)*U k:=by
      have h:=Nat.mul_le_mul_right (U k) (show 2≤10-D0 by omega)
      omega
    omega
  · rw [←hr,hdiv,hq,hprod]
    omega

#print axioms odd_repair_center
#print axioms odd_source_factor
#print axioms odd_repair_factor
#print axioms odd_safe_relay
#print axioms odd_repair_safe_relay
#print axioms odd_component
#print axioms odd_repair_component
#print axioms odd_bounds
#print axioms odd_repair_bounds

end Fusion196.OverlapPayloadRelay





