import P196.Dynamics.CommonFutures.ComplementFactors.RankCrossings.Plus

/-! A constant-count original two-clock even-to-odd minus-rank crossing.
This is one safe +1 rank edge, not a recurrent family. -/
namespace Fusion196.ConstantRankCrossing
open Lychrel196 DecimalDigits DecimalQuantitativeMass Fusion196.AdjacentBlockAlias
open Fusion196.PlusRankCrossing (T B tape evalB tape_value tape_reverse tape_bound tape_lead eval_append eval_zip eval_scale Rel rel_eval)
open Fusion196.Pal5ComplementAncestor (geom geom_add geom_power comp_value refl_comp_value refl_twice_value pal_pad_step)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def K (a : Nat) (_i : Nat) := a
def J (t : Nat) := geom 10 t
theorem J_power (t : Nat) : 9*J t+1=T t := geom_power 10 t (by decide)
theorem J_step (t : Nat) : J (t+1)=1+10*J t := rfl
theorem J_value (a t : Nat) : value (K a) t=a*J t := by
  induction t with
  | zero => simp [value,J,geom]
  | succ t ih =>
    rw [value,ih,show J (t+1)=J t+10^t from geom_add 10 t]
    simp [K,Nat.mul_add]
theorem J_rev (a t : Nat) : value (reflected (K a) t) t=a*J t := J_value a t
theorem blk1_val (n : Nat) (h : n≤9) : value (blk n) 1=n := by
  have hn : n<10 := by omega
  simp [value,blk,Nat.mod_eq_of_lt hn]
theorem blk1_rev (n : Nat) (h : n≤9) : value (reflected (blk n) 1) 1=n :=
  blk1_val n h

def Hm (_k d : Nat) := cat (blk (d-1)) 1 (K 1)
def Hc (_k d : Nat) := cat (blk (9-d)) 1 (K 8)
def H (t d : Nat) := J t+d-1

theorem Hm_val (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    value (Hm k d) (k+2)+1=H (k+2) d := by
  have hb:=blk1_val (d-1) (by omega)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Hm,valCat,hb,J_value,Nat.one_mul]
  unfold H
  rw [show 1+(k+1)=k+2 by omega]
  omega

theorem Hc_val (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    value (Hc k d) (k+2)+H (k+2) d+1=T (k+2) := by
  have hb:=blk1_val (9-d) (by omega)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  have hp:=J_power (k+2)
  rw [show k+2=1+(k+1) by omega]
  simp only [Hc,valCat,hb,J_value]
  unfold H
  rw [show 1+(k+1)=k+2 by omega]
  omega

theorem Hm_rev (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    10*value (reflected (Hm k d) (k+2)) (k+2)+1=(d-1)*T (k+2)+J (k+2) := by
  have hb:=blk1_rev (d-1) (by omega)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Hm,revValCat,hb,J_rev,Nat.one_mul]
  rw [show 1+(k+1)=k+2 by omega]
  have hp : T (k+2)=10*10^(k+1) := by unfold T; rw [Nat.pow_succ];ac_rfl
  rw [hp]
  simp only [Nat.mul_add]
  have he : 10*(10^(k+1)*(d-1))=(d-1)*(10*10^(k+1)) := by ac_rfl
  rw [he]
  omega

theorem Hc_rev (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    10*value (reflected (Hc k d) (k+2)) (k+2)+8=(9-d)*T (k+2)+8*J (k+2) := by
  have hb:=blk1_rev (9-d) (by omega)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Hc,revValCat,hb,J_rev]
  rw [show 1+(k+1)=k+2 by omega]
  have hp : T (k+2)=10*10^(k+1) := by unfold T; rw [Nat.pow_succ];ac_rfl
  rw [hp]
  simp only [Nat.mul_add]
  have he : 10*(10^(k+1)*(9-d))=(9-d)*(10*10^(k+1)) := by ac_rfl
  have he2 : 10*(8*J (k+1))=8*(10*J (k+1)) := by ac_rfl
  rw [he,he2]
  omega

def W0blocks (k d : Nat) : List (Nat→Nat) := [nineD,Hc k d,nineD,Hm k d]
def W0 (k d : Nat) := cat (tape (k+2) (W0blocks k d)) (4*(k+2)) (blk 1)
def L0 (k : Nat) := 4*(k+2)+1
def N (k d : Nat) := value (W0 k d) (L0 k)

def Z0 (_k : Nat) := cat zeroD 1 (K 1)
def Z1 (_k : Nat) := cat (blk 79) 2 (K 8)
def Z2 (_k : Nat) := cat (blk 9) 1 (K 8)
def Z3 (_k : Nat) := cat (blk 9) 2 (K 1)
def W1blocks (k : Nat) : List (Nat→Nat) := [Z0 k,Z1 k,Z2 k,Z3 k]
def W1 (k : Nat) := cat (tape (k+2) (W1blocks k)) (4*(k+2)) (blk 11)
def L1 (k : Nat) := 4*(k+2)+2
def N1 (k : Nat) := value (W1 k) (L1 k)

theorem Z0v (k : Nat) : value (Z0 k) (k+2)+1=J (k+2) := by
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Z0,valCat,zeroVal,J_value,Nat.zero_add,Nat.one_mul]
  rw [show 1+(k+1)=k+2 by omega]
  omega
theorem Z1v (k : Nat) : value (Z1 k) (k+2)+J (k+2)+10=T (k+2) := by
  have hb : value (blk 79) 2=79 := by decide
  have hJ0:=J_step k
  have hJ1 : J (k+2)=1+10*J (k+1) := J_step (k+1)
  have hp:=J_power (k+2)
  rw [show k+2=2+k by omega]
  simp only [Z1,valCat,hb,J_value]
  rw [show 2+k=k+2 by omega]
  omega
theorem Z2v (k : Nat) : value (Z2 k) (k+2)=8*J (k+2)+1 := by
  have hb:=blk1_val 9 (by decide)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Z2,valCat,hb,J_value]
  rw [show 1+(k+1)=k+2 by omega]
  omega
theorem Z3v (k : Nat) : value (Z3 k) (k+2)+2=J (k+2) := by
  have hb : value (blk 9) 2=9 := by decide
  have hJ0:=J_step k
  have hJ1 : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=2+k by omega]
  simp only [Z3,valCat,hb,J_value,Nat.one_mul]
  rw [show 2+k=k+2 by omega]
  omega

theorem Z0r (k : Nat) : 100*value (reflected (Z0 k) (k+2)) (k+2)+10=10*J (k+2) := by
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Z0,revValCat,zeroRev,Nat.mul_zero,Nat.add_zero,J_rev,Nat.one_mul]
  rw [show 1+(k+1)=k+2 by omega]
  omega
theorem Z1r (k : Nat) : 100*value (reflected (Z1 k) (k+2)) (k+2)+88=97*T (k+2)+8*J (k+2) := by
  have hb : value (reflected (blk 79) 2) 2=97 := by decide
  have hJ0:=J_step k
  have hJ1 : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=2+k by omega]
  simp only [Z1,revValCat,hb,J_rev]
  rw [show 2+k=k+2 by omega]
  have hp : T (k+2)=100*10^k := by unfold T; rw [show k+2=2+k by omega,Nat.pow_add]
  rw [hp]
  simp only [Nat.mul_add]
  have he : 100*(10^k*97)=97*(100*10^k) := by ac_rfl
  have he2 : 100*(8*J k)=8*(100*J k) := by ac_rfl
  rw [he,he2]
  omega
theorem Z2r (k : Nat) : 100*value (reflected (Z2 k) (k+2)) (k+2)+80=90*T (k+2)+80*J (k+2) := by
  have hb:=blk1_rev 9 (by decide)
  have hJ : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=1+(k+1) by omega]
  simp only [Z2,revValCat,hb,J_rev]
  rw [show 1+(k+1)=k+2 by omega]
  have hp : T (k+2)=10*10^(k+1) := by unfold T;rw [Nat.pow_succ];ac_rfl
  rw [hp]
  simp only [Nat.mul_add]
  have he : 100*(10^(k+1)*9)=90*(10*10^(k+1)) := by
    calc _ = (100*9)*10^(k+1) := by ac_rfl
         _ = (90*10)*10^(k+1) := by rw [show 100*9=90*10 by decide]
         _ = _ := by ac_rfl
  have he2 : 100*(8*J (k+1))=800*J (k+1) := by
    rw [←Nat.mul_assoc]
  rw [he,he2]
  omega
theorem Z3r (k : Nat) : 100*value (reflected (Z3 k) (k+2)) (k+2)+11=90*T (k+2)+J (k+2) := by
  have hb : value (reflected (blk 9) 2) 2=90 := by decide
  have hJ0:=J_step k
  have hJ1 : J (k+2)=1+10*J (k+1) := J_step (k+1)
  rw [show k+2=2+k by omega]
  simp only [Z3,revValCat,hb,J_rev,Nat.one_mul]
  rw [show 2+k=k+2 by omega]
  have hp : T (k+2)=100*10^k := by unfold T;rw [show k+2=2+k by omega,Nat.pow_add]
  rw [hp]
  simp only [Nat.mul_add]
  have he : 100*(10^k*90)=90*(100*10^k) := by ac_rfl
  rw [he]
  omega

theorem Hmb (k d : Nat) : ∀ i,i<k+2→Hm k d i≤9 := by
  rw [show k+2=1+(k+1) by omega]
  exact catBound (blkBound _ _) (by simp [K])
theorem Hcb (k d : Nat) : ∀ i,i<k+2→Hc k d i≤9 := by
  rw [show k+2=1+(k+1) by omega]
  exact catBound (blkBound _ _) (by simp [K])
theorem W0bound (k d : Nat) : ∀ i,i<L0 k→W0 k d i≤9 := by
  apply catBound _ (blkBound _ _)
  change ∀ i,i<(W0blocks k d).length*(k+2)→tape (k+2) (W0blocks k d) i≤9
  apply tape_bound
  intro x hx
  simp only [W0blocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h
  all_goals subst x
  all_goals first | exact Hmb _ _ | exact Hcb _ _ | simp [nineD]
theorem W0lead (k d : Nat) : 0<W0 k d (L0 k-1) :=
  catLead (by decide) (by decide)

theorem Zb (k : Nat) : ∀ x∈W1blocks k,∀ i,i<k+2→x i≤9 := by
  intro x hx
  simp only [W1blocks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h
  · subst x;rw [show k+2=1+(k+1) by omega]; exact catBound (by simp [zeroD]) (by simp [K])
  · subst x;rw [show k+2=2+k by omega]; exact catBound (blkBound _ _) (by simp [K])
  · subst x;rw [show k+2=1+(k+1) by omega]; exact catBound (blkBound _ _) (by simp [K])
  · subst x;rw [show k+2=2+k by omega]; exact catBound (blkBound _ _) (by simp [K])
theorem W1bound (k : Nat) : ∀ i,i<L1 k→W1 k i≤9 := by
  apply catBound _ (blkBound _ _)
  exact tape_bound _ _ (Zb k)
theorem W1lead (k : Nat) : 0<W1 k (L1 k-1) :=
  catLead (by decide) (by decide)

theorem Nval (k d : Nat) : N k d=evalB (T (k+2))
    [B (k+2),value (Hc k d) (k+2),B (k+2),value (Hm k d) (k+2),1] := by
  unfold N W0 L0
  rw [valCat]
  change value (tape (k+2) (W0blocks k d)) ((W0blocks k d).length*(k+2))+
      10^(4*(k+2))*value (blk 1) 1=_
  rw [tape_value,show 10^(4*(k+2))=T (k+2)^4 by rw [Nat.mul_comm,Nat.pow_mul];rfl]
  have h1 : value (blk 1) 1=1 := by decide
  rw [h1]
  let a : List Nat := [B (k+2),value (Hc k d) (k+2),B (k+2),value (Hm k d) (k+2)]
  have he:=eval_append (T (k+2)) a [1]
  change evalB (T (k+2)) (a++[1])=evalB (T (k+2)) a+T (k+2)^4*1 at he
  exact he.symm

theorem Nrev (k d : Nat) : reverse10 (N k d)=1+10*evalB (T (k+2))
    [value (reflected (Hm k d) (k+2)) (k+2),B (k+2),
      value (reflected (Hc k d) (k+2)) (k+2),B (k+2)] := by
  unfold N
  rw [reverse10_value _ _ (W0bound k d) (Or.inr (W0lead k d))]
  unfold W0 L0
  rw [revValCat]
  have h1 : value (reflected (blk 1) 1) 1=1 := by decide
  rw [h1]
  change 1+10*value (reflected (tape (k+2) (W0blocks k d)) ((W0blocks k d).length*(k+2)))
      ((W0blocks k d).length*(k+2))=_
  rw [tape_reverse]
  rfl

theorem N1val (k : Nat) : N1 k=evalB (T (k+2))
    [value (Z0 k) (k+2),value (Z1 k) (k+2),value (Z2 k) (k+2),value (Z3 k) (k+2),11] := by
  unfold N1 W1 L1
  rw [valCat]
  change value (tape (k+2) (W1blocks k)) ((W1blocks k).length*(k+2))+
      10^(4*(k+2))*value (blk 11) 2=_
  rw [tape_value,show 10^(4*(k+2))=T (k+2)^4 by rw [Nat.mul_comm,Nat.pow_mul];rfl]
  have h1 : value (blk 11) 2=11 := by decide
  rw [h1]
  let a : List Nat := [value (Z0 k) (k+2),value (Z1 k) (k+2),value (Z2 k) (k+2),value (Z3 k) (k+2)]
  have he:=eval_append (T (k+2)) a [11]
  change evalB (T (k+2)) (a++[11])=evalB (T (k+2)) a+T (k+2)^4*11 at he
  exact he.symm
theorem N1rev (k : Nat) : reverse10 (N1 k)=11+100*evalB (T (k+2))
    [value (reflected (Z3 k) (k+2)) (k+2),value (reflected (Z2 k) (k+2)) (k+2),
      value (reflected (Z1 k) (k+2)) (k+2),value (reflected (Z0 k) (k+2)) (k+2)] := by
  unfold N1
  rw [reverse10_value _ _ (W1bound k) (Or.inr (W1lead k))]
  unfold W1 L1
  rw [revValCat]
  have h1 : value (reflected (blk 11) 2) 2=11 := by decide
  rw [h1]
  change 11+100*value (reflected (tape (k+2) (W1blocks k)) ((W1blocks k).length*(k+2)))
      ((W1blocks k).length*(k+2))=_
  rw [tape_reverse]
  rfl

theorem N_factor (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    N k d=(T (k+2)^2-1)*(T (k+2)^2+H (k+2) d*T (k+2)+1) := by
  let z:=T (k+2)
  let b:=B (k+2)
  let h:=H (k+2) d
  let lo:=value (Hc k d) (k+2)
  let hi:=value (Hm k d) (k+2)
  let c:=z^2+h*z+1
  have hb : b+1=z := nineVal (k+2)
  have hl : lo+h+1=z := Hc_val k d hd hd9
  have hh : hi+1=h := Hm_val k d hd hd9
  have hrel : Rel z 0 0 [b+1,lo+h,b+1,hi,1] [0,0,1,h,1] := by
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  have hc : evalB z [1,h,1,0,0]=c := by simp only [evalB,c,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.zero_add];ac_rfl
  have hc' : evalB z [0,0,1,h,1]=z^2*c := by simp only [evalB,c,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,Nat.mul_zero,Nat.add_zero,Nat.zero_add];ac_rfl
  have hN : N k d+c=z^2*c := by
    rw [←hc,Nval]
    change evalB z [b,lo,b,hi,1]+evalB z [1,h,1,0,0]=_
    rw [←eval_zip _ _ _ (by rfl)]
    simp only [List.zipWith,Nat.add_zero]
    rw [he,hc',hc]
  have hz : 0<z^2 := Nat.pow_pos (Nat.pow_pos (by decide))
  have hx : (z^2-1)*c+c=z^2*c := by
    calc _ = ((z^2-1)+1)*c := by simp [Nat.add_mul]
         _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤z^2)]
  change N k d=(z^2-1)*c
  omega

theorem first_clock (k d : Nat) (hd : 1≤d) (hd9 : d≤9) : step (N k d)=N1 k := by
  let t:=k+2
  let z:=T t
  let b:=B t
  let j:=J t
  let h:=H t d
  let lo:=value (Hc k d) t
  let hi:=value (Hm k d) t
  let lr:=value (reflected (Hc k d) t) t
  let hr:=value (reflected (Hm k d) t) t
  let z0:=value (Z0 k) t
  let z1:=value (Z1 k) t
  let z2:=value (Z2 k) t
  let z3:=value (Z3 k) t
  have hb : b+1=z := nineVal t
  have hJ : 9*j+1=z := J_power t
  have hl : lo+h+1=z := Hc_val k d hd hd9
  have hh : hi+1=h := Hm_val k d hd hd9
  have hH : h=j+d-1 := rfl
  have hhr : 10*hr+1=(d-1)*z+j := Hm_rev k d hd hd9
  have hlr : 10*lr+8=(9-d)*z+8*j := Hc_rev k d hd hd9
  have hz0 : z0+1=j := Z0v k
  have hz1 : z1+j+10=z := Z1v k
  have hz2 : z2=8*j+1 := Z2v k
  have hz3 : z3+2=j := Z3v k
  have hm1 : (d-1)*z+z=z*d := by
    calc _ = ((d-1)+1)*z := by simp [Nat.add_mul]
         _ = _ := by rw [Nat.sub_add_cancel hd,Nat.mul_comm]
  have hm2 : (9-d)*z+d*z=9*z := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hd9]
  have hm3 : z*(10-d)=(9-d)*z+z := by
    calc _ = ((9-d)+1)*z := by rw [Nat.mul_comm];congr 1;omega
         _ = _ := by simp [Nat.add_mul]
  have hrel : Rel z 0 0 [b+10*hr+1,lo+10*b,b+10*lr,hi+10*b,1]
      [z0,z1,z2,z3,11] := by
    refine .cons (dl:=d) (dr:=0) ?_ ?_
    · omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · simp only [Nat.mul_comm z 10];omega
    refine .cons (dl:=10-d) (dr:=0) ?_ ?_
    · rw [hm3];omega
    refine .cons (dl:=10) (dr:=0) ?_ ?_
    · simp only [Nat.mul_comm z 10];omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0)
    omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [Nrev,Nval,N1val]
  change evalB z [b,lo,b,hi,1]+(1+10*evalB z [hr,b,lr,b])=_
  calc
    _ = evalB z [b+10*hr+1,lo+10*b,b+10*lr,hi+10*b,1] := by
      simp only [evalB,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one]
      ac_rfl
    _ = _ := he

def Qword (t : Nat) := cat (K 1) t (cat (K 8) t (cat (blk 9) 1 (cat (K 8) t (K 1))))
def Qlen (t : Nat) := t+(t+(1+(t+t)))
def Q (t : Nat) := value (Qword t) (Qlen t)
theorem Qval (t : Nat) : Q t=J t+8*J t*T t+9*T t^2+80*J t*T t^2+10*J t*T t^3 := by
  have h9 : value (blk 9) 1=9 := by decide
  simp only [Q,Qword,Qlen,valCat,J_value,Nat.one_mul,h9,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,
    Nat.mul_add,Nat.add_mul,T]
  simp only [←Nat.mul_assoc,Nat.reduceMul]
  ac_rfl

theorem second_clock (k : Nat) : step (N1 k)=11*Q (k+2) := by
  let t:=k+2
  let z:=T t
  let j:=J t
  let a:=value (Z0 k) t
  let b:=value (Z1 k) t
  let c:=value (Z2 k) t
  let d:=value (Z3 k) t
  let ar:=value (reflected (Z0 k) t) t
  let br:=value (reflected (Z1 k) t) t
  let cr:=value (reflected (Z2 k) t) t
  let dr:=value (reflected (Z3 k) t) t
  have hj : 9*j+1=z := J_power t
  have ha : a+1=j := Z0v k
  have hb : b+j+10=z := Z1v k
  have hc : c=8*j+1 := Z2v k
  have hd : d+2=j := Z3v k
  have har : 100*ar+10=10*j := Z0r k
  have hbr : 100*br+88=97*z+8*j := Z1r k
  have hcr : 100*cr+80=90*z+80*j := Z2r k
  have hdr : 100*dr+11=90*z+j := Z3r k
  have hrel : Rel z 0 0 [a+100*dr+11,b+100*cr,c+100*br,d+100*ar,11]
      [11*j,88*j,99+880*j,110*j,0] := by
    refine .cons (dl:=89) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=90) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=1) (dr:=0) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=11) ?_ ?_ <;> try omega
    refine .cons (dl:=0) (dr:=0) ?_ (.nil 0) <;> omega
  have he:=rel_eval hrel
  simp only [Nat.add_zero] at he
  unfold step
  rw [N1rev,N1val]
  change evalB z [a,b,c,d,11]+(11+100*evalB z [dr,cr,br,ar])=_
  calc
    _ = evalB z [a+100*dr+11,b+100*cr,c+100*br,d+100*ar,11] := by
      simp only [evalB,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      ac_rfl
    _ = _ := by
      rw [he,Qval]
      change evalB z [11*j,88*j,99+880*j,110*j,0]=
        11*(j+8*j*z+9*z^2+80*j*z^2+10*j*z^3)
      simp only [evalB,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
      simp only [←Nat.mul_assoc,Nat.reduceMul]
      ac_rfl

theorem Qbound (t : Nat) : ∀ i,i<Qlen t→Qword t i≤9 :=
  catBound (by simp [K]) (catBound (by simp [K])
    (catBound (blkBound _ _) (catBound (by simp [K]) (by simp [K]))))

theorem Qlead (t : Nat) (ht : 0<t) : Qword t (Qlen t-1)=1 := by
  unfold Qword Qlen
  simp only [cat,K]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega

theorem Qpal (t : Nat) : value (reflected (Qword t) (Qlen t)) (Qlen t)=Q t := by
  have h9 : value (reflected (blk 9) 1) 1=9 := by decide
  unfold Q Qword Qlen
  simp only [revValCat,valCat,J_value,J_rev,Nat.one_mul,h9,
    show value (blk 9) 1=9 by decide,Nat.pow_add,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  ac_rfl

theorem rep_clock (t : Nat) (ht : 0<t) : step (10*Q t)=11*Q t := by
  have h := pal_pad_step (Qword t) (Qlen t) 1 (by simp [Qlen];omega)
    (Qbound t) (by rw [Qlead t ht];decide) (Qpal t)
  exact h

theorem Nsafe (k d : Nat) : ¬Palindrome (N k d) := by
  intro hp
  have h:=(palindrome_value_iff (W0 k d) (L0 k) (W0bound k d) (Or.inr (W0lead k d))).mp hp 0 (by simp [L0])
  have h0 : W0 k d 0=9 := by simp [W0,W0blocks,tape,cat,nineD]
  have h1 : W0 k d (L0 k-1-0)=1 := by simp [W0,L0,cat,blk]
  rw [h0,h1] at h;omega
theorem N1safe (k : Nat) : ¬Palindrome (N1 k) := by
  intro hp
  have h:=(palindrome_value_iff (W1 k) (L1 k) (W1bound k) (Or.inr (W1lead k))).mp hp 0 (by simp [L1])
  have h0 : W1 k 0=0 := by simp [W1,W1blocks,tape,cat,Z0,zeroD]
  have h1 : W1 k (L1 k-1-0)=1 := by
    rw [show L1 k-1-0=4*(k+2)+1 by unfold L1;omega]
    simp only [W1,cat,show ¬4*(k+2)+1<4*(k+2) by omega,if_false,
      show 4*(k+2)+1-4*(k+2)=1 by omega]
    decide
  rw [h0,h1] at h;omega

def RepWord (t : Nat) := cat zeroD 1 (Qword t)
def RepLen (t : Nat) := 1+Qlen t
theorem RepVal (t : Nat) : value (RepWord t) (RepLen t)=10*Q t := by
  simp [RepWord,RepLen,valCat,zeroVal,Q]
theorem RepBound (t : Nat) : ∀ i,i<RepLen t→RepWord t i≤9 :=
  catBound (by simp [zeroD]) (Qbound t)
theorem RepLead (t : Nat) (ht : 0<t) : RepWord t (RepLen t-1)=1 := by
  have hp : 0<Qlen t := by simp [Qlen];omega
  simp [RepWord,RepLen,cat,show ¬1+Qlen t-1<1 by omega,
    show 1+Qlen t-1-1=Qlen t-1 by omega,Qlead t ht]

theorem RepCarry0 (t : Nat) (ht : 0<t) : carry (columnSum (RepWord t) (RepLen t)) (RepLen t)=0 := by
  let q:=columnSum (RepWord t) (RepLen t)
  have hL : 0<RepLen t := by simp [RepLen];omega
  have hq : q (RepLen t-1)=1 := by
    unfold q columnSum reflected
    rw [RepLead t ht,show RepLen t-1-(RepLen t-1)=0 by omega]
    simp [RepWord,cat,zeroD]
  have hb := carry_bounded q (RepLen t) (columnSum_bounded (RepWord t) (RepLen t) (RepBound t))
  have h := hb (RepLen t-1) (by omega)
  change carry q (RepLen t)=0
  calc
    _ = carry q ((RepLen t-1)+1) := by rw [show RepLen t-1+1=RepLen t by omega]
    _ = (q (RepLen t-1)+carry q (RepLen t-1))/10 := rfl
    _ = _ := by rw [hq];omega

theorem N2safe (t : Nat) (ht : 2≤t) : ¬Palindrome (11*Q t) := by
  intro hp
  have h : Palindrome (step (value (RepWord t) (RepLen t))) := by rw [RepVal,rep_clock t (by omega)];exact hp
  have hh := (step_palindrome_iff_no_overflow _ _ (by simp [RepLen];omega) (RepBound t)
    (by rw [RepLead t (by omega)];decide) (RepCarry0 t (by omega))).mp h (t+1) (by simp [RepLen,Qlen];omega)
  have h0 : RepWord t (t+1)=8 := by simp [RepWord,Qword,cat,K,show t≠0 by omega]
  have h1 : RepWord t (3*t)=8 := by
    unfold RepWord Qword
    simp only [cat,K]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
  have hq : columnSum (RepWord t) (RepLen t) (t+1)>9 := by
    unfold columnSum reflected
    rw [h0,show RepLen t-1-(t+1)=3*t by simp [RepLen,Qlen];omega,h1]
    decide
  omega

theorem rep_safe (t : Nat) (ht : 0<t) : ¬Palindrome (10*Q t) := by
  intro hp
  have h:=rep_clock t ht
  unfold Palindrome at hp
  unfold step at h
  rw [hp] at h
  have hq : 0<Q t := value_positive _ _ (by simp [Qlen];omega) (by rw [Qlead t ht];decide)
  omega

theorem Qfactor (t : Nat) :
    Q t=(10*T t^2-1)*((T t+8)*J t+1) := by
  let z:=T t
  let j:=J t
  let a:=(z+8)*j
  have hJ : 9*j+1=z := J_power t
  have hz : 0<z := Nat.pow_pos (by decide)
  have hm:=congrArg (fun u : Nat=>z*u) hJ
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [show z*(9*j)=9*(z*j) by ac_rfl] at hm
  have hsum : a+(8*z+1)*j+1=z^2 := by
    simp only [a,Nat.add_mul,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    have hh : 8*z*j=8*(z*j) := by ac_rfl
    rw [hh]
    omega
  have hQ := Qval t
  change Q t=j+8*j*z+9*z^2+80*j*z^2+10*j*z^3 at hQ
  have h : Q t+(a+1)=10*z^2*(a+1) := by
    rw [hQ]
    have he : 10*z^2*a=80*j*z^2+10*j*z^3 := by
      simp only [a,Nat.mul_add,Nat.add_mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      ac_rfl
    have hsum' : j+8*j*z+a+1=z^2 := by
      rw [show j+8*j*z=(8*z+1)*j by simp only [Nat.add_mul,Nat.one_mul];ac_rfl]
      omega
    calc
      _ = (j+8*j*z+a+1)+9*z^2+10*z^2*a := by rw [he];ac_rfl
      _ = _ := by rw [hsum'];simp only [Nat.mul_add,Nat.mul_one];omega
  have hx : (10*z^2-1)*(a+1)+(a+1)=10*z^2*(a+1) := by
    calc _ = ((10*z^2-1)+1)*(a+1) := by simp [Nat.add_mul]
         _ = _ := by rw [Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.pow_pos hz))]
  change Q t=(10*z^2-1)*(a+1)
  omega

theorem Nwidth (k d : Nat) : decimalLength (N k d)=L0 k :=
  decimalLength_value _ _ (W0bound k d) (Or.inr (W0lead k d))
theorem N1width (k : Nat) : decimalLength (N1 k)=L1 k :=
  decimalLength_value _ _ (W1bound k) (Or.inr (W1lead k))
theorem N2width (t : Nat) (ht : 0<t) : decimalLength (11*Q t)=RepLen t := by
  rw [←rep_clock t ht,←RepVal,step_value _ _ (RepBound t) (Or.inr (by rw [RepLead t ht];decide)),
    RepCarry0 t ht]
  simp only [Nat.zero_mul,Nat.add_zero]
  exact decimalLength_value _ _ (fun i _=>output_bounded _ i)
    (Or.inr (output_leading_positive _ _ (by simp [RepLen];omega) (by rw [RepLead t ht];decide) (RepCarry0 t ht)))

theorem constant_rank_crossing (k d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    step (step (N k d))=11*Q (k+2) ∧
      step (10*Q (k+2))=11*Q (k+2) ∧
      ¬Palindrome (N k d) ∧ ¬Palindrome (step (N k d)) ∧
      ¬Palindrome (11*Q (k+2)) ∧ ¬Palindrome (10*Q (k+2)) := by
  refine ⟨?_,rep_clock _ (by omega),Nsafe _ _,?_,N2safe _ (by omega),rep_safe _ (by omega)⟩
  · rw [first_clock _ _ hd hd9,second_clock]
  · rw [first_clock _ _ hd hd9];exact N1safe _

theorem next_factor (t : Nat) :
    11*Q t=(10*T t^2-1)*(11*((T t+8)*J t+1)) := by
  rw [Qfactor]
  ac_rfl

theorem literal_widths (k d : Nat) :
    decimalLength (N k d)=4*(k+2)+1 ∧
    decimalLength (N1 k)=4*(k+2)+2 ∧
    decimalLength (11*Q (k+2))=4*(k+2)+2 := by
  refine ⟨Nwidth k d,N1width k,?_⟩
  rw [N2width (k+2) (by omega)]
  simp [RepLen,Qlen]
  omega

theorem smallest_rank (d : Nat) (hd : 1≤d) (hd9 : d≤9) :
    let n:=99*(101+10*d)
    step n=109890 ∧ step (step n)=208791 ∧ step 189810=208791 ∧
      ¬Palindrome n ∧ ¬Palindrome 109890 ∧ ¬Palindrome 208791 ∧
      ¬Palindrome 189810 ∧ 10^4≤n ∧ n<10^5 ∧
      10^5≤109890 ∧ 109890<10^6 ∧ 10^5≤208791 ∧ 208791<10^6 := by
  have h : d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

#print axioms next_factor
#print axioms literal_widths
#print axioms smallest_rank
#print axioms N_factor
#print axioms Qfactor
#print axioms first_clock
#print axioms second_clock
#print axioms constant_rank_crossing
#print axioms Nwidth
#print axioms N1width
#print axioms N2width
end Fusion196.ConstantRankCrossing
