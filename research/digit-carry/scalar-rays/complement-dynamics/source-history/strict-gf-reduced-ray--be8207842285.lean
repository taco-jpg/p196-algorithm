import StrictGFDeficit
namespace Fusion196.StrictGFReducedRay
open DecimalDigits
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def red (d:Row)(m:Nat)(i:Nat):Nat :=
  Sraw d m i-9*carry (Sraw d m) (m-i)

theorem red_exact (d:Row)(m i:Nat)(hd:∀j,j<m→d j≤9)(hi:i<m):
    red d m i+9*carry (Sraw d m) (m-i)=Sraw d m i ∧ red d m i≤9:=by
  let q:=Sraw d m
  let j:=m-1-i
  have hj:j<m:=by dsimp [j];omega
  have hq:∀k,k<m→q k≤18:=columnSum_bounded d m hd
  have hs:q i=q j:=columnSum_symmetric d m i hi
  have hbit:=carry_bounded q m hq j (by omega)
  have hQ:=hq i hi
  have he:m-i=j+1:=by dsimp [j];omega
  unfold red
  change q i-9*carry q (m-i)+9*carry q (m-i)=q i ∧ q i-9*carry q (m-i)≤9
  rw [he]
  have hC:carry q (j+1)=(q j+carry q j)/10:=rfl
  rw [←hs] at hC
  omega

def pad (d:Row)(m:Nat)(i:Nat):Nat:=if i<m then d i else 0
def shift (d:Row)(i:Nat):Nat:=if i=0 then 0 else d (i-1)
def topOne (m:Nat)(i:Nat):Nat:=if i=m then 1 else 0
def rhs (d:Row)(m:Nat)(i:Nat):Nat:=
  pad (red d m) m i+shift (red d m) i+topOne m i+2*oneUnit i

theorem shifted_value (d:Row)(m:Nat):value (shift d) (m+1)=10*value d m:=by
  induction m with
  |zero=>simp [value,shift]
  |succ m ih=>
    change value (shift d) (m+1)+shift d (m+1)*10^(m+1)=10*(value d m+d m*10^m)
    rw [ih]
    simp only [shift,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.pow_succ,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem padded_value (d:Row)(m:Nat):value (pad d m) (m+1)=value d m:=by
  change value (pad d m) m+pad d m m*10^m=value d m
  have he:value (pad d m) m=value d m:=by
    apply value_congr
    intro i hi
    simp [pad,hi]
  simp [he,pad]

theorem top_value (m:Nat):value (topOne m) (m+1)=10^m:=by
  have he:value (topOne m) m=value (fun _=>0) m:=by
    apply value_congr
    intro i hi
    simp [topOne,show i≠m by omega]
  have hz:∀k,value (fun _=>0) k=0:=by
    intro k
    induction k with
    |zero=>rfl
    |succ k ih=>simp [value,ih]
  change value (topOne m) m+topOne m m*10^m=10^m
  simp [he,hz,topOne]

theorem twice_one_value (m:Nat):value (fun i=>2*oneUnit i) (m+1)=2:=by
  have h:∀i,2*oneUnit i=oneUnit i+oneUnit i:=by intro i;omega
  have e:(fun i=>2*oneUnit i)=(fun i=>oneUnit i+oneUnit i):=funext h
  rw [e,value_add,oneUnit_value (m+1) (by omega)]

theorem rhs_value (d:Row)(m:Nat):value (rhs d m) (m+1)=10^m+11*value (red d m) m+2:=by
  unfold rhs
  rw [value_add,value_add,value_add,padded_value,shifted_value,top_value,twice_one_value]
  omega

def ivalue (f:Nat→Int):Nat→Int
  |0=>0
  |n+1=>ivalue f n+f n*10^n

theorem ivalue_nat (d:Row)(m:Nat):ivalue (fun i=>(d i:Int)) m=(value d m:Int):=by
  induction m with
  |zero=>rfl
  |succ m ih=>simp [ivalue,value,ih,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]

theorem telescope (f g delta:Nat→Int)(n:Nat)
    (h:∀i,i<n→f i=g i+delta i-10*delta (i+1)):
    ivalue f n=ivalue g n+delta 0-delta n*10^n:=by
  induction n with
  |zero=>simp [ivalue]
  |succ n ih=>
    have he:(10*delta (n+1))*10^n=delta (n+1)*10^(n+1):=by
      simp only [Int.pow_succ,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [ivalue,ivalue,ih (fun i hi=>h i (by omega)),h n (by omega)]
    simp only [Int.add_mul,Int.sub_mul,he]
    omega

def delta (d:Row)(m i:Nat):Int:=
  if i=0∨i=m+1 then 0 else
    (carry (Sraw d m) i:Int)-carry (Sraw d m) (m+1-i)

theorem column_identity (d:Row)(m i:Nat)(hm:0<m)(hd:∀j,j<m→d j≤9)(hi:i<m+1):
    (plusOne (Wraw 1 d m) i:Int)=(rhs d m i:Int)+delta d m i-10*delta d m (i+1):=by
  let q:=Sraw d m
  have h0:carry q 0=0:=rfl
  by_cases hZ:i=0
  · subst i
    have hr: red d m 0+9*carry q m=q 0:=by simpa [q] using (red_exact d m 0 hd hm).1
    have hC:=column_equation q 0
    change output q 0+10*carry q 1=q 0+carry q 0 at hC
    have hM:0<m:=hm
    unfold plusOne Wraw columnSum reflected Hdigits rhs pad shift topOne oneUnit delta
    simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.zero_add,Nat.reduceEqDiff,if_true,if_false,Nat.lt_irrefl,
      hM,show m≠0 by omega,show (0:Nat)≠m by omega,true_or,false_or,or_false,show 1≠0 by decide,show 1≠m+1 by omega,
      show m+1-1=m by omega, show m+1-1-0=m by omega,show m+1-1-1=m-1 by omega]
    change ((output q 0 + (1+carry q m)+1:Nat):Int)=
      ((red d m 0+0+0+2*1:Nat):Int)+0-10*((carry q 1:Int)-carry q m)
    omega
  · by_cases he:i=m
    · subst i
      have hR:(m+1)-1-m=0:=by omega
      have hs:q (m-1)=q 0:=by
        have hh:=columnSum_symmetric d m (m-1) (by omega)
        have hEq:m-1-(m-1)=0:=Nat.sub_self _
        simpa [q,Sraw,hEq] using hh
      have hr:red d m (m-1)+9*carry q 1=q 0:=by
        have h:= (red_exact d m (m-1) hd (by omega)).1
        rw [show m-(m-1)=1 by omega] at h
        change red d m (m-1)+9*carry q 1=q (m-1) at h
        rw [hs] at h
        exact h
      have hC:=column_equation q 0
      change output q 0+10*carry q 1=q 0+carry q 0 at hC
      unfold plusOne Wraw columnSum reflected Hdigits rhs pad shift topOne oneUnit delta
      simp only [hR,hZ,Nat.lt_irrefl,if_false,if_true,hm,show m≠m+1 by omega,
        show m+1≠0 by omega,show m+1-m=1 by omega]
      change ((1+carry q m+output q 0+0):Int)=
        ((0+red d m (m-1)+1+2*0):Int)+((carry q m:Int)-carry q 1)-10*0
      omega
    · have hI:i<m:=by omega
      have hj:m-i<m:=by omega
      have hp:i-1<m:=by omega
      have hs:q (m-i)=q (i-1):=by
        have hh:=columnSum_symmetric d m (m-i) hj
        rw [show m-1-(m-i)=i-1 by omega] at hh
        exact hh
      have hr0: red d m i+9*carry q (m-i)=q i:=(red_exact d m i hd hI).1
      have hr1: red d m (i-1)+9*carry q (m+1-i)=q (i-1):=by
        have hh:=(red_exact d m (i-1) hd hp).1
        rw [show m-(i-1)=m+1-i by omega] at hh
        exact hh
      have hc0:=column_equation q i
      have hc1:=column_equation q (m-i)
      unfold plusOne Wraw columnSum reflected Hdigits rhs pad shift topOne oneUnit delta
      simp only [show m+1-1-i=m-i by omega,hI,hj,hZ,he,if_false,if_true,
        show i≠m+1 by omega,show i+1≠0 by omega,show i+1≠m+1 by omega,
        show m+1-(i+1)=m-i by omega]
      change ((output q i+output q (m-i)+0):Int)=
        ((red d m i+red d m (i-1)+0+2*0):Int)+
          ((carry q i:Int)-carry q (m+1-i))-10*((carry q (i+1):Int)-carry q (m-i))
      rw [show m-i+1=m+1-i by omega] at hc1
      omega

theorem reduced_identity (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    value (Jdigits 1 d m) (m+1)+incCarry (Wraw 1 d m) (m+1)*10^(m+1)=
      10^m+11*value (red d m) m+2:=by
  have h:=telescope (fun i=>(plusOne (Wraw 1 d m) i:Int)) (fun i=>(rhs d m i:Int))
    (delta d m) (m+1) (fun i hi=>column_identity d m i hm hd hi)
  rw [ivalue_nat,ivalue_nat] at h
  simp only [delta,Nat.zero_eq, true_or,if_true,Nat.add_eq,or_true,Int.zero_mul,Int.add_zero,Int.sub_zero] at h
  have hEq:value (plusOne (Wraw 1 d m)) (m+1)=value (rhs d m) (m+1):=by omega
  have hn:=value_output (plusOne (Wraw 1 d m)) (m+1)
  rw [hEq,rhs_value] at hn
  simpa [Jdigits,incCarry] using hn

theorem value_lt_pow (q:Row)(n:Nat)(hq:∀i,i<n→q i≤9):value q n<10^n:=by
  induction n with
  |zero=>simp [value]
  |succ n ih=>
    have hV:=ih (fun i hi=>hq i (by omega))
    have hq' := hq n (by omega)
    have hm:=Nat.mul_le_mul_right (10^n) hq'
    simp only [value,Nat.pow_succ]
    omega

theorem reduced_gate (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    incCarry (Wraw 1 d m) (m+1)=0 ↔
      11*value (red d m) m+2 < 9*10^m:=by
  have h:=reduced_identity d m hm hd
  have hV:=value_lt_pow (Jdigits 1 d m) (m+1) (fun i _=>output_bounded _ i)
  have hP:0<10^(m+1):=Nat.pow_pos (by decide)
  constructor
  · intro hz
    rw [hz,Nat.zero_mul,Nat.add_zero] at h
    rw [Nat.pow_succ] at hV
    omega
  · intro hD
    by_cases hn:incCarry (Wraw 1 d m) (m+1)=0
    · exact hn
    · have hb:1≤incCarry (Wraw 1 d m) (m+1):=by omega
      have he:=Nat.mul_le_mul_right (10^(m+1)) hb
      rw [Nat.one_mul] at he
      have hPow:10^(m+1)=10^m*10:=Nat.pow_succ 10 m
      omega

theorem red_pair (d:Row)(m i:Nat)(hd:∀j,j<m→d j≤9)(hi:i<m):
    red d m i=red d m (m-1-i) ∨
      (red d m i=0 ∧ red d m (m-1-i)=9) ∨
      (red d m i=9 ∧ red d m (m-1-i)=0):=by
  let j:=m-1-i
  have hj:j<m:=by dsimp [j];omega
  obtain ⟨he,he9⟩:=red_exact d m i hd hi
  obtain ⟨hf,hf9⟩:=red_exact d m j hd hj
  have hs:Sraw d m i=Sraw d m j:=columnSum_symmetric d m i hi
  have hc:=carry_bounded (Sraw d m) m (columnSum_bounded d m hd) (m-i) (by omega)
  have hc':=carry_bounded (Sraw d m) m (columnSum_bounded d m hd) (m-j) (by omega)
  change red d m i=red d m j ∨ (red d m i=0∧red d m j=9) ∨ (red d m i=9∧red d m j=0)
  omega

def affRaw (r:Row)(m:Nat)(i:Nat):Nat:=
  pad r m i+shift r i+topOne m i+2*oneUnit i

def affDigits (r:Row)(m:Nat):Row:=output (affRaw r m)

theorem aff_value (r:Row)(m:Nat):value (affRaw r m) (m+1)=10^m+11*value r m+2:=by
  unfold affRaw
  rw [value_add,value_add,value_add,padded_value,shifted_value,top_value,twice_one_value]
  omega

theorem aff_match (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    ∀i,i<m+1→Jdigits 1 d m i=affDigits (red d m) m i:=by
  have h:=reduced_identity d m hm hd
  have ha:=value_output (affRaw (red d m) m) (m+1)
  rw [aff_value] at ha
  have hJ:=value_lt_pow (Jdigits 1 d m) (m+1) (fun i _=>output_bounded _ i)
  have hA:=value_lt_pow (affDigits (red d m) m) (m+1) (fun i _=>output_bounded _ i)
  have hP:0<10^(m+1):=Nat.pow_pos (by decide)
  change value (affDigits (red d m) m) (m+1)+carry (affRaw (red d m) m) (m+1)*10^(m+1)=_ at ha
  have e: value (Jdigits 1 d m) (m+1)=value (affDigits (red d m) m) (m+1):=by
    have eh:=congrArg (fun x:Nat=>x%10^(m+1)) (h.trans ha.symm)
    simpa only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hJ,Nat.mod_eq_of_lt hA] using eh
  exact value_injective _ _ _ (fun i _=>output_bounded _ i) (fun i _=>output_bounded _ i) e

open Fusion196.StrictGFDeficit
theorem reduced_ray_existence (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (hgate:∀t,11*value (red (iter d m t) (m+t)) (m+t)+2<9*10^(m+t)):
    Lychrel196.DecimalLychrelExistence:=by
  apply existence d m hd
  intro t
  exact (reduced_gate (iter d m t) (m+t) (by omega) (iter_bound d m hd t)).mpr (hgate t)

open FoldedDecimal

theorem red_congr (d e:Row)(m:Nat)(h:∀i,i<m→d i=e i):
    ∀i,i<m→red d m i=red e m i:=by
  intro i hi
  have hq:∀j,j<m→Sraw d m j=Sraw e m j:=by
    intro j hj
    unfold Sraw columnSum reflected
    rw [h j hj,h (m-1-j) (by omega)]
  unfold red
  rw [hq i hi,carry_congr_upto _ _ _ hq (m-i) (by omega)]

theorem aff_congr (d e:Row)(m:Nat)(h:∀i,i<m→d i=e i):
    ∀i,i<m+1→affDigits d m i=affDigits e m i:=by
  intro i hi
  apply output_congr_upto _ _ (m+1) _ i hi
  intro j hj
  unfold affRaw pad shift
  by_cases hu:j<m
  · by_cases hz:j=0
    · subst j
      simp [hu,h 0 hu]
    · simp [hu,hz,h j hu,h (j-1) (by omega)]
  · by_cases hz:j=0
    · subst j
      simp [hu]
    · simp [hu,hz,h (j-1) (by omega)]

def rayNext (r:Row)(m:Nat):Row:=red (affDigits r m) (m+1)
def rayIter (r:Row)(m:Nat):Nat→Row
  |0=>r
  |t+1=>rayNext (rayIter r m t) (m+t)

theorem ray_iter_match (r:Row)(m t:Nat):
    ∀i,i<m+t+1→
      iter (affDigits r m) (m+1) t i=affDigits (rayIter r m t) (m+t) i:=by
  induction t with
  |zero=>intro i _;rfl
  |succ t ih=>
    intro i hi
    have hM:m+1+t=m+t+1:=by omega
    have hD:∀j,j<m+t+1→iter (affDigits r m) (m+1) t j≤9:=by
      intro j hp
      exact iter_bound (affDigits r m) (m+1) (fun j _=>output_bounded _ _) t j (by omega)
    have hred:=red_congr _ _ (m+t+1) ih
    have ha:=aff_match (iter (affDigits r m) (m+1) t) (m+t+1) (by omega) hD
    have hc:=aff_congr _ _ (m+t+1) hred
    simp only [iter,rayIter,rayNext,hM]
    exact (ha i (by omega)).trans (hc i (by omega))

/-- Autonomous reduced-ray formulation: an arbitrary finite padded initial
ray gives an actual decimal seed if its own recursive affine/reduced
updates obey the exact gate. No independent exterior or center choice. -/
theorem autonomous_ray_existence (r:Row)(m:Nat)
    (hgate:∀t,11*value (rayIter r m t) (m+t)+2<9*10^(m+t)):
    Lychrel196.DecimalLychrelExistence:=by
  apply reduced_ray_existence (affDigits r m) (m+1) (by omega) (fun i _=>output_bounded _ _)
  intro t
  have hm:m+1+t=m+t+1:=by omega
  rw [hm]
  have he: value (red (iter (affDigits r m) (m+1) t) (m+t+1)) (m+t+1)=
      value (rayIter r m (t+1)) (m+t+1):=by
    apply value_congr
    intro i hi
    exact red_congr _ _ (m+t+1) (ray_iter_match r m t) i hi
  rw [he]
  exact hgate (t+1)

#print axioms ray_iter_match
#print axioms autonomous_ray_existence
#print axioms reduced_gate
#print axioms red_pair
#print axioms aff_match
#print axioms reduced_ray_existence
#print axioms red_exact
#print axioms reduced_identity
end Fusion196.StrictGFReducedRay
