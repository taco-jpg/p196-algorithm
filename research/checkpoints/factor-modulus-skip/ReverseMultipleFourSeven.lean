import P196.RenewalSourceObstructions.SourceRigidity.Padded
import P196.Foundations.SafeComponent

namespace Fusion196.ReverseMultipleFourSeven
open DecimalDigits ExactLengthResidues Lychrel196 X07GuardBridge PaperX07Rigidity
set_option autoImplicit false
set_option warningAsError true

def low (t:Nat→Int) (i:Nat) : Nat := (t i+2*t (i+1)).toNat
def high (t:Nat→Int) (i:Nat) : Nat := (2*t i+t (i+1)).toNat

def signedValue (t:Nat→Int) : Nat→Int
  | 0 => 0
  | k+1 => signedValue t k+t (k+1)*(10:Int)^k

structure Admissible (L:Nat) (t:Nat→Int) : Prop where
  width : 2≤L
  zero : t 0=0
  last : t L=0
  endpoint : 1≤t 1 ∧ t 1≤4
  mirror : ∀i,i≤L→t (L-i)=t i
  dlo : ∀i,i<L→0≤t i+2*t (i+1) ∧ t i+2*t (i+1)≤9
  dhi : ∀i,i<L→0≤2*t i+t (i+1) ∧ 2*t i+t (i+1)≤9

theorem carry_bounds (L:Nat) (t:Nat→Int) (h:Admissible L t) :
    ∀i,i≤L→-3≤t i ∧ t i≤6 := by
  intro i hi
  by_cases he:i=L
  · rw [he,h.last]; decide
  · have h1:=h.dlo i (by omega)
    have h2:=h.dhi i (by omega)
    omega

theorem adjacent_sum_bounds (L:Nat) (t:Nat→Int) (h:Admissible L t) :
    ∀i,i<L→0≤t i+t (i+1) ∧ t i+t (i+1)≤6 := by
  intro i hi
  have h1:=h.dlo i hi
  have h2:=h.dhi i hi
  omega

theorem low_balance (t:Nat→Int) (k:Nat)
    (h:∀i,i<k→0≤t i+2*t (i+1)) :
    (value (low t) k:Int)+(10:Int)^k*t k=12*signedValue t k+t 0 := by
  induction k with
  | zero => simp [value,signedValue]
  | succ k ih =>
    have hh:=ih (fun i hi=>h i (by omega))
    have hd:(low t k:Int)=t k+2*t (k+1) := Int.toNat_of_nonneg (h k (by omega))
    simp only [value,signedValue,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,hd,
      Nat.succ_eq_add_one,Int.pow_succ,Int.add_mul,Int.mul_add] at *
    change (value (low t) k:Int)+(t k*(10:Int)^k+2*t (k+1)*(10:Int)^k) +
      ((10:Int)^k*10)*t (k+1)=12*signedValue t k+12*(t (k+1)*(10:Int)^k)+t 0
    -- normalize powers before combining the induction equality.
    have he : (10:Int)^k * 10 * t (k+1)=10*((10:Int)^k*t (k+1)) := by ac_rfl
    rw [he]
    have h1 : (t k : Int)*(10:Int)^k=(10:Int)^k*t k := by ac_rfl
    have h2 : (2*t (k+1))*(10:Int)^k=2*((10:Int)^k*t (k+1)) := by ac_rfl
    have h3 : 12*(t (k+1)*(10:Int)^k)=12*((10:Int)^k*t (k+1)) := by ac_rfl
    rw [h1,h2,h3]
    omega

theorem high_balance (t:Nat→Int) (k:Nat)
    (h:∀i,i<k→0≤2*t i+t (i+1)) :
    (value (high t) k:Int)+2*(10:Int)^k*t k=21*signedValue t k+2*t 0 := by
  induction k with
  | zero => simp [value,signedValue]
  | succ k ih =>
    have hh:=ih (fun i hi=>h i (by omega))
    have hd:(high t k:Int)=2*t k+t (k+1) := Int.toNat_of_nonneg (h k (by omega))
    simp only [value,signedValue,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,hd,
      Nat.succ_eq_add_one,Int.pow_succ,Int.add_mul,Int.mul_add] at *
    change (value (high t) k:Int)+(2*t k*(10:Int)^k+t (k+1)*(10:Int)^k)+
      2*((10:Int)^k*10)*t (k+1)=21*signedValue t k+21*(t (k+1)*(10:Int)^k)+2*t 0
    have h1 : (2*t k)*(10:Int)^k=2*(10:Int)^k*t k := by ac_rfl
    have h2 : t (k+1)*(10:Int)^k=(10:Int)^k*t (k+1) := by ac_rfl
    have h3 : 2*((10:Int)^k*10)*t (k+1)=20*((10:Int)^k*t (k+1)) := by
      rw [show (20:Int)=2*10 by decide]; ac_rfl
    rw [h1,h2,h3]
    omega

theorem actual_role (L:Nat) (t:Nat→Int) (h:Admissible L t) :
    let N:=value (low t) L
    let T:= (signedValue t L).toNat
    10^(L-1)≤N ∧ N<10^L ∧ 0<T ∧ N=12*T ∧
    reverse10 N=21*T ∧ step N=33*T ∧ ¬Palindrome N := by
  dsimp
  have hlen:=h.width
  have hd:∀i,i<L→low t i≤9:=by
    intro i hi
    have hh:=h.dlo i hi
    unfold low
    omega
  have hh:∀i,i<L→high t i≤9:=by
    intro i hi
    have hh:=h.dhi i hi
    unfold high
    omega
  have hlo : 10^(L-1)≤value (low t) L := by
    have he : low t (L-1)≥1 := by
      unfold low
      rw [show L-1+1=L by omega,h.last,h.mirror 1 (by omega)]
      have hp:=h.endpoint.1
      omega
    have hL: L=(L-1)+1:=by omega
    have heq : value (low t) L=value (low t) (L-1)+low t (L-1)*10^(L-1) := by
      calc
        value (low t) L = value (low t) ((L-1)+1) := congrArg _ hL
        _ = _ := rfl
    have hm:=Nat.mul_le_mul_right (10^(L-1)) he
    rw [heq]
    omega
  have hhi:=value_lt_ten_pow _ _ hd
  have hREV:reverse10 (value (low t) L)=value (high t) L := by
    rw [reverse_canonical L _ (by omega) hlo hhi,reverse_value _ _ hd]
    apply value_congr
    intro i hi
    unfold reflected low high
    have ht1 : t (L-1-i)=t (i+1) := by
      rw [show L-1-i=L-(i+1) by omega,h.mirror (i+1) (by omega)]
    have ht2 : t (L-1-i+1)=t i := by
      rw [show L-1-i+1=L-i by omega,h.mirror i (by omega)]
    rw [ht1,ht2]
    congr 1
    omega
  have hN:=low_balance t L (fun i hi=>(h.dlo i hi).1)
  have hR:=high_balance t L (fun i hi=>(h.dhi i hi).1)
  rw [h.last,h.zero] at hN hR
  simp only [Int.mul_zero,Int.add_zero] at hN hR
  have hT: 0<signedValue t L := by
    have hp:0<10^(L-1):=Nat.pow_pos (by decide)
    omega
  have hTnat : ((signedValue t L).toNat:Int)=signedValue t L := Int.toNat_of_nonneg (by omega)
  refine ⟨hlo,hhi,by omega,by omega,?_,?_,?_⟩
  · rw [hREV]; omega
  · rw [step,hREV]; omega
  · intro hp
    unfold Palindrome at hp
    rw [hREV] at hp
    omega

/-- Every paired local normalization with both carry cuts in the ordinary
signed difference range preserves mirror equality. -/
theorem paired_cut (t u v x y : Int) (_ht:-3≤t ∧ t≤6)
    (hu:-3≤u ∧ u≤6) (hv:-3≤v ∧ v≤6)
    (hlo:7*x-4*y+t=10*u) (hhi:7*y-4*x+v=10*t) :
    u=v ∧ x=t+2*u ∧ y=2*t+u := by
  have he : 11*(x-y)=10*u+v-11*t := by omega
  have hm: (u-v)%11=0 := by omega
  have huv:u=v:=by omega
  rw [huv] at *
  omega


/-- Split a digit polynomial at a true radix cut. -/
theorem split_value (d:Nat→Nat) (k j:Nat) :
    value d (k+j)=value d k+10^k*value (fun i=>d (k+i)) j := by
  induction j with
  | zero => simp [value]
  | succ j ih =>
    rw [show k+(j+1)=(k+j)+1 by omega]
    simp only [value,ih,Nat.pow_add,Nat.mul_add]
    ac_rfl

def balance (d e:Nat→Nat) (k:Nat) : Int := 7*(value d k:Int)-4*(value e k:Int)

def tape (d e:Nat→Nat) (L k:Nat) : Int :=
    4*(value (fun i=>e (k+i)) (L-k):Int)-
      7*(value (fun i=>d (k+i)) (L-k):Int)

theorem cut_balance (d e:Nat→Nat) (L k:Nat) (hk:k≤L)
    (h:balance d e L=0) :
    balance d e k=(10:Int)^k*tape d e L k := by
  have hd:=split_value d k (L-k)
  have he:=split_value e k (L-k)
  rw [show k+(L-k)=L by omega] at hd he
  unfold balance at h ⊢
  rw [hd,he] at h
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.mul_add] at h
  unfold tape
  simp only [Int.mul_sub]
  have h7 : 7*((10:Nat):Int)^k*(value (fun i=>d (k+i)) (L-k):Int)
      = (10:Int)^k*(7*(value (fun i=>d (k+i)) (L-k):Int)) := by ac_rfl
  have h4 : 4*((10:Nat):Int)^k*(value (fun i=>e (k+i)) (L-k):Int)
      = (10:Int)^k*(4*(value (fun i=>e (k+i)) (L-k):Int)) := by ac_rfl
  have h7' : 7*(((10:Nat):Int)^k*(value (fun i=>d (k+i)) (L-k):Int))
      = (10:Int)^k*(7*(value (fun i=>d (k+i)) (L-k):Int)) := by ac_rfl
  have h4' : 4*(((10:Nat):Int)^k*(value (fun i=>e (k+i)) (L-k):Int))
      = (10:Int)^k*(4*(value (fun i=>e (k+i)) (L-k):Int)) := by ac_rfl
  rw [h7',h4'] at h
  omega

theorem local_tape (d e:Nat→Nat) (L k:Nat) (hk:k<L)
    (h:balance d e L=0) :
    7*(d k:Int)-4*(e k:Int)+tape d e L k=10*tape d e L (k+1) := by
  have h0:=cut_balance d e L k (by omega) h
  have h1:=cut_balance d e L (k+1) (by omega) h
  have hp:0<(10:Int)^k:=Int.pow_pos (by decide)
  unfold balance at h0 h1
  simp only [value,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.mul_add,Int.pow_succ] at h1
  have hd : 7*((d k:Int)*((10:Nat):Int)^k)=(10:Int)^k*(7*(d k:Int)) := by ac_rfl
  have he : 4*((e k:Int)*((10:Nat):Int)^k)=(10:Int)^k*(4*(e k:Int)) := by ac_rfl
  have hw : (10:Int)^k*10*tape d e L (k+1)=(10:Int)^k*(10*tape d e L (k+1)) := by ac_rfl
  rw [hd,he,hw] at h1
  have hb : (10:Int)^k*(7*(d k:Int)-4*(e k:Int)+tape d e L k)
      =(10:Int)^k*(10*tape d e L (k+1)) := by
    simp only [Int.mul_add,Int.mul_sub]
    omega
  exact Int.eq_of_mul_eq_mul_left (by omega : (10:Int)^k≠0) hb


/-- Full true-width original reverse-multiple classification. -/
theorem classify (L n:Nat) (hL:2≤L) (hlo:10^(L-1)≤n) (hhi:n<10^L)
    (he:7*n=4*reverse10 n) :
    ∃t:Nat→Int, Admissible L t ∧ n=value (low t) L := by
  let d:=paddedDigits n
  let e:=reflected d L
  let t:=tape d e L
  have hd:∀i,i<L→d i≤9:=fun i _=>paddedDigits_bound n i
  have hE:∀i,i<L→e i≤9:=fun i _=>paddedDigits_bound n (L-1-i)
  have hn : value d L=n:=paddedDigits_value n L hhi
  have hr : value e L=reverse10 n := by
    rw [reverse_canonical L n (by omega) hlo hhi,←hn,reverse_value _ _ hd]
  have hb:balance d e L=0 := by
    unfold balance
    rw [hn,hr]
    omega
  have ht0:t 0=0 := by
    have h:=cut_balance d e L 0 (by omega) hb
    simp [balance,value] at h
    exact h.symm
  have htL:t L=0 := by simp [t,tape,value]
  have hlc : ∀i,i<L→7*(d i:Int)-4*(e i:Int)+t i=10*t (i+1) :=
    fun i hi=>local_tape d e L i hi hb
  have htb:∀i,i≤L→-3≤t i ∧ t i≤6 := by
    intro i
    induction i with
    | zero => intro _; rw [ht0]; decide
    | succ i ih =>
      intro hi
      have hv:=ih (by omega)
      have hx:=hd i (by omega)
      have hy:=hE i (by omega)
      have hh:=hlc i (by omega)
      omega
  have hpair : ∀i,i<L→t (L-i)=t i→
      t (i+1)=t (L-1-i) ∧ (d i:Int)=t i+2*t (i+1) ∧ (e i:Int)=2*t i+t (i+1) := by
    intro i hi hm
    have hh:=hlc i hi
    have hh' :=hlc (L-1-i) (by omega)
    have hrev : e (L-1-i)=d i := by
      dsimp [e,reflected]
      rw [show L-1-(L-1-i)=i by omega]
    have hrev' : d (L-1-i)=e i := rfl
    rw [hrev,hrev',show L-1-i+1=L-i by omega,hm] at hh'
    exact paired_cut _ _ _ _ _ (htb i (by omega)) (htb (i+1) (by omega))
      (htb (L-1-i) (by omega)) hh hh'
  have hmir : ∀i,i≤L→t (L-i)=t i := by
    intro i
    induction i with
    | zero => intro _; simpa [ht0] using htL
    | succ i ih =>
      intro hi
      have hh:=(hpair i (by omega) (ih (by omega))).1
      rw [show L-(i+1)=L-1-i by omega]
      exact hh.symm
  have hvals:∀i,i<L→(d i:Int)=t i+2*t (i+1) ∧ (e i:Int)=2*t i+t (i+1) :=
    fun i hi=>(hpair i hi (hmir i (by omega))).2
  have hlead:1≤d (L-1) := by
    have hlt:=value_lt_ten_pow d (L-1) (fun i hi=>hd i (by omega))
    have heq : value d L=value d (L-1)+d (L-1)*10^(L-1) := by
      calc
        value d L = value d ((L-1)+1) := congrArg _ (by omega)
        _ = _ := rfl
    rw [hn] at heq
    by_cases hzero:d (L-1)=0
    · rw [hzero,Nat.zero_mul,Nat.add_zero] at heq
      omega
    · omega
  have hEnd : 1≤t 1 ∧ t 1≤4 := by
    have hp:=hvals 0 (by omega)
    simp only [Nat.zero_add,ht0,Int.zero_add,Int.mul_zero] at hp
    have hE0:e 0=d (L-1):=by simp [e,reflected]
    rw [hE0] at hp
    have hB:=hd 0 (by omega)
    omega
  have hA:Admissible L t := by
    refine ⟨hL,ht0,htL,hEnd,hmir,?_,?_⟩
    · intro i hi
      have hh:=(hvals i hi).1
      have hb:=hd i hi
      omega
    · intro i hi
      have hh:=(hvals i hi).2
      have hb:=hE i hi
      omega
  refine ⟨t,hA,?_⟩
  rw [←hn]
  apply value_congr
  intro i hi
  unfold low
  rw [←(hvals i hi).1]
  simp

/-- T=4 yields n=48 and rev=84; the quotient 3T=12 is not a palindrome. -/
theorem nonpal_quotient_example :
    reverse10 48=84 ∧ step 48=132 ∧ ¬Palindrome 12 ∧ ¬Palindrome 132 := by
  decide

#print axioms Fusion196.ReverseMultipleFourSeven.carry_bounds
#print axioms Fusion196.ReverseMultipleFourSeven.adjacent_sum_bounds
#print axioms Fusion196.ReverseMultipleFourSeven.actual_role
#print axioms Fusion196.ReverseMultipleFourSeven.paired_cut
#print axioms Fusion196.ReverseMultipleFourSeven.local_tape
#print axioms Fusion196.ReverseMultipleFourSeven.classify
#print axioms Fusion196.ReverseMultipleFourSeven.nonpal_quotient_example
end Fusion196.ReverseMultipleFourSeven
