import Std

namespace Fusion196.AntiCapCollapse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

/-- Ordinary MSD-first digit-list value, used for local exact block arithmetic.
    For the source words the leading digit is positive. -/
def val : List Nat → Nat
  | [] => 0
  | d::w => d*10^w.length+val w

theorem append_value (a b : List Nat) :
    val (a++b)=val a*10^b.length+val b := by
  induction a with
  | nil => simp [val]
  | cons d w ih =>
    simp only [List.cons_append,val,List.length_append,ih,Nat.pow_add,Nat.add_mul]
    simp [Nat.mul_assoc,Nat.add_assoc]

theorem zeros (k : Nat) : val (List.replicate k 0)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,val,ih]

theorem nines (k : Nat) : val (List.replicate k 9)+1=10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [List.replicate_succ,val,List.length_replicate,Nat.pow_succ]
    omega

def q (k : Nat) := 10^k
def t (k : Nat) := 1000*q k
def C (k : Nat) : List Nat := [1,0]++List.replicate (k+2) 9++[0,1]
def N0 (k : Nat) : List Nat := C k++List.replicate (k+3) 0
def N1 (k : Nat) : List Nat :=
  [1,1,0]++(List.replicate (k+1) 0++[1,0])++
    (List.replicate (k+1) 9++[0,1])
def N2 (k : Nat) : List Nat :=
  [2,1,9]++(List.replicate k 9++[0,2,0])++
    (List.replicate (k+1) 9++[1,2])

theorem t_pow (k : Nat) : t k=10^(k+3) := by
  simp [t,q,Nat.pow_add,Nat.mul_comm]

theorem c_width (k : Nat) : (C k).length=k+6 := by simp [C]
theorem widths (k : Nat) :
    (N0 k).length=2*(k+3)+3 ∧
    (N1 k).length=(N0 k).length ∧
    (N2 k).length=(N0 k).length := by simp [N0,N1,N2,c_width]; omega

theorem c_pal (k : Nat) : (C k).reverse=C k := by
  simp [C,List.reverse_append,List.append_assoc]

theorem n2_form (k : Nat) :
    N2 k=[2,1]++List.replicate (k+1) 9++[0,2,0]++
      List.replicate (k+1) 9++[1,2] := by
  simp [N2,List.replicate_succ,List.append_assoc]

theorem n2_pal (k : Nat) : (N2 k).reverse=N2 k := by
  rw [n2_form]
  simp [List.reverse_append,List.append_assoc]

theorem c_balance (k : Nat) : val (C k)+99=110000*q k := by
  have h := nines (k+2)
  rw [Nat.pow_add] at h
  simp [C,append_value,val,Nat.pow_add,q,Nat.mul_comm] at *
  omega

theorem n0_balance (k : Nat) :
    val (N0 k)+99000*q k=110000000*(q k*q k) := by
  have h := congrArg (fun z => z*(1000*q k)) (c_balance k)
  simp only [Nat.add_mul] at h
  simp only [N0,append_value,List.length_replicate,zeros,Nat.add_zero,
    ←t_pow,t]
  have h1 : (99:Nat)*(1000*q k)=99000*q k := by ac_rfl
  have h2 : (110000*q k)*(1000*q k)=110000000*(q k*q k) := by ac_rfl
  rw [h1,h2] at h
  exact h

theorem rev_n0_balance (k : Nat) :
    val (N0 k).reverse+99=110000*q k := by
  simpa [N0,List.reverse_append,append_value,zeros,c_pal] using c_balance k

-- Padded middle and low block values, stated without nonlinear subtraction.
theorem mid1 (k : Nat) : val (List.replicate (k+1) 0++[1,0])=10 := by
  simp [append_value,val,zeros]
theorem low1 (k : Nat) :
    val (List.replicate (k+1) 9++[0,1])+99=1000*q k := by
  have h:=nines (k+1)
  rw [Nat.pow_succ] at h
  simp [append_value,val,q]
  omega

theorem mid2 (k : Nat) :
    val (List.replicate k 9++[0,2,0])+980=1000*q k := by
  have h:=nines k
  simp [append_value,val,q]
  omega

theorem low2 (k : Nat) :
    val (List.replicate (k+1) 9++[1,2])+88=1000*q k := by
  have h:=nines (k+1)
  rw [Nat.pow_succ] at h
  simp [append_value,val,q]
  omega

theorem n1_balance (k : Nat) :
    val (N1 k)+99=110000000*(q k*q k)+11000*q k := by
  have h := low1 k
  have hv : val (N1 k)=(110*t k+10)*t k+
      val (List.replicate (k+1) 9++[0,1]) := by
    unfold N1
    rw [append_value,append_value,mid1]
    rw [show val [1,1,0]=110 by decide]
    have h0 : (List.replicate (k+1) 0++[1,0]).length=k+3 := by simp
    have h9 : (List.replicate (k+1) 9++[0,1]).length=k+3 := by simp
    rw [h0,h9,←t_pow]
  rw [hv]
  unfold t
  simp only [Nat.add_mul]
  have h1 : (110:Nat)*(1000*q k)*(1000*q k)=110000000*(q k*q k) := by ac_rfl
  have h2 : (10:Nat)*(1000*q k)=10000*q k := by ac_rfl
  rw [h1,h2]
  omega

theorem rev_high1 (k : Nat) :
    val ([1,0]++List.replicate (k+1) 9)+1=110*q k := by
  have h:=nines (k+1)
  rw [Nat.pow_succ] at h
  simp [append_value,val,q,Nat.pow_succ]
  omega

theorem rev_mid1 (k : Nat) :
    val ([0,1]++List.replicate (k+1) 0)=10*q k := by
  simp [append_value,val,zeros,q,Nat.pow_succ,Nat.mul_comm]

theorem rev_n1_balance (k : Nat) :
    val (N1 k).reverse +990000*q k=
      110000000*(q k*q k)+11 := by
  have h := rev_high1 k
  have hm := congrArg (fun z => z*(1000000*q k)) h
  simp only [Nat.add_mul,Nat.one_mul] at hm
  have he : (110*q k)*(1000000*q k)=110000000*(q k*q k) := by ac_rfl
  rw [he] at hm
  have hr : (N1 k).reverse=([1,0]++List.replicate (k+1) 9)++
      ([0,1]++List.replicate (k+1) 0)++[0,1,1] := by
    simp [N1,List.reverse_append,List.append_assoc]
  rw [hr,append_value,append_value,rev_mid1]
  have hl : ([0,1]++List.replicate (k+1) 0).length=k+3 := by simp
  rw [hl,←t_pow]
  simp only [show ([0,1,1]:List Nat).length=3 by decide,
    show val [0,1,1]=11 by decide]
  unfold t
  simp only [Nat.add_mul]
  have h1 : val ([1,0]++List.replicate (k+1) 9)*(1000*q k)*1000=
      val ([1,0]++List.replicate (k+1) 9)*(1000000*q k) := by ac_rfl
  have h2 : (10*q k)*1000=10000*q k := by ac_rfl
  rw [show (10:Nat)^3=1000 by decide,h1,h2]
  omega

theorem n2_balance (k : Nat) :
    val (N2 k)+979000*q k+88=220000000*(q k*q k) := by
  have hm:=mid2 k
  have hl:=low2 k
  have h := congrArg (fun z => z*(1000*q k)) hm
  simp only [Nat.add_mul] at h
  have h1 : (980:Nat)*(1000*q k)=980000*q k := by ac_rfl
  have h2 : (1000*q k)*(1000*q k)=1000000*(q k*q k) := by ac_rfl
  rw [h1,h2] at h
  have hv : val (N2 k)=(219*t k+val (List.replicate k 9++[0,2,0]))*t k+
      val (List.replicate (k+1) 9++[1,2]) := by
    unfold N2
    rw [append_value,append_value]
    rw [show val [2,1,9]=219 by decide]
    have h0 : (List.replicate k 9++[0,2,0]).length=k+3 := by simp
    have h9 : (List.replicate (k+1) 9++[1,2]).length=k+3 := by simp
    rw [h0,h9,←t_pow]
  rw [hv]
  unfold t
  simp only [Nat.add_mul]
  have hh : (219:Nat)*(1000*q k)*(1000*q k)=219000000*(q k*q k) := by ac_rfl
  rw [hh]
  omega

theorem two_flat_sums (k : Nat) :
    val (N0 k)+val (N0 k).reverse=val (N1 k) ∧
    val (N1 k)+val (N1 k).reverse=val (N2 k) := by
  have h0:=n0_balance k
  have h0r:=rev_n0_balance k
  have h1:=n1_balance k
  have h1r:=rev_n1_balance k
  have h2:=n2_balance k
  omega

def Reduced (k : Nat) : List Nat :=
  List.replicate (k+3) 9++[1]++List.replicate (k+3) 0

theorem reduced_balance (k : Nat) :
    val (Reduced k)+9000*q k=10000000*(q k*q k) := by
  have hn:=nines (k+3)
  rw [←t_pow] at hn
  have h:=congrArg (fun z => 10*z*t k) hn
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at h
  have hv : val (Reduced k)=(val (List.replicate (k+3) 9)*10+1)*t k := by
    unfold Reduced
    rw [append_value,append_value]
    simp [zeros,val,←t_pow]
  rw [hv]
  unfold t at h ⊢
  simp only [Nat.add_mul,Nat.one_mul]
  have he : (10:Nat)*(1000*q k)*(1000*q k)=10000000*(q k*q k) := by ac_rfl
  have he' : (10:Nat)*(1000*q k)=10000*q k := by ac_rfl
  rw [he,he'] at h
  rw [Nat.mul_comm (val (List.replicate (k+3) 9)) 10]
  omega

theorem quotient_identity (k : Nat) :
    val (N0 k)=11*val (Reduced k) := by
  have h:=reduced_balance k
  have h0:=n0_balance k
  omega

def Start (k : Nat) : List Nat :=
  List.replicate (k+3) 9++[5]++List.replicate (k+3) 0
def GrowY (k : Nat) : List Nat :=
  [1,0]++List.replicate (k+3) 0++List.replicate (k+3) 9

theorem growth_widths (k : Nat) :
    (Start k).length=2*(k+3)+1 ∧
    (GrowY k).length=(Start k).length+1 ∧
    (N0 k).length=(GrowY k).length+1 := by
  simp [Start,GrowY,N0,c_width]
  omega

theorem start_balance (k : Nat) :
    val (Start k)+5000*q k=10000000*(q k*q k) := by
  have hn:=nines (k+3)
  rw [←t_pow] at hn
  have h:=congrArg (fun z => 10*z*t k) hn
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at h
  have hv : val (Start k)=(val (List.replicate (k+3) 9)*10+5)*t k := by
    unfold Start
    rw [append_value,append_value]
    simp [zeros,val,←t_pow]
  rw [hv]
  unfold t at h ⊢
  simp only [Nat.add_mul]
  have he : (10:Nat)*(1000*q k)*(1000*q k)=10000000*(q k*q k) := by ac_rfl
  have he' : (10:Nat)*(1000*q k)=10000*q k := by ac_rfl
  have h5 : (5:Nat)*(1000*q k)=5000*q k := by ac_rfl
  rw [he,he'] at h
  rw [h5,Nat.mul_comm (val (List.replicate (k+3) 9)) 10]
  omega

theorem rev_start_balance (k : Nat) :
    val (Start k).reverse+1=6000*q k := by
  have hn:=nines (k+3)
  rw [←t_pow] at hn
  have hr : (Start k).reverse=List.replicate (k+3) 0++[5]++List.replicate (k+3) 9 := by
    simp [Start,List.reverse_append,List.append_assoc]
  rw [hr,append_value,append_value]
  simp only [zeros,List.length_cons,List.length_nil,Nat.zero_mul,Nat.zero_add,
    val,List.length_replicate,←t_pow]
  unfold t at hn ⊢
  have h5 : (5:Nat)*(1000*q k)=5000*q k := by ac_rfl
  simp [h5]
  omega

theorem grow_balance (k : Nat) :
    val (GrowY k)+1=10000000*(q k*q k)+1000*q k := by
  have hn:=nines (k+3)
  rw [←t_pow] at hn
  have hv : val (GrowY k)=10*t k*t k+
      val (List.replicate (k+3) 9) := by
    unfold GrowY
    rw [append_value,append_value]
    simp [zeros,val,←t_pow]
  rw [hv]
  unfold t at hn ⊢
  have he : (10:Nat)*(1000*q k)*(1000*q k)=10000000*(q k*q k) := by ac_rfl
  rw [he]
  omega

theorem rev_grow_balance (k : Nat) :
    val (GrowY k).reverse+100000*q k=
      100000000*(q k*q k)+1 := by
  have hn:=nines (k+3)
  rw [←t_pow] at hn
  have h:=congrArg (fun z => z*t k*100) hn
  simp only [Nat.add_mul,Nat.one_mul] at h
  have hr : (GrowY k).reverse=
      List.replicate (k+3) 9++List.replicate (k+3) 0++[0,1] := by
    simp [GrowY,List.reverse_append,List.append_assoc]
  rw [hr,append_value,append_value]
  simp only [zeros,Nat.add_zero,List.length_replicate,←t_pow,
    show ([0,1]:List Nat).length=2 by decide,show val [0,1]=1 by decide]
  unfold t at h ⊢
  have he : (1000*q k)*(1000*q k)*100=100000000*(q k*q k) := by ac_rfl
  have he' : (1000*q k)*100=100000*q k := by ac_rfl
  rw [he,he'] at h
  omega

theorem two_growth_sums (k : Nat) :
    val (Start k)+val (Start k).reverse=val (GrowY k) ∧
    val (GrowY k)+val (GrowY k).reverse=val (N0 k) := by
  have h0:=start_balance k
  have h0r:=rev_start_balance k
  have h1:=grow_balance k
  have h1r:=rev_grow_balance k
  have h2:=n0_balance k
  omega

#print axioms growth_widths
#print axioms two_growth_sums
#print axioms quotient_identity
#print axioms append_value
#print axioms c_pal
#print axioms n2_pal
#print axioms widths
#print axioms two_flat_sums
end Fusion196.AntiCapCollapse
