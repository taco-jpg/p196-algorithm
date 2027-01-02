import DerivativeAmplitudeReset

namespace Fusion196.BoundaryContactArithmetic
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pow (n : Nat) := 10^n
def phi (c C : Nat) := pow c-paddedReverse c (C-1)
def low (c C : Nat) := pow c-C
def high (C : Nat) := C-1

theorem pow_pos (n : Nat) : 0<pow n := Nat.pow_pos (by decide)
theorem pow_add (m n : Nat) : pow (m+n)=pow m*pow n := by simp [pow,Nat.pow_add]
theorem pow_succ (n : Nat) : pow (n+1)=10*pow n := by simp [pow,Nat.pow_succ,Nat.mul_comm]

theorem low_bound (c C : Nat) (hC : 0<C) (hc : C≤pow c) : low c C<pow c := by
  unfold low
  omega
theorem high_bound (c C : Nat) (hC : 0<C) (hc : C≤pow c) : high C<pow c := by
  unfold high
  omega
theorem phi_pos (c C : Nat) : 0<phi c C := by
  have h:=X07GuardBridge.paddedReverse_lt c (C-1)
  unfold phi pow
  omega
theorem phi_le (c C : Nat) : phi c C≤pow c := by unfold phi; omega

theorem reverse_low (c C : Nat) (hC : 0<C) (hc : C≤pow c) :
    paddedReverse c (low c C)=phi c C-1 := by
  have ht:=reverse_complement c (C-1) (high_bound c C hC hc)
  have h : pow c-1-(C-1)=low c C := by unfold low; omega
  change paddedReverse c (pow c-1-(C-1))+paddedReverse c (C-1)+1=pow c at ht
  rw [h] at ht
  unfold phi
  omega
theorem reverse_high (c C : Nat) :
    paddedReverse c (high C)=low c (phi c C) := by
  have h:=X07GuardBridge.paddedReverse_lt c (C-1)
  unfold high low phi pow
  omega

/-- One separated run of h occupied mask digits. -/
def runWord (c C h : Nat) : List Block :=
  shell c (low c C) (high C) (stock (h-c))
def gapWord (c g : Nat) : List Block := gap (g-c)

theorem run_width (c C h : Nat) (hc : c≤h) : width (runWord c C h)=h+c := by
  simp [runWord,shell_width,stock,width]
  omega
theorem gap_width (c g : Nat) : width (gapWord c g)=g-c := by simp [gapWord,gap,width]
theorem run_bound (c C h : Nat) (hC : 0<C) (hc : C≤pow c) :
    Bounded (runWord c C h) := by
  unfold runWord
  exact shell_bound _ _ _ _ (low_bound c C hC hc) (high_bound c C hC hc)
    (stock_same (h-c)).leftBound
theorem gap_bound (c g : Nat) : Bounded (gapWord c g) :=
  (gap_same (g-c)).leftBound

theorem run_num (c C h : Nat) (hC : 0<C) (hc : C≤pow c) (hh : c≤h) :
    num (runWord c C h)=C*(pow h-1) := by
  have hp:=pow_pos (h-c)
  have hl : low c C+C=pow c := by unfold low; omega
  have hv : high C+1=C := by unfold high; omega
  have ht : pow c*pow (h-c)=pow h := by rw [←pow_add,show c+(h-c)=h by omega]
  have hx : pow c*(pow (h-c)-1)+pow c=pow h := by
    have he:=congrArg (fun t : Nat=>pow c*t) (Nat.sub_add_cancel (show 1≤pow (h-c) by omega))
    simpa only [Nat.mul_add,Nat.mul_one,ht] using he
  unfold runWord
  rw [shell_num]
  simp only [stock,num,width,scale,nine,Nat.mul_zero,Nat.add_zero]
  change low c C+pow c*(pow (h-c)-1)+pow (c+(h-c))*high C=C*(pow h-1)
  rw [show c+(h-c)=h by omega]
  have hm:=congrArg (fun t : Nat=>pow h*t) hv
  simp only [Nat.mul_add,Nat.mul_one] at hm
  have hm':C*(pow h-1)+C=C*pow h := by
    have he:=congrArg (fun t : Nat=>C*t) (Nat.sub_add_cancel (show 1≤pow h by have hpos:=pow_pos h;omega))
    simpa only [Nat.mul_add,Nat.mul_one] using he
  rw [Nat.mul_comm C (pow h)] at hm'
  omega

theorem run_back (c C h : Nat) (hC : 0<C) (hc : C≤pow c) (hh : c≤h) :
    backwards (runWord c C h)=phi c C*(pow h-1) := by
  unfold runWord
  rw [shell_back,reverse_high c C,reverse_low c C hC hc]
  simp only [stock,backwards,scale,nine,reverse_nines,Nat.zero_add,Nat.one_mul,width]
  change low c (phi c C)+pow c*(pow (h-c)-1)+pow (c+(h-c))*(phi c C-1)=_
  rw [show phi c C-1=high (phi c C) by rfl,←run_num c (phi c C) h (phi_pos c C) (phi_le c C) hh]
  simp only [runWord,shell_num,stock,num,width,nine,Nat.mul_zero,Nat.add_zero,pow]

def rspan (base : Nat) : Shape → Nat
  | .single h => base+h
  | .double h g => (base+h)+(base+g)+(base+h)
  | .surround h g s => (base+h)+(base+g)+rspan base s+(base+g)+(base+h)

def rmask (base : Nat) : Shape → Nat
  | .single h => pow (base+h)-1
  | .double h g => pow (base+h)-1+pow (base+h+base+g)*(pow (base+h)-1)
  | .surround h g s =>
      pow (base+h)-1+pow (base+h+base+g)*rmask base s+
        pow (base+h+base+g+rspan base s+base+g)*(pow (base+h)-1)

def core (base c C : Nat) : Shape → List Block
  | .single h => runWord c C (base+h)
  | .double h g => runWord c C (base+h)++(gapWord c (base+g)++runWord c C (base+h))
  | .surround h g s => runWord c C (base+h)++
      (gapWord c (base+g)++(core base c C s++(gapWord c (base+g)++runWord c C (base+h))))

theorem core_width (base c C : Nat) (hb : c≤base) (s : Shape) :
    width (core base c C s)=rspan base s+c := by
  induction s with
  | single h => simp [core,rspan,run_width _ _ _ (by omega : c≤base+h)]
  | double h g =>
    simp [core,rspan,width_append,run_width _ _ _ (by omega : c≤base+h),gap_width]
    omega
  | surround h g s ih =>
    simp [core,rspan,width_append,run_width _ _ _ (by omega : c≤base+h),gap_width,ih]
    omega

theorem core_bound (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (s : Shape) :
    Bounded (core base c C s) := by
  induction s with
  | single h => exact run_bound _ _ _ hC hc
  | double h g =>
    exact bound_append _ _ (run_bound _ _ _ hC hc) (bound_append _ _ (gap_bound _ _) (run_bound _ _ _ hC hc))
  | surround h g s ih =>
    exact bound_append _ _ (run_bound _ _ _ hC hc)
      (bound_append _ _ (gap_bound _ _) (bound_append _ _ ih
      (bound_append _ _ (gap_bound _ _) (run_bound _ _ _ hC hc))))

theorem core_num (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (hb : c≤base) (s : Shape) :
    num (core base c C s)=C*rmask base s := by
  induction s with
  | single h => exact run_num _ _ _ hC hc (by omega)
  | double h g =>
    simp only [core,num_append,run_num _ _ _ hC hc (by omega : c≤base+h),scale_eq,
      run_width _ _ _ (by omega : c≤base+h),gapWord,gap,num,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    simp only [rmask]
    rw [show base+h+base+g=(base+h+c)+(base+g-c) by omega]
    simp only [pow,pow_add,Nat.pow_add,Nat.mul_add]
    ac_rfl
  | surround h g s ih =>
    simp only [core,num_append,run_num _ _ _ hC hc (by omega : c≤base+h),scale_eq,
      run_width _ _ _ (by omega : c≤base+h),gapWord,gap,num,width,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
      core_width _ _ _ hb s,ih]
    simp only [rmask]
    rw [show base+h+base+g=(base+h+c)+(base+g-c) by omega,
      show (base+h+c)+(base+g-c)+rspan base s+base+g=
        (base+h+c)+(base+g-c)+(rspan base s+c)+(base+g-c) by omega]
    simp only [pow,pow_add,Nat.pow_add,Nat.mul_add]
    ac_rfl

theorem core_back (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (hb : c≤base) (s : Shape) :
    backwards (core base c C s)=phi c C*rmask base s := by
  induction s with
  | single h => exact run_back _ _ _ hC hc (by omega)
  | double h g =>
    simp only [core,back_append,scale_append,run_back _ _ _ hC hc (by omega : c≤base+h),scale_eq,
      width_append,run_width _ _ _ (by omega : c≤base+h),gapWord,gap,backwards,width,reverse_zero,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add]
    simp only [rmask]
    rw [show base+h+base+g=(base+h+c)+(base+g-c) by omega]
    simp only [pow,pow_add,Nat.pow_add,Nat.mul_add]
    ac_rfl
  | surround h g s ih =>
    simp only [core,back_append,scale_append,run_back _ _ _ hC hc (by omega : c≤base+h),scale_eq,
      width_append,run_width _ _ _ (by omega : c≤base+h),gapWord,gap,backwards,width,reverse_zero,
      Nat.mul_zero,Nat.add_zero,Nat.zero_add,core_width _ _ _ hb s,ih]
    simp only [rmask]
    rw [show base+h+base+g=(base+h+c)+(base+g-c) by omega,
      show (base+h+c)+(base+g-c)+rspan base s+base+g=
        (base+h+c)+(base+g-c)+(rspan base s+c)+(base+g-c) by omega]
    simp only [pow,pow_add,Nat.pow_add,Nat.mul_add]
    ac_rfl

def firstLen (base : Nat) : Shape → Nat
  | .single h => base+h
  | .double h _ => base+h
  | .surround h _ _ => base+h

def tailCore (base c C : Nat) : Shape → List Block
  | .single _ => []
  | .double h g => [(c,high C),(base+g-c,0),(c,low c C),(base+h-c,nine (base+h-c))]
  | .surround h g s => [(c,high C),(base+g-c,0)]++core base c C s++
      [(base+g-c,0),(c,low c C),(base+h-c,nine (base+h-c))]

def inner (base c C : Nat) (s : Shape) : List Block :=
  (firstLen base s-c-1,nine (firstLen base s-c-1))::tailCore base c C s

theorem core_decompose (base c C : Nat) (s : Shape) :
    core base c C s = shell c (low c C) (high C)
      ((firstLen base s-c,nine (firstLen base s-c))::tailCore base c C s) := by
  cases s <;> simp [core,runWord,gapWord,stock,gap,shell,tailCore,firstLen,List.append_assoc]

theorem bound_prefix (xs ys : List Block) (h : Bounded (xs++ys)) : Bounded xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases x with ⟨m,v⟩
    exact ⟨h.1,ih h.2⟩

theorem core_tail_bound (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (s : Shape) :
    Bounded (tailCore base c C s) := by
  have h:=core_bound base c C hC hc s
  rw [core_decompose] at h
  exact bound_prefix _ _ h.2.2

theorem inner_bound (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (s : Shape) :
    Bounded (inner base c C s) := by
  unfold inner
  exact ⟨(stock_same _).leftBound.1,core_tail_bound base c C hC hc s⟩

theorem first_pos (base c : Nat) (hb : c+1≤base) (s : Shape) : 0<firstLen base s-c := by
  cases s <;> simp [firstLen] <;> omega

theorem inner_width (base c C : Nat) (hb : c+1≤base) (s : Shape) :
    c+1+width (inner base c C s)=rspan base s := by
  have he:=core_width base c C (by omega) s
  rw [core_decompose,shell_width] at he
  have hp:=first_pos base c hb s
  simp only [inner,width] at he ⊢
  omega

/-- Pad the high cap one digit; merge one low nine with the low cap. -/
def baseWord (base c C : Nat) (s : Shape) :=
  shell (c+1) (low (c+1) C) (high C) (inner base c C s)

theorem base_num (base c C : Nat) (_hC : 0<C) (hc : C≤pow c) (hb : c+1≤base) (s : Shape) :
    num (baseWord base c C s)=num (core base c C s) := by
  rw [core_decompose]
  unfold baseWord
  rw [shell_num,shell_num]
  simp only [inner,width,num,nine]
  let r:=firstLen base s-c
  let w:=width (tailCore base c C s)
  let z:=num (tailCore base c C s)
  have hr : 0<r := first_pos base c hb s
  have hrp : r-1+1=r := by omega
  change low (c+1) C+pow (c+1)*(pow (r-1)-1+pow (r-1)*z)+pow (c+1+(r-1+w))*high C =
    low c C+pow c*(pow r-1+pow r*z)+pow (c+(r+w))*high C
  have he : c+1+(r-1+w)=c+(r+w) := by omega
  rw [he]
  have hs : pow (c+1)*pow (r-1)=pow c*pow r := by
    rw [←pow_add,←pow_add,show c+1+(r-1)=c+r by omega]
  have hZ := congrArg (fun t:Nat=>t*z) hs
  have hC1 : C≤pow (c+1) := by rw [pow_succ];omega
  have hl : low c C+C=pow c := by unfold low;omega
  have hl' : low (c+1) C+C=pow (c+1) := by unfold low;omega
  have ht : pow c*(pow r-1)+pow c=pow c*pow r := by
    have hp:=pow_pos r
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun t:Nat=>pow c*t)
      (Nat.sub_add_cancel (show 1≤pow r by omega))
  have ht' : pow (c+1)*(pow (r-1)-1)+pow (c+1)=pow (c+1)*pow (r-1) := by
    have hp:=pow_pos (r-1)
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun t:Nat=>pow (c+1)*t)
      (Nat.sub_add_cancel (show 1≤pow (r-1) by omega))
  simp only [Nat.mul_add,Nat.mul_assoc] at hZ ⊢
  omega

theorem base_back (base c C : Nat) (hC : 0<C) (hc : C≤pow c) (hb : c+1≤base) (s : Shape) :
    backwards (baseWord base c C s)=10*backwards (core base c C s) := by
  rw [core_decompose]
  unfold baseWord
  rw [shell_back,shell_back]
  simp only [inner,width,backwards,scale_eq,nine,reverse_nines]
  let r:=firstLen base s-c
  let w:=width (tailCore base c C s)
  let z:=backwards (tailCore base c C s)
  have hr : 0<r := first_pos base c hb s
  change paddedReverse (c+1) (high C)+pow (c+1)*(z+pow w*(pow (r-1)-1))+
      pow (c+1+(r-1+w))*paddedReverse (c+1) (low (c+1) C)=
    10*(paddedReverse c (high C)+pow c*(z+pow w*(pow r-1))+
      pow (c+(r+w))*paddedReverse c (low c C))
  have hhi:=reverse_high_zeros c 1 (high C) (high_bound c C hC hc)
  change paddedReverse (c+1) (high C)=10*paddedReverse c (high C) at hhi
  have hlo : low (c+1) C=low c C+pow c*9 := by
    unfold low
    rw [pow_succ]
    omega
  have hrev := reverse_blocks c 1 (low c C) 9 (low_bound c C hC hc) (by decide)
  rw [←show low (c+1) C=low c C+10^c*9 by exact hlo] at hrev
  rw [reverse_one] at hrev
  change paddedReverse (c+1) (low (c+1) C)=9+10*paddedReverse c (low c C) at hrev
  rw [hhi,hrev,show c+1+(r-1+w)=c+(r+w) by omega,pow_succ]
  have hpow : pow r=10*pow (r-1) := by
    calc
      pow r = pow (r-1+1) := congrArg pow (by omega)
      _ = _ := pow_succ _
  have hstock : (pow (r-1)-1)+9*pow (r-1)=pow r-1 := by
    have hp:=pow_pos (r-1)
    rw [hpow]
    omega
  have hs : pow c*pow r*pow w=pow (c+(r+w)) := by
    rw [pow_add,pow_add]
    ac_rfl
  have hs' : pow c*pow (r-1)*pow w*10=pow (c+(r+w)) := by
    rw [←hs,hpow]
    ac_rfl
  have h9 : 10*pow c*pow w*(9*pow (r-1))=9*pow (c+(r+w)) := by
    rw [←hs']
    ac_rfl
  have hbalance : 10*pow c*pow w*(pow (r-1)-1)+9*pow (c+(r+w))=
      10*pow c*pow w*(pow r-1) := by
    calc
      _ = 10*pow c*pow w*((pow (r-1)-1)+9*pow (r-1)) := by rw [Nat.mul_add,h9]
      _ = _ := by rw [hstock]
  calc
    _ = 10*paddedReverse c (high C)+10*pow c*z+
        (10*pow c*pow w*(pow (r-1)-1)+9*pow (c+(r+w)))+
        10*pow (c+(r+w))*paddedReverse c (low c C) := by
          simp only [Nat.mul_add,Nat.add_mul]
          ac_rfl
    _ = _ := by
      rw [hbalance]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl

/-- Exact boundary-contact word, both outer caps share width c+1. -/
def contact (base c C D T : Nat) (s : Shape) :=
  shell (c+1) (low (c+1) D) T (inner base c C s)

theorem contact_width (base c C D T : Nat) (hb : c+1≤base) (s : Shape) :
    width (contact base c C D T s)=rspan base s+c+1 := by
  unfold contact
  rw [shell_width,inner_width base c C hb]
  omega
theorem contact_bound (base c C D T : Nat) (hC : 0<C) (hc : C≤pow c)
    (hD : 0<D) (hd : D≤pow (c+1)) (ht : T<pow (c+1)) (s : Shape) :
    Bounded (contact base c C D T s) :=
  shell_bound _ _ _ _ (low_bound _ _ hD hd) ht (inner_bound _ _ _ hC hc s)
theorem contact_full (base c C D T : Nat) (hC : 0<C) (hc : C≤pow c)
    (hD : 0<D) (hd : D≤pow (c+1)) (ht : T<pow (c+1)) (hT : pow c≤T) (s : Shape) :
    Full (contact base c C D T s) := by
  unfold contact shell
  exact full_cons _ _ _ (low_bound _ _ hD hd)
    (full_append _ _ (inner_bound _ _ _ hC hc s)
      (full_single _ _ (by omega) (by simpa [pow] using hT) ht))

theorem contact_num_balance (base c C D T : Nat)
    (hC : 0<C) (hc : C≤pow c) (hb : c+1≤base)
    (_hD : 0<D) (hd : D≤pow (c+1)) (s : Shape) :
    num (contact base c C D T s)+D+pow (rspan base s)*(C-1)=
      C*rmask base s+C+pow (rspan base s)*T := by
  have he:=base_num base c C hC hc hb s
  rw [core_num base c C hC hc (by omega) s] at he
  unfold baseWord at he
  rw [shell_num,inner_width base c C hb] at he
  unfold contact
  rw [shell_num,inner_width base c C hb]
  have hC' : C≤pow (c+1) := by rw [pow_succ];omega
  have hlow : low (c+1) C+C=pow (c+1) := by unfold low;omega
  have hlow' : low (c+1) D+D=pow (c+1) := by unfold low;omega
  change low (c+1) C + pow (c+1)*num (inner base c C s)+pow (rspan base s)*high C=C*rmask base s at he
  change low (c+1) D+pow (c+1)*num (inner base c C s)+pow (rspan base s)*T+D+
      pow (rspan base s)*(C-1)=_
  unfold high at he
  omega

theorem contact_rev_balance (base c C D T : Nat)
    (hC : 0<C) (hc : C≤pow c) (hb : c+1≤base)
    (hD : 0<D) (hd : D≤pow (c+1)) (s : Shape) :
    backwards (contact base c C D T s)+paddedReverse (c+1) (C-1)+
      pow (rspan base s)*paddedReverse (c+1) (D-1)=
    10*(phi c C*rmask base s)+paddedReverse (c+1) T+
      pow (rspan base s)*paddedReverse (c+1) (C-1) := by
  have he:=base_back base c C hC hc hb s
  rw [core_back base c C hC hc (by omega) s] at he
  unfold baseWord at he
  rw [shell_back,inner_width base c C hb] at he
  unfold contact
  rw [shell_back,inner_width base c C hb]
  have hC' : C≤pow (c+1) := by rw [pow_succ];omega
  have hr:=reverse_complement (c+1) (C-1) (high_bound _ _ hC hC')
  have hr':=reverse_complement (c+1) (D-1) (high_bound _ _ hD hd)
  have hl : pow (c+1)-1-(C-1)=low (c+1) C := by unfold low;omega
  have hl' : pow (c+1)-1-(D-1)=low (c+1) D := by unfold low;omega
  change paddedReverse (c+1) (pow (c+1)-1-(C-1))+paddedReverse (c+1) (C-1)+1=pow (c+1) at hr
  change paddedReverse (c+1) (pow (c+1)-1-(D-1))+paddedReverse (c+1) (D-1)+1=pow (c+1) at hr'
  rw [hl] at hr
  rw [hl'] at hr'
  have h1:=congrArg (fun t:Nat=>pow (rspan base s)*t) hr
  have h2:=congrArg (fun t:Nat=>pow (rspan base s)*t) hr'
  simp only [Nat.mul_add,Nat.mul_one] at h1 h2
  change paddedReverse (c+1) (high C)+pow (c+1)*backwards (inner base c C s)+
      pow (rspan base s)*paddedReverse (c+1) (low (c+1) C)=10*(phi c C*rmask base s) at he
  change paddedReverse (c+1) T+pow (c+1)*backwards (inner base c C s)+
    pow (rspan base s)*paddedReverse (c+1) (low (c+1) D)+paddedReverse (c+1) (C-1)+
    pow (rspan base s)*paddedReverse (c+1) (D-1)=_
  unfold high at he
  omega

#print axioms contact_num_balance
#print axioms contact_rev_balance
#print axioms contact_full
end Fusion196.BoundaryContactArithmetic
