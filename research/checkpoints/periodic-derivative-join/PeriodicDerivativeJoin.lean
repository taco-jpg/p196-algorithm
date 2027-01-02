import DerivativeAmplitudeReset
import P196.Foundations.SafeComponent

namespace Fusion196.PeriodicDerivativeJoin
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact original decimal block proof for the j=1, gap=4, two-run
periodic mask. The parameter k represents k+2 pulses. This is a
finite safe-component join only, not an all-time recurrence. -/
def Z : Nat := 1000000

def geom : Nat → Nat
  | 0 => 0
  | k+1 => 1+Z*geom k

theorem geom_pow (k : Nat) : Z^k=999999*geom k+1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,ih]
    simp only [geom,Z,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

theorem geom_tail (k : Nat) : geom (k+1)=geom k+Z^k := by
  have hp:=geom_pow k
  simp only [geom,Z] at *
  omega

def blocks (v : Nat) : Nat → List Block
  | 0 => []
  | k+1 => (6,v)::blocks v k

theorem blocks_width (v k : Nat) : width (blocks v k)=6*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [blocks,width,ih]
    omega

theorem blocks_scale (v k : Nat) : scale (blocks v k)=Z^k := by
  rw [scale_eq,blocks_width,Nat.pow_mul]
  rfl

theorem blocks_num (v k : Nat) : num (blocks v k)=v*geom k := by
  induction k with
  | zero => simp [blocks,num,geom]
  | succ k ih =>
    change v+Z*num (blocks v k)=v*(1+Z*geom k)
    rw [ih,Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem blocks_back (v k : Nat) :
    backwards (blocks v k)=paddedReverse 6 v*geom k := by
  induction k with
  | zero => simp [blocks,backwards,geom]
  | succ k ih =>
    change backwards (blocks v k)+scale (blocks v k)*paddedReverse 6 v=
      paddedReverse 6 v*geom (k+1)
    rw [ih,blocks_scale,geom_tail,Nat.mul_add]
    ac_rfl

theorem blocks_bound (v k : Nat) (hv:v<Z) : Bounded (blocks v k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih => exact ⟨hv,ih⟩

def body (k l v h : Nat) : List Block :=
  (6,l)::(blocks v k++[(6,h)])
def row (k l v h d c : Nat) : List Block :=
  body k l v h++[(d,c)]

theorem body_width (k l v h : Nat) : width (body k l v h)=6*k+12 := by
  simp [body,width,width_append,blocks_width]
  omega

theorem body_scale (k l v h : Nat) : scale (body k l v h)=Z*Z^k*Z := by
  simp [body,scale,scale_append,blocks_scale,Z,Nat.mul_assoc]

theorem body_num (k l v h : Nat) :
    num (body k l v h)=l+Z*v*geom k+Z*h*Z^k := by
  simp [body,num,num_append,blocks_num,blocks_scale,Z,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem body_back (k l v h : Nat) :
    backwards (body k l v h)=paddedReverse 6 h+
      Z*paddedReverse 6 v*geom k+Z*paddedReverse 6 l*Z^k := by
  simp [body,backwards,back_append,blocks_back,blocks_scale,scale_append,scale,
    Z,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem row_width (k l v h d c : Nat) : width (row k l v h d c)=6*k+12+d := by
  simp [row,width_append,body_width,width]

theorem row_num (k l v h d c : Nat) :
    num (row k l v h d c)=
      l+Z*v*geom k+(Z*h+Z*Z*c)*Z^k := by
  rw [row,num_append,body_num,body_scale]
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.add_mul]
  ac_rfl

theorem row_back (k l v h d c : Nat) :
    backwards (row k l v h d c)=paddedReverse d c+
      10^d*(paddedReverse 6 h+Z*paddedReverse 6 v*geom k+
        Z*paddedReverse 6 l*Z^k) := by
  rw [row,back_append,body_back]
  simp [backwards,scale,Nat.mul_assoc,Nat.add_comm]

theorem body_bound (k l v h : Nat) (hl:l<Z) (hv:v<Z) (hh:h<Z) :
    Bounded (body k l v h) :=
  ⟨hl,bound_append _ _ (blocks_bound _ _ hv) ⟨hh,True.intro⟩⟩

theorem body_full (k l v h : Nat) (hl:l<Z) (hv:v<Z)
    (hh:h<Z) (ht:100000≤h) : Full (body k l v h) := by
  unfold body
  exact full_cons _ _ _ hl (full_append _ _ (blocks_bound _ _ hv)
    (full_single 6 h (by decide) ht hh))

theorem row_bound (k l v h d c : Nat) (hl:l<Z) (hv:v<Z)
    (hh:h<Z) (hc:c<10^d) : Bounded (row k l v h d c) :=
  bound_append _ _ (body_bound _ _ _ _ hl hv hh) ⟨hc,True.intro⟩

theorem row_full (k l v h d c : Nat) (hl:l<Z) (hv:v<Z)
    (hh:h<Z) (hd:0<d) (ht:10^(d-1)≤c) (hc:c<10^d) :
    Full (row k l v h d c) :=
  full_append _ _ (body_bound _ _ _ _ hl hv hh)
    (full_single _ _ hd ht hc)

/-- N_P=(990)^(2r), r=k+2. -/
def w0 (k : Nat) := body k 990990 990990 990990
def w1 (k : Nat) := row k 90089 90090 90090 1 1
def w2 (k : Nat) := row k 990990 990990 890990 2 10
/-- N_D=11d(10^(6r−1)−1)+99 S, S=110 R_r(10^6). -/
def wd (k d : Nat) := row k (10890-11*d) 10890 (100000*d+10890) 1 d
/-- P is the palindrome 189(099)^(2r−2)0981. -/
def pword (k : Nat) := row k 990981 990990 890990 1 1
def wp (k : Nat) := row k 909810 909909 909909 2 18

theorem d_cases (d : Nat) (hd:1≤d) (hd':d≤8) :
    d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8 := by omega

theorem b0 (k : Nat) : Bounded (w0 k) :=
  body_bound _ _ _ _ (by decide) (by decide) (by decide)
theorem f0 (k : Nat) : Full (w0 k) :=
  body_full _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem b1 (k : Nat) : Bounded (w1 k) :=
  row_bound _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem f1 (k : Nat) : Full (w1 k) :=
  row_full _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem b2 (k : Nat) : Bounded (w2 k) :=
  row_bound _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem f2 (k : Nat) : Full (w2 k) :=
  row_full _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem bp (k : Nat) : Bounded (wp k) :=
  row_bound _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem fp (k : Nat) : Full (wp k) :=
  row_full _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem bpal (k : Nat) : Bounded (pword k) :=
  row_bound _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem fpal (k : Nat) : Full (pword k) :=
  row_full _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem bd (k d : Nat) (hd:1≤d) (hd':d≤8) : Bounded (wd k d) := by
  unfold wd
  apply row_bound <;> simp [Z] <;> omega
theorem fd (k d : Nat) (hd:1≤d) (hd':d≤8) : Full (wd k d) := by
  unfold wd
  apply row_full <;> simp [Z] <;> omega

theorem physical_widths (k d : Nat) :
    width (w0 k)=6*(k+2) ∧ width (w1 k)=6*(k+2)+1 ∧
    width (wd k d)=6*(k+2)+1 ∧ width (w2 k)=6*(k+2)+2 ∧
    width (wp k)=6*(k+2)+2 ∧ width (pword k)=6*(k+2)+1 := by
  simp [w0,w1,w2,wd,wp,pword,body_width,row_width] <;> omega

theorem num0 (k : Nat) : num (w0 k)=990990+990990000000*geom k+990990000000*Z^k := by
  rw [w0,body_num]
  unfold Z
  omega
theorem back0 (k : Nat) : backwards (w0 k)=99099+99099000000*geom k+99099000000*Z^k := by
  rw [w0,body_back]
  simp only [show paddedReverse 6 990990=99099 by decide +kernel]
  unfold Z
  omega

theorem num1 (k : Nat) : num (w1 k)=90089+90090000000*geom k+1090090000000*Z^k := by
  rw [w1,row_num]
  unfold Z
  omega
theorem back1 (k : Nat) : backwards (w1 k)=900901+900900000000*geom k+9800900000000*Z^k := by
  rw [w1,row_back]
  simp only [show paddedReverse 6 90089=980090 by decide +kernel,
    show paddedReverse 6 90090=90090 by decide +kernel,
    show paddedReverse 1 1=1 by decide +kernel]
  unfold Z
  omega

theorem num2 (k : Nat) : num (w2 k)=990990+990990000000*geom k+10890990000000*Z^k := by
  rw [w2,row_num]
  unfold Z
  omega
theorem back2 (k : Nat) : backwards (w2 k)=9909801+9909900000000*geom k+9909900000000*Z^k := by
  rw [w2,row_back]
  simp only [show paddedReverse 6 990990=99099 by decide +kernel,
    show paddedReverse 6 890990=99098 by decide +kernel,
    show paddedReverse 2 10=1 by decide +kernel]
  unfold Z
  omega

theorem nump (k : Nat) : num (wp k)=909810+909909000000*geom k+18909909000000*Z^k := by
  rw [wp,row_num]
  unfold Z
  omega
theorem backp (k : Nat) : backwards (wp k)=90990981+90990900000000*geom k+1890900000000*Z^k := by
  rw [wp,row_back]
  simp only [show paddedReverse 6 909810=18909 by decide +kernel,
    show paddedReverse 6 909909=909909 by decide +kernel,
    show paddedReverse 2 18=81 by decide +kernel]
  unfold Z
  omega

theorem numpal (k : Nat) : num (pword k)=990981+990990000000*geom k+1890990000000*Z^k := by
  rw [pword,row_num]
  unfold Z
  omega
theorem backpal (k : Nat) : backwards (pword k)=990981+990990000000*geom k+1890990000000*Z^k := by
  rw [pword,row_back]
  simp only [show paddedReverse 6 990981=189099 by decide +kernel,
    show paddedReverse 6 990990=99099 by decide +kernel,
    show paddedReverse 6 890990=99098 by decide +kernel,
    show paddedReverse 1 1=1 by decide +kernel]
  unfold Z
  omega

theorem d_data (k d : Nat) (hd:1≤d) (hd':d≤8) :
    num (wd k d)+backwards (wd k d)=
      990990+990990000000*geom k+10890990000000*Z^k ∧
    num (wd k d)≠backwards (wd k d) := by
  rcases d_cases d hd hd' with h|h|h|h|h|h|h|h <;> subst d
  all_goals rw [wd,row_num,row_back]
  all_goals have hP:=geom_pow k
  all_goals simp only [show paddedReverse 6 10890=98010 by decide +kernel,
    show (10890:Nat)-11*1=10879 by decide,
    show (100000:Nat)*1+10890=110890 by decide,
    show paddedReverse 6 10879=978010 by decide +kernel,
    show paddedReverse 6 110890=98011 by decide +kernel,
    show paddedReverse 1 1=1 by decide +kernel,
    show (10890:Nat)-11*2=10868 by decide,
    show (100000:Nat)*2+10890=210890 by decide,
    show paddedReverse 6 10868=868010 by decide +kernel,
    show paddedReverse 6 210890=98012 by decide +kernel,
    show paddedReverse 1 2=2 by decide +kernel,
    show (10890:Nat)-11*3=10857 by decide,
    show (100000:Nat)*3+10890=310890 by decide,
    show paddedReverse 6 10857=758010 by decide +kernel,
    show paddedReverse 6 310890=98013 by decide +kernel,
    show paddedReverse 1 3=3 by decide +kernel,
    show (10890:Nat)-11*4=10846 by decide,
    show (100000:Nat)*4+10890=410890 by decide,
    show paddedReverse 6 10846=648010 by decide +kernel,
    show paddedReverse 6 410890=98014 by decide +kernel,
    show paddedReverse 1 4=4 by decide +kernel,
    show (10890:Nat)-11*5=10835 by decide,
    show (100000:Nat)*5+10890=510890 by decide,
    show paddedReverse 6 10835=538010 by decide +kernel,
    show paddedReverse 6 510890=98015 by decide +kernel,
    show paddedReverse 1 5=5 by decide +kernel,
    show (10890:Nat)-11*6=10824 by decide,
    show (100000:Nat)*6+10890=610890 by decide,
    show paddedReverse 6 10824=428010 by decide +kernel,
    show paddedReverse 6 610890=98016 by decide +kernel,
    show paddedReverse 1 6=6 by decide +kernel,
    show (10890:Nat)-11*7=10813 by decide,
    show (100000:Nat)*7+10890=710890 by decide,
    show paddedReverse 6 10813=318010 by decide +kernel,
    show paddedReverse 6 710890=98017 by decide +kernel,
    show paddedReverse 1 7=7 by decide +kernel,
    show (10890:Nat)-11*8=10802 by decide,
    show (100000:Nat)*8+10890=810890 by decide,
    show paddedReverse 6 10802=208010 by decide +kernel,
    show paddedReverse 6 810890=98018 by decide +kernel,
    show paddedReverse 1 8=8 by decide +kernel
    ]
  all_goals unfold Z at *
  all_goals omega

/-- Numeric descriptions of the periodic source and the shifted derivative
    target, with subtraction avoided in the latter. -/
theorem geom_two (k : Nat) : geom (k+2)=1000001+1000000000000*geom k := by
  change 1+Z*(1+Z*geom k)=_
  unfold Z
  omega

theorem periodic_value (k : Nat) : num (w0 k)=990990*geom (k+2) := by
  rw [num0,geom_two]
  have hp:=geom_pow k
  omega

theorem derivative_value (k d : Nat) (hd:1≤d) (hd':d≤8) :
    num (wd k d)+11*d=1100000*d*Z^(k+1)+10890*geom (k+2) := by
  rcases d_cases d hd hd' with h|h|h|h|h|h|h|h <;> subst d
  all_goals rw [wd,row_num]
  all_goals have hp:=geom_pow k
  all_goals rw [geom_two,Nat.pow_succ]
  all_goals unfold Z at *
  all_goals omega

theorem safe0 (k : Nat) : ¬Palindrome (num (w0 k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (b0 k) (f0 k),num0,back0] at hp
  have hP:=geom_pow k
  omega
theorem safe1 (k : Nat) : ¬Palindrome (num (w1 k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (b1 k) (f1 k),num1,back1] at hp
  have hP:=geom_pow k
  omega
theorem safe2 (k : Nat) : ¬Palindrome (num (w2 k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (b2 k) (f2 k),num2,back2] at hp
  have hP:=geom_pow k
  omega
theorem safep (k : Nat) : ¬Palindrome (num (wp k)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bp k) (fp k),nump,backp] at hp
  have hP:=geom_pow k
  omega
theorem safed (k d : Nat) (hd:1≤d) (hd':d≤8) :
    ¬Palindrome (num (wd k d)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bd k d hd hd') (fd k d hd hd')] at hp
  exact (d_data k d hd hd').2 hp.symm

theorem ppal (k : Nat) : Palindrome (num (pword k)) := by
  unfold Palindrome
  rw [actual_reverse _ (bpal k) (fpal k),numpal,backpal]

theorem pal_source (k : Nat) : num (wp k)=10*num (pword k) := by
  rw [nump,numpal]
  have hP:=geom_pow k
  omega

theorem relay (k d : Nat) (hd:1≤d) (hd':d≤8) :
    step (num (w0 k))=num (w1 k) ∧
    step (num (w1 k))=num (w2 k) ∧
    step (num (wd k d))=num (w2 k) ∧
    step (num (wp k))=step (num (w2 k)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [step,actual_reverse _ (b0 k) (f0 k),num0,back0,num1]
    have hP:=geom_pow k
    omega
  · rw [step,actual_reverse _ (b1 k) (f1 k),num1,back1,num2]
    omega
  · rw [step,actual_reverse _ (bd k d hd hd') (fd k d hd hd'),(d_data k d hd hd').1,num2]
  · unfold step
    rw [actual_reverse _ (bp k) (fp k),actual_reverse _ (b2 k) (f2 k),
      nump,backp,num2,back2]
    have hP:=geom_pow k
    omega

/-- Actual connected safe component; the root still depends on k.
This does NOT establish an unbounded component for any one fixed root. -/
theorem connected (k d : Nat) (hd:1≤d) (hd':d≤8) :
    SafeComponent.Connected step Palindrome (num (w0 k)) (num (wd k d)) ∧
    SafeComponent.Connected step Palindrome (num (w0 k)) (num (wp k)) := by
  have he:=relay k d hd hd'
  have c0 : SafeComponent.Connected step Palindrome (num (w0 k)) (num (w0 k)) := .refl
  have c1 := SafeComponent.Connected.forward c0 (safe0 k)
  rw [he.1] at c1
  have c2 := SafeComponent.Connected.forward c1 (safe1 k)
  rw [he.2.1] at c2
  constructor
  · apply SafeComponent.Connected.backward (n:=num (wd k d)) _ (safed k d hd hd')
    rw [he.2.2.1]
    exact c2
  · apply SafeComponent.Connected.backward (n:=num (wp k)) _ (safep k)
    rw [he.2.2.2]
    exact SafeComponent.Connected.forward c2 (safe2 k)

#print axioms periodic_value
#print axioms derivative_value
#print axioms relay
#print axioms physical_widths
#print axioms safe2
#print axioms ppal
#print axioms pal_source
#print axioms connected
end Fusion196.PeriodicDerivativeJoin
