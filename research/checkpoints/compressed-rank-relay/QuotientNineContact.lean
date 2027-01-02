import BinaryTernaryRelay

namespace Fusion196.QuotientNineContact
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset (shell)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- h=r+5. The algebraic rows use X=10^h; all carries are evaluated
by full-width decimal blocks rather than by a virtual quotient. -/
def X (r : Nat) := 10^(r+5)
def Y (r : Nat) := 10^r
theorem x_split (r : Nat) : X r=100000*Y r := by
  simp [X,Y,Nat.pow_add,Nat.mul_comm]
theorem x_large (r : Nat) : 100000≤X r := by
  rw [x_split]
  have h:1≤Y r := Nat.pow_pos (by decide)
  omega
theorem x_square (r : Nat) : X r≤X r*X r := by
  have h := x_large r
  simpa using Nat.mul_le_mul_left (X r) (show 1≤X r by omega)

def word (r d l mid a : Nat) : List Block := [(r+5,l),(r+5,mid),(d,a)]
def w0 (r : Nat) := word r 3 61 (X r-70) 269
def w1 (r : Nat) := word r 3 23 (X r-30) 429
def w2 (r : Nat) := word r 3 (X r-53) 49 750
def w3 (r : Nat) := word r 4 4 (X r-10) 1499
def w4 (r : Nat) := word r 4 (X r-55) 989 5500
def w5 (r : Nat) := word r 5 0 880 11000
def w6 (r : Nat) := word r 5 11 9680 11000
def wp (r : Nat) := word r 5 10 8800 10000

theorem word_bound (r d l mid a : Nat) (hl:l<X r) (hm:mid<X r)
    (ha:a<10^d) : Bounded (word r d l mid a) :=
  ⟨hl,hm,ha,True.intro⟩
theorem word_full (r d l mid a : Nat) (hl:l<X r) (hm:mid<X r)
    (ha:a<10^d) (hd:0<d) (hh:10^(d-1)≤a) : Full (word r d l mid a) :=
  full_cons _ _ _ hl (full_cons _ _ _ hm (full_single _ _ hd hh ha))
theorem word_num (r d l mid a : Nat) :
    num (word r d l mid a)=l+X r*mid+a*(X r*X r) := by
  simp [word,num,X,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]
theorem word_rev (r d l mid a : Nat) :
    backwards (word r d l mid a)=
    10^d*X r*paddedReverse (r+5) l+10^d*paddedReverse (r+5) mid+paddedReverse d a := by
  simp [word,backwards,scale,X,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem revsmall (r k : Nat) (hk:k<100000) :
    paddedReverse (r+5) k=Y r*paddedReverse 5 k := by
  rw [show r+5=5+r by omega,reverse_high_zeros 5 r k hk]
  rfl
theorem revneg (r k : Nat) (hk:0<k) (hk':k≤100000) :
    paddedReverse (r+5) (X r-k)+1+Y r*paddedReverse 5 (k-1)=X r := by
  have hx:=x_large r
  have h:=reverse_complement (r+5) (k-1) (by change k-1<X r; omega)
  change paddedReverse (r+5) (X r-1-(k-1))+paddedReverse (r+5) (k-1)+1=X r at h
  rw [show X r-1-(k-1)=X r-k by omega,revsmall r (k-1) (by omega)] at h
  omega
theorem lin (r c d k : Nat) (he:c*d=k*100000) :
    c*(Y r*d)=k*X r := by
  calc
    c*(Y r*d)=(c*d)*Y r := by ac_rfl
    _=(k*100000)*Y r := by rw [he]
    _=k*X r := by rw [x_split]; ac_rfl
theorem sq (r c d k : Nat) (he:c*d=k*100000) :
    c*X r*(Y r*d)=k*(X r*X r) := by
  calc
    c*X r*(Y r*d)=c*(Y r*d)*X r := by ac_rfl
    _=k*X r*X r := by rw [lin _ _ _ _ he]
    _=k*(X r*X r) := by ac_rfl
theorem sub_mul_balance (r k : Nat) (hk:k≤X r) :
    X r*(X r-k)+k*X r=X r*X r := by
  have h:=congrArg (fun t:Nat=>X r*t) (Nat.sub_add_cancel hk)
  simpa only [Nat.mul_add,Nat.mul_comm] using h

theorem bound0 (r : Nat) : Bounded (w0 r) := by
  have hx:=x_large r
  unfold w0
  apply word_bound <;> (try omega) <;> decide
theorem full0 (r : Nat) : Full (w0 r) := by
  have hx:=x_large r
  unfold w0
  apply word_full <;> (try omega) <;> decide
theorem num0 (r : Nat) : num (w0 r)+70*X r=270*(X r*X r)+61 := by
  have hx:=x_large r
  rw [w0,word_num]
  have hm:=sub_mul_balance r 70 (by omega)
  omega
theorem back0 (r : Nat) : backwards (w0 r)+38=160*(X r*X r)+40*X r := by
  rw [w0,word_rev,show (10^3:Nat)=1000 by decide,show paddedReverse 3 269=962 by decide +kernel]
  rw [revsmall r 61 (by decide),show paddedReverse 5 61=16000 by decide +kernel,sq r 1000 16000 160 (by decide)]
  have hm:=revneg r 70 (by decide) (by decide)
  rw [show paddedReverse 5 69=96000 by decide +kernel] at hm
  have hM:=congrArg (fun t:Nat=>1000*t) hm
  simp only [Nat.mul_add,Nat.mul_one] at hM
  rw [lin r 1000 96000 960 (by decide)] at hM
  omega
theorem safe0 (r : Nat) : ¬Palindrome (num (w0 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound0 r) (full0 r)] at hp
  have hn:=num0 r
  have hr:=back0 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound1 (r : Nat) : Bounded (w1 r) := by
  have hx:=x_large r
  unfold w1
  apply word_bound <;> (try omega) <;> decide
theorem full1 (r : Nat) : Full (w1 r) := by
  have hx:=x_large r
  unfold w1
  apply word_full <;> (try omega) <;> decide
theorem num1 (r : Nat) : num (w1 r)+30*X r=430*(X r*X r)+23 := by
  have hx:=x_large r
  rw [w1,word_num]
  have hm:=sub_mul_balance r 30 (by omega)
  omega
theorem back1 (r : Nat) : backwards (w1 r)+76=320*(X r*X r)+80*X r := by
  rw [w1,word_rev,show (10^3:Nat)=1000 by decide,show paddedReverse 3 429=924 by decide +kernel]
  rw [revsmall r 23 (by decide),show paddedReverse 5 23=32000 by decide +kernel,sq r 1000 32000 320 (by decide)]
  have hm:=revneg r 30 (by decide) (by decide)
  rw [show paddedReverse 5 29=92000 by decide +kernel] at hm
  have hM:=congrArg (fun t:Nat=>1000*t) hm
  simp only [Nat.mul_add,Nat.mul_one] at hM
  rw [lin r 1000 92000 920 (by decide)] at hM
  omega
theorem safe1 (r : Nat) : ¬Palindrome (num (w1 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound1 r) (full1 r)] at hp
  have hn:=num1 r
  have hr:=back1 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound2 (r : Nat) : Bounded (w2 r) := by
  have hx:=x_large r
  unfold w2
  apply word_bound <;> (try omega) <;> decide
theorem full2 (r : Nat) : Full (w2 r) := by
  have hx:=x_large r
  unfold w2
  apply word_full <;> (try omega) <;> decide
theorem num2 (r : Nat) : num (w2 r)+53=750*(X r*X r)+50*X r := by
  have hx:=x_large r
  rw [w2,word_num]
  have hl : X r-53+53=X r := by omega
  omega
theorem back2 (r : Nat) : backwards (w2 r)+60*X r=750*(X r*X r)+57 := by
  rw [w2,word_rev,show (10^3:Nat)=1000 by decide,show paddedReverse 3 750=57 by decide +kernel]
  have hl:=revneg r 53 (by decide) (by decide)
  rw [show paddedReverse 5 52=25000 by decide +kernel] at hl
  have hL:=congrArg (fun t:Nat=>1000*X r*t) hl
  simp only [Nat.mul_add,Nat.mul_one] at hL
  rw [sq r 1000 25000 250 (by decide)] at hL
  have hprod:1000*X r*X r=1000*(X r*X r) := by ac_rfl
  rw [hprod] at hL
  rw [revsmall r 49 (by decide),show paddedReverse 5 49=94000 by decide +kernel,lin r 1000 94000 940 (by decide)]
  omega
theorem safe2 (r : Nat) : ¬Palindrome (num (w2 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound2 r) (full2 r)] at hp
  have hn:=num2 r
  have hr:=back2 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound3 (r : Nat) : Bounded (w3 r) := by
  have hx:=x_large r
  unfold w3
  apply word_bound <;> (try omega) <;> decide
theorem full3 (r : Nat) : Full (w3 r) := by
  have hx:=x_large r
  unfold w3
  apply word_full <;> (try omega) <;> decide
theorem num3 (r : Nat) : num (w3 r)+10*X r=1500*(X r*X r)+4 := by
  have hx:=x_large r
  rw [w3,word_num]
  have hm:=sub_mul_balance r 10 (by omega)
  omega
theorem back3 (r : Nat) : backwards (w3 r)+59=4000*(X r*X r)+1000*X r := by
  rw [w3,word_rev,show (10^4:Nat)=10000 by decide,show paddedReverse 4 1499=9941 by decide +kernel]
  rw [revsmall r 4 (by decide),show paddedReverse 5 4=40000 by decide +kernel,sq r 10000 40000 4000 (by decide)]
  have hm:=revneg r 10 (by decide) (by decide)
  rw [show paddedReverse 5 9=90000 by decide +kernel] at hm
  have hM:=congrArg (fun t:Nat=>10000*t) hm
  simp only [Nat.mul_add,Nat.mul_one] at hM
  rw [lin r 10000 90000 9000 (by decide)] at hM
  omega
theorem safe3 (r : Nat) : ¬Palindrome (num (w3 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound3 r) (full3 r)] at hp
  have hn:=num3 r
  have hr:=back3 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound4 (r : Nat) : Bounded (w4 r) := by
  have hx:=x_large r
  unfold w4
  apply word_bound <;> (try omega) <;> decide
theorem full4 (r : Nat) : Full (w4 r) := by
  have hx:=x_large r
  unfold w4
  apply word_full <;> (try omega) <;> decide
theorem num4 (r : Nat) : num (w4 r)+55=5500*(X r*X r)+990*X r := by
  have hx:=x_large r
  rw [w4,word_num]
  have hl : X r-55+55=X r := by omega
  omega
theorem back4 (r : Nat) : backwards (w4 r)+110*X r=5500*(X r*X r)+55 := by
  rw [w4,word_rev,show (10^4:Nat)=10000 by decide,show paddedReverse 4 5500=55 by decide +kernel]
  have hl:=revneg r 55 (by decide) (by decide)
  rw [show paddedReverse 5 54=45000 by decide +kernel] at hl
  have hL:=congrArg (fun t:Nat=>10000*X r*t) hl
  simp only [Nat.mul_add,Nat.mul_one] at hL
  rw [sq r 10000 45000 4500 (by decide)] at hL
  have hprod:10000*X r*X r=10000*(X r*X r) := by ac_rfl
  rw [hprod] at hL
  rw [revsmall r 989 (by decide),show paddedReverse 5 989=98900 by decide +kernel,lin r 10000 98900 9890 (by decide)]
  omega
theorem safe4 (r : Nat) : ¬Palindrome (num (w4 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound4 r) (full4 r)] at hp
  have hn:=num4 r
  have hr:=back4 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound5 (r : Nat) : Bounded (w5 r) := by
  have hx:=x_large r
  unfold w5
  apply word_bound <;> (try omega) <;> decide
theorem full5 (r : Nat) : Full (w5 r) := by
  have hx:=x_large r
  unfold w5
  apply word_full <;> (try omega) <;> decide
theorem num5 (r : Nat) : num (w5 r)=11000*(X r*X r)+880*X r := by
  have hx:=x_large r
  rw [w5,word_num]
  omega
theorem back5 (r : Nat) : backwards (w5 r)=0*(X r*X r)+8800*X r+11 := by
  rw [w5,word_rev,show (10^5:Nat)=100000 by decide,show paddedReverse 5 11000=11 by decide +kernel]
  rw [revsmall r 0 (by decide),show paddedReverse 5 0=0 by decide +kernel,sq r 100000 0 0 (by decide)]
  rw [revsmall r 880 (by decide),show paddedReverse 5 880=8800 by decide +kernel,lin r 100000 8800 8800 (by decide)]
theorem safe5 (r : Nat) : ¬Palindrome (num (w5 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound5 r) (full5 r)] at hp
  have hn:=num5 r
  have hr:=back5 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem bound6 (r : Nat) : Bounded (w6 r) := by
  have hx:=x_large r
  unfold w6
  apply word_bound <;> (try omega) <;> decide
theorem full6 (r : Nat) : Full (w6 r) := by
  have hx:=x_large r
  unfold w6
  apply word_full <;> (try omega) <;> decide
theorem num6 (r : Nat) : num (w6 r)=11000*(X r*X r)+9680*X r+11 := by
  have hx:=x_large r
  rw [w6,word_num]
  omega
theorem back6 (r : Nat) : backwards (w6 r)=11000*(X r*X r)+8690*X r+11 := by
  rw [w6,word_rev,show (10^5:Nat)=100000 by decide,show paddedReverse 5 11000=11 by decide +kernel]
  rw [revsmall r 11 (by decide),show paddedReverse 5 11=11000 by decide +kernel,sq r 100000 11000 11000 (by decide)]
  rw [revsmall r 9680 (by decide),show paddedReverse 5 9680=8690 by decide +kernel,lin r 100000 8690 8690 (by decide)]
theorem safe6 (r : Nat) : ¬Palindrome (num (w6 r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (bound6 r) (full6 r)] at hp
  have hn:=num6 r
  have hr:=back6 r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem boundp (r : Nat) : Bounded (wp r) := by
  have hx:=x_large r
  unfold wp
  apply word_bound <;> (try omega) <;> decide
theorem fullp (r : Nat) : Full (wp r) := by
  have hx:=x_large r
  unfold wp
  apply word_full <;> (try omega) <;> decide
theorem nump (r : Nat) : num (wp r)=10000*(X r*X r)+8800*X r+10 := by
  have hx:=x_large r
  rw [wp,word_num]
  omega
theorem backp (r : Nat) : backwards (wp r)=1000*(X r*X r)+880*X r+1 := by
  rw [wp,word_rev,show (10^5:Nat)=100000 by decide,show paddedReverse 5 10000=1 by decide +kernel]
  rw [revsmall r 10 (by decide),show paddedReverse 5 10=1000 by decide +kernel,sq r 100000 1000 1000 (by decide)]
  rw [revsmall r 8800 (by decide),show paddedReverse 5 8800=880 by decide +kernel,lin r 100000 880 880 (by decide)]
theorem safep (r : Nat) : ¬Palindrome (num (wp r)) := by
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ (boundp r) (fullp r)] at hp
  have hn:=nump r
  have hr:=backp r
  have hx:=x_large r
  have hs:=x_square r
  omega

theorem actual_widths (r : Nat) :
    width (w0 r)=2*r+13 ∧ width (w1 r)=2*r+13 ∧ width (w2 r)=2*r+13 ∧
    width (w3 r)=2*r+14 ∧ width (w4 r)=2*r+14 ∧ width (w5 r)=2*r+15 ∧
    width (w6 r)=2*r+15 ∧ width (wp r)=2*r+15 := by
  simp [w0,w1,w2,w3,w4,w5,w6,wp,word,width] <;> omega

/-- Exact F,F,G,F,G,F original clocks, and a Pal1 same-next partner.
No infinite recurrence is asserted. -/
theorem relay (r : Nat) :
    step (num (w0 r))=num (w1 r) ∧ step (num (w1 r))=num (w2 r) ∧
    step (num (w2 r))=num (w3 r) ∧ step (num (w3 r))=num (w4 r) ∧
    step (num (w4 r))=num (w5 r) ∧ step (num (w5 r))=num (w6 r) ∧
    step (num (wp r))=num (w6 r) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [step,actual_reverse _ (bound0 r) (full0 r)]
    have hn:=num0 r
    have hr:=back0 r
    have ht:=num1 r
    omega
  · rw [step,actual_reverse _ (bound1 r) (full1 r)]
    have hn:=num1 r
    have hr:=back1 r
    have ht:=num2 r
    omega
  · rw [step,actual_reverse _ (bound2 r) (full2 r)]
    have hn:=num2 r
    have hr:=back2 r
    have ht:=num3 r
    omega
  · rw [step,actual_reverse _ (bound3 r) (full3 r)]
    have hn:=num3 r
    have hr:=back3 r
    have ht:=num4 r
    omega
  · rw [step,actual_reverse _ (bound4 r) (full4 r)]
    have hn:=num4 r
    have hr:=back4 r
    have ht:=num5 r
    omega
  · rw [step,actual_reverse _ (bound5 r) (full5 r)]
    have hn:=num5 r
    have hr:=back5 r
    have ht:=num6 r
    omega
  · rw [step,actual_reverse _ (boundp r) (fullp r)]
    have hn:=nump r
    have hr:=backp r
    have ht:=num6 r
    omega
/-- P is the literal palindrome 1 0^h 88 0^h 1. -/
def pword (r : Nat) : List Block :=
  [(1,1),(r+5,0),(2,88),(r+5,0),(1,1)]
theorem pbounded (r : Nat) : Bounded (pword r) := by
  have hx : 0<10^(r+5) := Nat.pow_pos (by decide)
  simp [pword,Bounded] <;> omega
theorem pfull (r : Nat) : Full (pword r) := by
  have hx:=x_large r
  unfold pword
  exact full_cons 1 1 _ (by decide) (full_cons (r+5) 0 _ (by change 0<X r;omega)
    (full_cons 2 88 _ (by decide) (full_cons (r+5) 0 _ (by change 0<X r;omega)
      (full_single 1 1 (by decide) (by decide) (by decide)))))
theorem pnum (r : Nat) : num (pword r)=1000*(X r*X r)+880*X r+1 := by
  simp [pword,num,X,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  change 10*(X r*88)+10*(X r*(X r*100))=X r*880+X r*(X r*1000)
  rw [show (880:Nat)=10*88 by decide,show (1000:Nat)=10*100 by decide]
  ac_rfl
theorem ppal (r : Nat) : Palindrome (num (pword r)) := by
  unfold Palindrome
  rw [actual_reverse _ (pbounded r) (pfull r)]
  simp [pword,backwards,scale,num,reverse_zero,show paddedReverse 1 1=1 by decide +kernel,
    show paddedReverse 2 88=88 by decide +kernel,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,
    Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem pal_source (r : Nat) : num (wp r)=10*num (pword r) := by
  rw [pnum]
  have hn:=nump r
  simp only [Nat.mul_add,Nat.mul_one]
  omega
#print axioms relay
#print axioms actual_widths
#print axioms safe6
#print axioms ppal
#print axioms pal_source
end Fusion196.QuotientNineContact
