import CompressedRankBridge

namespace Fusion196.DerivativePalRole
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nine (k : Nat) := 10^k-1
def rep (a b al A bl B cl C dl D : Nat) : List Block :=
  [(dl,D),(a,nine a),(cl,C),(b,nine b),(bl,B),(a,nine a),(al,A)]

theorem nine_lt (k : Nat) : nine k<10^k := by
  have hp : 0<10^k := Nat.pow_pos (by decide)
  unfold nine
  omega

theorem rep_bound (a b al A bl B cl C dl D : Nat)
    (hA : A<10^al) (hB : B<10^bl) (hC : C<10^cl) (hD : D<10^dl) :
    Bounded (rep a b al A bl B cl C dl D) :=
  ⟨hD,nine_lt a,hC,nine_lt b,hB,nine_lt a,hA,True.intro⟩

theorem rep_full (a b al A bl B cl C dl D : Nat)
    (hA : A<10^al) (hB : B<10^bl) (hC : C<10^cl) (hD : D<10^dl)
    (ha : 0<al) (hlo : 10^(al-1)≤A) :
    Full (rep a b al A bl B cl C dl D) := by
  unfold rep
  exact full_cons _ _ _ hD (full_cons _ _ _ (nine_lt a)
    (full_cons _ _ _ hC (full_cons _ _ _ (nine_lt b)
    (full_cons _ _ _ hB (full_cons _ _ _ (nine_lt a)
    (full_single _ _ ha hlo hA))))))

theorem rep_reverse (a b al A bl B cl C dl D : Nat) :
    backwards (rep a b al A bl B cl C dl D)=
      num (rep a b dl (paddedReverse dl D) cl (paddedReverse cl C)
        bl (paddedReverse bl B) al (paddedReverse al A)) := by
  simp only [rep,backwards,scale,num,nine,reverse_nines,
    Nat.zero_add,Nat.add_zero,Nat.mul_zero,Nat.zero_mul,Nat.one_mul,Nat.mul_one,
    Nat.mul_add,Nat.add_mul]
  ac_rfl

/-- Exact additive polynomial balance; X,Y are the two stock powers. -/
theorem rep_balance (a b al A bl B cl C dl D : Nat)
    (hB : B<10^bl) (hC : C<10^cl) (hD : D<10^dl) :
    num (rep a b al A bl B cl C dl D)+
      (10^dl-D)+10^dl*(10^cl-C-1)*10^a+
      10^dl*10^cl*(10^bl-B-1)*10^a*10^b =
      10^dl*10^cl*10^bl*(A+1)*10^a*10^a*10^b := by
  let d:=10^dl
  let c:=10^cl
  let f:=10^bl
  let X:=10^a
  let Y:=10^b
  have dx : 0<X := Nat.pow_pos (by decide)
  have dy : 0<Y := Nat.pow_pos (by decide)
  have hd : D+(d-D)=d := by unfold d; omega
  have hc : 1+(C+(c-C-1))=c := by unfold c; omega
  have hf : 1+(B+(f-B-1))=f := by unfold f; omega
  have hx : 1+(X-1)=X := by omega
  have hy : 1+(Y-1)=Y := by omega
  change num (rep a b al A bl B cl C dl D)+(d-D)+d*(c-C-1)*X+
    d*c*(f-B-1)*X*Y=d*c*f*(A+1)*X*X*Y
  calc
    _ = D+(d-D)+d*(X-1)+d*X*(C+(c-C-1))+d*X*c*(Y-1)+
      d*X*c*Y*(B+(f-B-1))+d*X*c*Y*f*(X-1)+d*X*c*Y*f*X*A := by
        simp only [rep,num,nine,d,c,f,X,Y,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
        ac_rfl
    _ = d*X+d*X*(C+(c-C-1))+d*X*c*(Y-1)+
      d*X*c*Y*(B+(f-B-1))+d*X*c*Y*f*(X-1)+d*X*c*Y*f*X*A := by
        rw [hd]
        have h : d+d*(X-1)=d*X := by
          calc
            _ = d*(1+(X-1)) := by simp [Nat.mul_add]
            _ = _ := by rw [hx]
        rw [h]
    _ = d*X*c*Y+d*X*c*Y*(B+(f-B-1))+d*X*c*Y*f*(X-1)+d*X*c*Y*f*X*A := by
        have h : d*X+d*X*(C+(c-C-1))=d*X*c := by
          calc
            _ = d*X*(1+(C+(c-C-1))) := by simp [Nat.mul_add]
            _ = _ := by rw [hc]
        have h' : d*X*c+d*X*c*(Y-1)=d*X*c*Y := by
          calc
            _ = d*X*c*(1+(Y-1)) := by simp [Nat.mul_add]
            _ = _ := by rw [hy]
        rw [h,h']
    _ = d*X*c*Y*f*X+d*X*c*Y*f*X*A := by
        have h : d*X*c*Y+d*X*c*Y*(B+(f-B-1))=d*X*c*Y*f := by
          calc
            _ = d*X*c*Y*(1+(B+(f-B-1))) := by simp [Nat.mul_add]
            _ = _ := by rw [hf]
        have h' : d*X*c*Y*f+d*X*c*Y*f*(X-1)=d*X*c*Y*f*X := by
          calc
            _ = d*X*c*Y*f*(1+(X-1)) := by simp [Nat.mul_add]
            _ = _ := by rw [hx]
        rw [h,h']
    _ = d*c*f*(A+1)*X*X*Y := by
        simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
        ac_rfl

def p7 (a t : Nat) := rep a (2*t+2) 4 7269 6 625548 6 845526 4 9627
def w8 (a t : Nat) := rep a (2*t+1) 4 7996 7 5881038 7 8300796 4 5897
def w9 (a t : Nat) := rep a (2*t+1) 5 15982 7 2851077 7 6602682 4 2894
def p5 (a t : Nat) := rep a (2*t+1) 4 5982 7 2861067 7 7601682 4 2895
def X (a : Nat) := 10^a
def Y (t : Nat) := 10^(2*t+1)
def XY (a t : Nat) := X a*Y t
def XXY (a t : Nat) := X a*X a*Y t

theorem p7_bound (a t : Nat) : Bounded (p7 a t) :=
  rep_bound _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem w8_bound (a t : Nat) : Bounded (w8 a t) :=
  rep_bound _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem w9_bound (a t : Nat) : Bounded (w9 a t) :=
  rep_bound _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem p5_bound (a t : Nat) : Bounded (p5 a t) :=
  rep_bound _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
theorem p7_full (a t : Nat) : Full (p7 a t) :=
  rep_full _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem w8_full (a t : Nat) : Full (w8 a t) :=
  rep_full _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem w9_full (a t : Nat) : Full (w9 a t) :=
  rep_full _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem p5_full (a t : Nat) : Full (p5 a t) :=
  rep_full _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem p7_reverse (a t : Nat) : backwards (p7 a t)=num (p7 a t) := by
  unfold p7
  rw [rep_reverse]
  simp only [show paddedReverse 4 9627=7269 by decide +kernel,
    show paddedReverse 6 845526=625548 by decide +kernel,
    show paddedReverse 6 625548=845526 by decide +kernel,
    show paddedReverse 4 7269=9627 by decide +kernel]
theorem p5_reverse (a t : Nat) : backwards (p5 a t)=num (p5 a t) := by
  unfold p5
  rw [rep_reverse]
  simp only [show paddedReverse 4 2895=5982 by decide +kernel,
    show paddedReverse 7 7601682=2861067 by decide +kernel,
    show paddedReverse 7 2861067=7601682 by decide +kernel,
    show paddedReverse 4 5982=2895 by decide +kernel]

private theorem p7_balance (a t : Nat) :
    num (p7 a t)+373+1544730000*X a+37445100000000000*XY a t =
      727000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+2) 4 7269 6 625548 6 845526 4 9627 (by decide) (by decide) (by decide)
  rw [show (10^4-9627 : Nat)=373 by decide,
    show (10^4*(10^6-845526-1) : Nat)=1544730000 by decide,
    show (10^4*10^6*(10^6-625548-1) : Nat)=3744510000000000 by decide,
    show (10^4*10^6*10^6*(7269+1) : Nat)=72700000000000000000 by decide] at he
  change num (p7 a t)+_+_+_=_ at he
  have hy : 10^(2*t+2)=10*Y t := by
    unfold Y
    rw [show 2*t+2=2*t+1+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [hy] at he
  have hxy : 3744510000000000*10^a*(10*Y t)=37445100000000000*XY a t := by
    rw [←show (3744510000000000*10 : Nat)=37445100000000000 by decide]
    unfold XY X
    ac_rfl
  have hxy' : 72700000000000000000*10^a*10^a*(10*Y t)=727000000000000000000*XXY a t := by
    rw [←show (72700000000000000000*10 : Nat)=727000000000000000000 by decide]
    unfold XXY X
    ac_rfl
  rw [hxy,hxy'] at he
  exact he

private theorem w8_balance (a t : Nat) :
    num (w8 a t)+4103+16992030000*X a+411896100000000000*XY a t =
      7997000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+1) 4 7996 7 5881038 7 8300796 4 5897 (by decide) (by decide) (by decide)
  rw [show (10^4-5897 : Nat)=4103 by decide,
    show (10^4*(10^7-8300796-1) : Nat)=16992030000 by decide,
    show (10^4*10^7*(10^7-5881038-1) : Nat)=411896100000000000 by decide,
    show (10^4*10^7*10^7*(7996+1) : Nat)=7997000000000000000000 by decide] at he
  change num (w8 a t)+_+_+_=_ at he
  simpa [XY,XXY,X,Y,Nat.mul_assoc] using he

private theorem w8_rev_balance (a t : Nat) :
    backwards (w8 a t)+3003+16981140000*X a+302996100000000000*XY a t =
      7986000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+1) 4 7985 7 6970038 7 8301885 4 6997 (by decide) (by decide) (by decide)
  rw [show (10^4-6997 : Nat)=3003 by decide,
    show (10^4*(10^7-8301885-1) : Nat)=16981140000 by decide,
    show (10^4*10^7*(10^7-6970038-1) : Nat)=302996100000000000 by decide,
    show (10^4*10^7*10^7*(7985+1) : Nat)=7986000000000000000000 by decide] at he
  unfold w8
  rw [rep_reverse]
  simp only [show paddedReverse 4 5897=7985 by decide +kernel,
    show paddedReverse 7 8300796=6970038 by decide +kernel,
    show paddedReverse 7 5881038=8301885 by decide +kernel,
    show paddedReverse 4 7996=6997 by decide +kernel]
  simpa [XY,XXY,X,Y,Nat.mul_assoc] using he

private theorem w9_balance (a t : Nat) :
    num (w9 a t)+7106+33973170000*X a+714892200000000000*XY a t =
      15983000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+1) 5 15982 7 2851077 7 6602682 4 2894 (by decide) (by decide) (by decide)
  rw [show (10^4-2894 : Nat)=7106 by decide,
    show (10^4*(10^7-6602682-1) : Nat)=33973170000 by decide,
    show (10^4*10^7*(10^7-2851077-1) : Nat)=714892200000000000 by decide,
    show (10^4*10^7*10^7*(15982+1) : Nat)=15983000000000000000000 by decide] at he
  change num (w9 a t)+_+_+_=_ at he
  simpa [XY,XXY,X,Y,Nat.mul_assoc] using he

private theorem w9_rev_balance (a t : Nat) :
    backwards (w9 a t)+71049+229841700000*X a+7137933000000000000*XY a t =
      49830000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+1) 4 4982 7 2862066 7 7701582 5 28951 (by decide) (by decide) (by decide)
  rw [show (10^5-28951 : Nat)=71049 by decide,
    show (10^5*(10^7-7701582-1) : Nat)=229841700000 by decide,
    show (10^5*10^7*(10^7-2862066-1) : Nat)=7137933000000000000 by decide,
    show (10^5*10^7*10^7*(4982+1) : Nat)=49830000000000000000000 by decide] at he
  unfold w9
  rw [rep_reverse]
  simp only [show paddedReverse 4 2894=4982 by decide +kernel,
    show paddedReverse 7 6602682=2862066 by decide +kernel,
    show paddedReverse 7 2851077=7701582 by decide +kernel,
    show paddedReverse 5 15982=28951 by decide +kernel]
  simpa [XY,XXY,X,Y,Nat.mul_assoc] using he

private theorem p5_balance (a t : Nat) :
    num (p5 a t)+7105+23983170000*X a+713893200000000000*XY a t =
      5983000000000000000000*XXY a t := by
  have he:=rep_balance a (2*t+1) 4 5982 7 2861067 7 7601682 4 2895 (by decide) (by decide) (by decide)
  rw [show (10^4-2895 : Nat)=7105 by decide,
    show (10^4*(10^7-7601682-1) : Nat)=23983170000 by decide,
    show (10^4*10^7*(10^7-2861067-1) : Nat)=713893200000000000 by decide,
    show (10^4*10^7*10^7*(5982+1) : Nat)=5983000000000000000000 by decide] at he
  change num (p5 a t)+_+_+_=_ at he
  simpa [XY,XXY,X,Y,Nat.mul_assoc] using he

theorem first (a t : Nat) : 11*num (p7 a t)=num (w8 a t) := by
  have h:=p7_balance a t
  have h':=w8_balance a t
  omega
theorem second (a t : Nat) : step (num (w8 a t))=num (w9 a t) := by
  rw [step,actual_reverse _ (w8_bound a t) (w8_full a t)]
  have h:=w8_balance a t
  have h':=w8_rev_balance a t
  have h9:=w9_balance a t
  omega
theorem next_alias (a t : Nat) : step (num (w9 a t))=11*num (p5 a t) := by
  rw [step,actual_reverse _ (w9_bound a t) (w9_full a t)]
  have h:=w9_balance a t
  have h':=w9_rev_balance a t
  have hp:=p5_balance a t
  omega

def trail (xs : List Block) := (1,0)::xs
theorem trail_num (xs : List Block) : num (trail xs)=10*num xs := by simp [trail,num]
theorem trail_reverse (xs : List Block) (hb : Bounded xs) (hf : Full xs) :
    reverse10 (num (trail xs))=backwards xs := by
  have hbt : Bounded (trail xs) := by exact ⟨by decide,hb⟩
  rw [actual_reverse _ hbt (full_cons 1 0 _ (by decide) hf)]
  simp [trail,backwards,reverse_zero]

theorem p7_trail_step (a t : Nat) : step (10*num (p7 a t))=num (w8 a t) := by
  unfold step
  rw [←trail_num,trail_reverse _ (p7_bound a t) (p7_full a t),p7_reverse,trail_num]
  have h:=first a t
  omega
theorem p5_trail_step (a t : Nat) : step (10*num (p5 a t))=11*num (p5 a t) := by
  unfold step
  rw [←trail_num,trail_reverse _ (p5_bound a t) (p5_full a t),p5_reverse,trail_num]
  omega

theorem p7_trail_safe (a t : Nat) : ¬Palindrome (10*num (p7 a t)) := by
  intro he
  unfold Palindrome at he
  rw [←trail_num,trail_reverse _ (p7_bound a t) (p7_full a t),p7_reverse,trail_num] at he
  have h := (p7_full a t).2.1
  have hp : 0<10^(width (p7 a t)-1) := Nat.pow_pos (by decide)
  omega
theorem p5_trail_safe (a t : Nat) : ¬Palindrome (10*num (p5 a t)) := by
  intro he
  unfold Palindrome at he
  rw [←trail_num,trail_reverse _ (p5_bound a t) (p5_full a t),p5_reverse,trail_num] at he
  have h := (p5_full a t).2.1
  have hp : 0<10^(width (p5 a t)-1) := Nat.pow_pos (by decide)
  omega

theorem w8_safe (a t : Nat) : ¬Palindrome (num (w8 a t)) := by
  intro he
  unfold Palindrome at he
  rw [actual_reverse _ (w8_bound a t) (w8_full a t)] at he
  unfold w8 at he
  rw [rep_reverse] at he
  simp only [show paddedReverse 4 7996=6997 by decide +kernel,
    show paddedReverse 4 5897=7985 by decide +kernel,
    show paddedReverse 7 8300796=6970038 by decide +kernel,
    show paddedReverse 7 5881038=8301885 by decide +kernel,rep,num]
    at he
  omega
theorem w9_safe (a t : Nat) : ¬Palindrome (num (w9 a t)) := by
  intro he
  unfold Palindrome at he
  rw [actual_reverse _ (w9_bound a t) (w9_full a t)] at he
  unfold w9 at he
  rw [rep_reverse] at he
  simp only [show paddedReverse 4 2894=4982 by decide +kernel,
    show paddedReverse 7 6602682=2862066 by decide +kernel,
    show paddedReverse 7 2851077=7701582 by decide +kernel,
    show paddedReverse 5 15982=28951 by decide +kernel,rep,num]
    at he
  omega

theorem safe_pal_role (a t : Nat) :
    step (10*num (p7 a t))=num (w8 a t) ∧
    step (num (w8 a t))=num (w9 a t) ∧
    step (num (w9 a t))=step (10*num (p5 a t)) ∧
    ¬Palindrome (10*num (p7 a t)) ∧ ¬Palindrome (num (w8 a t)) ∧
    ¬Palindrome (num (w9 a t)) ∧ ¬Palindrome (10*num (p5 a t)) := by
  exact ⟨p7_trail_step a t,second a t,(next_alias a t).trans (p5_trail_step a t).symm,
    p7_trail_safe a t,w8_safe a t,w9_safe a t,p5_trail_safe a t⟩

theorem role_widths (a t : Nat) :
    Full (trail (p7 a t)) ∧ Full (w8 a t) ∧ Full (w9 a t) ∧ Full (trail (p5 a t)) ∧
    width (trail (p7 a t))=width (w8 a t) ∧
    width (w9 a t)=width (w8 a t)+1 ∧
    width (trail (p5 a t))=width (w9 a t) := by
  refine ⟨full_cons 1 0 _ (by decide) (p7_full a t),w8_full a t,w9_full a t,
    full_cons 1 0 _ (by decide) (p5_full a t),?_,?_,?_⟩ <;>
    simp [trail,p7,p5,w8,w9,rep,width] <;> omega

#print axioms role_widths
#print axioms safe_pal_role
#print axioms next_alias
end Fusion196.DerivativePalRole
