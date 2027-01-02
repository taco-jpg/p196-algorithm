import CompressedRankBridge

namespace AlignedPulseRank
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

def R (r : Nat) := 10^r
def g (r : Nat) := r*(r+1)
def X (r : Nat) := 10^(g r)
def Z (r : Nat) := 10^(g r-r)
def H (r : Nat) := 100*R r*R r
def pad (r : Nat) := 10^(g r-(2*r+2))
def d (r : Nat) := 2*r+2

def geo (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+x*x*geo x n

theorem geo_snoc (x n : Nat) : geo x (n+1)=geo x n+x^(2*n) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,ih]
    rw [Nat.mul_add]
    have he:x*x*x^(2*n)=x^(2*(n+1)):=by
      rw [show 2*(n+1)=2*n+2 by omega,Nat.pow_add]
      rw [show x^2=x*x by simp [Nat.pow_succ]]
      ac_rfl
    rw [he]
    rw [←Nat.add_assoc]
    change geo x (n+1)+x^(2*(n+1)) = _
    rw [ih]

theorem scale_append (a b : List Block) : scale (a++b)=scale a*scale b := by
  induction a with
  | nil => simp [scale]
  | cons x xs ih => rcases x with ⟨p,c⟩; simp [scale,ih,Nat.mul_assoc]

theorem num_append (a b : List Block) : num (a++b)=num a+scale a*num b := by
  induction a with
  | nil => simp [num,scale]
  | cons x xs ih =>
    rcases x with ⟨p,c⟩
    simp [num,scale,ih,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]

theorem back_append (a b : List Block) : backwards (a++b)=backwards b+scale b*backwards a := by
  induction a with
  | nil => simp [backwards]
  | cons x xs ih =>
    rcases x with ⟨p,c⟩
    simp only [List.cons_append,backwards,ih,scale_append,Nat.mul_add,Nat.mul_assoc]
    ac_rfl

theorem bounded_append (a b : List Block) (ha : Bounded a) (hb : Bounded b) : Bounded (a++b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => rcases x with ⟨p,c⟩; exact ⟨ha.1,ih ha.2⟩

theorem full_append (a b : List Block) (ha : Bounded a) (hb : Full b) : Full (a++b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => rcases x with ⟨p,c⟩; exact full_cons p c _ ha.1 (ih ha.2)

def pairWord (r a b : Nat) : List Block := [(g r,X r-a),(g r,b-1)]
def pairs (r a b : Nat) : Nat → List Block
  | 0 => []
  | n+1 => pairWord r a b ++ pairs r a b n

def word (r a b : Nat) : List Block :=
  [(g r-r,22)] ++ (pairs r a b 11 ++ [(g r+r,X r*R r-a),(3,131)])

def O (r : Nat) := Z r*geo (X r) 12
def E (r : Nat) := Z r*X r*geo (X r) 11
def Tbig (r : Nat) := X r^24

theorem X_pos (r : Nat) : 0<X r:=Nat.pow_pos (by decide)
theorem R_pos (r : Nat) : 0<R r:=Nat.pow_pos (by decide)
theorem Z_pos (r : Nat) : 0<Z r:=Nat.pow_pos (by decide)
theorem R_ge (r : Nat) (hr:4≤r) : 10000≤R r:=Nat.pow_le_pow_right (by decide : 0<10) hr
theorem ge_g (r : Nat) (hr:4≤r) : 2*r+2≤g r := by
  unfold g
  have hm:=Nat.mul_le_mul_left r (show 3≤r+1 by omega)
  omega

theorem X_eq (r : Nat) (hr:4≤r) : X r=R r*Z r:=by
  unfold X R Z
  rw [←Nat.pow_add]
  congr 1
  have h:=ge_g r hr
  omega

theorem pow_d (r : Nat) : 10^(d r)=H r:=by
  unfold d H R
  rw [show 2*r+2=r+r+2 by omega,Nat.pow_add,Nat.pow_add,show (10^2:Nat)=100 by decide]
  ac_rfl

theorem X_pad (r : Nat) (hr:4≤r) : X r=H r*pad r:=by
  unfold X pad
  rw [←pow_d,←Nat.pow_add]
  congr 1
  unfold d
  have h:=ge_g r hr
  omega

theorem Z_pad (r : Nat) (hr:4≤r) : Z r=100*R r*pad r:=by
  unfold Z R pad
  rw [←show (10^2:Nat)=100 from rfl,←Nat.pow_add,←Nat.pow_add]
  congr 1
  have h:=ge_g r hr
  omega

theorem X_high (r : Nat) : 10^(g r+r)=X r*R r:=by simp [X,R,Nat.pow_add]

theorem pair_scale (r a b : Nat) : scale (pairWord r a b)=X r*X r:=by simp [pairWord,scale,X]
theorem pair_num (r a b : Nat) (ha:a<X r) (hb:0<b) : num (pairWord r a b)+a=X r*b:=by
  unfold pairWord
  simp only [num,Nat.mul_zero,Nat.add_zero]
  change X r-a+X r*(b-1)+a=X r*b
  have he:=congrArg (fun n:Nat=>X r*n) (Nat.sub_add_cancel (show 1≤b by omega))
  change X r*(b-1+1)=X r*b at he
  rw [Nat.mul_add,Nat.mul_one] at he
  omega

theorem pairs_scale (r a b n : Nat) : scale (pairs r a b n)=X r^(2*n):=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,scale_append,pair_scale,ih,show 2*(n+1)=2*n+2 by omega,Nat.pow_add]
    rw [show (X r)^2=X r*X r by simp [Nat.pow_succ]]
    ac_rfl

theorem pairs_num (r a b n : Nat) : num (pairs r a b n)=num (pairWord r a b)*geo (X r) n:=by
  induction n with
  | zero => simp [pairs,num,geo]
  | succ n ih =>
    rw [pairs,num_append,pair_scale,ih,geo,Nat.mul_add,Nat.mul_one]
    ac_rfl

theorem pairs_back (r a b n : Nat) : backwards (pairs r a b n)=backwards (pairWord r a b)*geo (X r) n:=by
  induction n with
  | zero => simp [pairs,backwards,geo]
  | succ n ih =>
    rw [pairs,back_append,pairs_scale,ih,geo_snoc,Nat.mul_add]
    ac_rfl

theorem pair_bounded (r a b : Nat) (ha0:0<a) (ha:a<X r) (hb:0<b) (hb2:b<X r) : Bounded (pairWord r a b):=by
  simp only [pairWord,Bounded]
  change X r-a<X r ∧ b-1<X r ∧ True
  exact ⟨by omega,by omega,trivial⟩

theorem pairs_bounded (r a b n : Nat) (ha0:0<a) (ha:a<X r) (hb:0<b) (hb2:b<X r) : Bounded (pairs r a b n):=by
  induction n with
  | zero => trivial
  | succ n ih => exact bounded_append _ _ (pair_bounded r a b ha0 ha hb hb2) ih

theorem word_bounded (r a b : Nat) (hr:4≤r) (ha0:0<a) (ha:a<X r) (hb:0<b) (hb2:b<X r) : Bounded (word r a b):=by
  have hZ:22<Z r:=by
    unfold Z
    have hh:=ge_g r hr
    exact Nat.lt_of_lt_of_le (by decide:22<10^2) (Nat.pow_le_pow_right (by decide:0<10) (show 2≤g r-r by omega))
  have hXR:X r≤X r*R r:=by simpa using Nat.mul_le_mul_left (X r) (show 1≤R r by have := R_pos r;omega)
  have hlast:Bounded [(g r+r,X r*R r-a),(3,131)] := by
    simp only [Bounded,X_high]
    exact ⟨by omega,by decide,trivial⟩
  have hlo:Bounded [(g r-r,22)] := ⟨hZ,trivial⟩
  exact bounded_append _ _ hlo (bounded_append _ _ (pairs_bounded r a b 11 ha0 ha hb hb2) hlast)

theorem word_full (r a b : Nat) (hr:4≤r) (ha0:0<a) (ha:a<X r) (hb:0<b) (hb2:b<X r) : Full (word r a b):=by
  have hZ:22<Z r:=by
    unfold Z
    have hh:=ge_g r hr
    exact Nat.lt_of_lt_of_le (by decide:22<10^2) (Nat.pow_le_pow_right (by decide:0<10) (show 2≤g r-r by omega))
  have hXR:X r≤X r*R r:=by simpa using Nat.mul_le_mul_left (X r) (show 1≤R r by have := R_pos r;omega)
  have hlast:Full [(g r+r,X r*R r-a),(3,131)] := by
    have hlow:X r*R r-a<10^(g r+r):=by rw [X_high];omega
    exact full_cons (g r+r) (X r*R r-a) [(3,131)] hlow (full_single 3 131 (by decide) (by decide) (by decide))
  have hlo:Bounded [(g r-r,22)] := ⟨hZ,trivial⟩
  exact full_append _ _ hlo (full_append _ _ (pairs_bounded r a b 11 ha0 ha hb hb2) hlast)

theorem width_append (a b : List Block) : width (a++b)=width a+width b:=by
  induction a with
  | nil => simp [width]
  | cons x xs ih => rcases x with ⟨m,c⟩;simp [width,ih,Nat.add_assoc]

theorem pairs_width (r a b n : Nat) : width (pairs r a b n)=2*g r*n:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs,width_append,ih]
    simp only [pairWord,width,Nat.add_zero,Nat.mul_succ,Nat.mul_comm 2]
    omega

theorem word_width (r a b : Nat) (hr:4≤r) : width (word r a b)=24*g r+3:=by
  unfold word
  rw [width_append,width_append,pairs_width]
  simp only [width,Nat.add_zero]
  have hh:=ge_g r hr
  omega

private theorem num_alg (z p x22 y w a b X T : Nat)
    (hp:y+a=X*b) (hl:z*x22*(w+a)=132*T) :
    22+z*(y*p+x22*w)+a*(z*(p+x22))=132*T+22+b*(z*X*p) := by
  calc
    _ =22+z*p*(y+a)+z*x22*(w+a):=by simp only [Nat.mul_add,Nat.add_mul];ac_rfl
    _ =_ :=by rw [hp,hl];ac_rfl

theorem num_balance (r a b : Nat) (hr:4≤r) (ha:a<X r) (hb:0<b) :
    num (word r a b)+a*O r=132*Tbig r+22+b*E r := by
  have hXR:X r≤X r*R r:=by simpa using Nat.mul_le_mul_left (X r) (show 1≤R r by have := R_pos r;omega)
  have hlast:num [(g r+r,X r*R r-a),(3,131)]+a=132*(X r*R r):=by
    simp only [num,Nat.mul_zero,Nat.add_zero,X_high]
    omega
  have hp:=pair_num r a b ha hb
  have hscale:Z r*X r^22*(X r*R r)=Tbig r:=by
    calc
      _ = X r^22*X r*(R r*Z r) := by ac_rfl
      _ = X r^22*X r*X r := by rw [←X_eq r hr]
      _ = Tbig r := by unfold Tbig; rw [show 24=22+1+1 by decide,Nat.pow_add,Nat.pow_add,Nat.pow_one]
  have hl3:Z r*X r^22*(132*(X r*R r))=132*Tbig r:=by
    rw [←hscale]
    ac_rfl
  have hnum:num [(g r-r,22)]=22:=by simp [num]
  have hsc:scale [(g r-r,22)]=Z r:=by simp [scale,Z]
  have hnumw:num (word r a b)=22+Z r*(num (pairWord r a b)*geo (X r) 11+X r^22*num [(g r+r,X r*R r-a),(3,131)]) :=by
    simp only [word,num_append,hnum,hsc,pairs_num,pairs_scale]
  have hgeo:geo (X r) 12=geo (X r) 11+X r^22:=geo_snoc (X r) 11
  rw [hnumw]
  unfold O E
  rw [hgeo]
  exact num_alg _ _ _ _ _ _ _ _ _ hp (by rw [hlast,hl3])

-- Reverse a single packet in a padded 2r+2 digit cap.
def K (r : Nat) := 11*R r*R r+22*R r+121
def aneg (r : Nat) := 22*R r+231
def apos (r : Nat) := 220*R r+231

theorem K_bound (r : Nat) (hr:4≤r) : 0<K r ∧ K r<H r:=by
  have hR:=R_ge r hr
  have hmul:100*R r≤R r*R r:=Nat.mul_le_mul_right (R r) (show 100≤R r by omega)
  unfold K H
  simp only [Nat.mul_assoc] at ⊢
  omega

theorem a_bounds (r : Nat) (hr:4≤r) : (0<aneg r ∧ aneg r<H r) ∧ (0<apos r ∧ apos r<H r):=by
  have hR:=R_ge r hr
  have hmul:100*R r≤R r*R r:=Nat.mul_le_mul_right (R r) (show 100≤R r by omega)
  unfold aneg apos H
  simp only [Nat.mul_assoc] at ⊢
  omega

theorem H_le_X (r : Nat) (hr:4≤r) : H r≤X r:=by
  rw [←pow_d]
  unfold d X
  exact Nat.pow_le_pow_right (by decide) (ge_g r hr)

theorem revK (r : Nat) (hr:4≤r) :
    10*paddedReverse (d r) (K r-1)=21*R r*R r+220*R r+110:=by
  have hR:=R_ge r hr
  have hK:K r-1=120+R r*(22+R r*11):=by unfold K; rw [Nat.mul_add]; simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]; omega
  rw [hK]
  unfold d
  rw [show 2*r+2=r+(r+2) by omega]
  have hr1:120<10^r:=by unfold R at hR;omega
  have hr2:22+R r*11<10^(r+2):=by rw [Nat.pow_add];change 22+R r*11<R r*100;omega
  change 10*paddedReverse (r+(r+2)) (120+10^r*(22+R r*11)) = _
  rw [reverse_blocks r (r+2) 120 (22+R r*11) hr1 hr2]
  have hh:22<10^r:=by unfold R at hR;omega
  change 10*(paddedReverse (r+2) (22+10^r*11)+10^(r+2)*paddedReverse r 120)=_
  rw [reverse_blocks r 2 22 11 hh (by decide)]
  have h120:=reverse_high_zeros 3 (r-3) 120 (by decide)
  have h22:=reverse_high_zeros 2 (r-2) 22 (by decide)
  rw [show 3+(r-3)=r by omega,show paddedReverse 3 120=21 by decide +kernel] at h120
  rw [show 2+(r-2)=r by omega,show paddedReverse 2 22=22 by decide +kernel] at h22
  rw [h120,h22,show paddedReverse 2 11=11 by decide +kernel,Nat.pow_add]
  have e3:R r=1000*10^(r-3):=by unfold R;rw [←show 10^3=1000 by decide,←Nat.pow_add,show 3+(r-3)=r by omega]
  have e2:R r=100*10^(r-2):=by unfold R;rw [←show 10^2=100 by decide,←Nat.pow_add,show 2+(r-2)=r by omega]
  change 10*(11+100*(10^(r-2)*22)+R r*100*(10^(r-3)*21))=21*R r*R r+220*R r+110
  rw [Nat.mul_comm (10^(r-2)) 22,Nat.mul_comm (10^(r-3)) 21]
  rw [show 100*(22*10^(r-2))=22*R r by rw [e2];ac_rfl]
  rw [show 10*(11+22*R r+R r*100*(21*10^(r-3)))=110+220*R r+R r*21*(1000*10^(r-3)) by
    simp only [Nat.mul_add]
    have h1:10*(22*R r)=220*R r:=by rw [←Nat.mul_assoc]
    have h2:10*(R r*100*(21*10^(r-3)))=R r*21*(1000*10^(r-3)):=by
      calc
        _ = (10*100)*(R r*21*10^(r-3)):=by ac_rfl
        _ = _ :=by rw [show 10*100=1000 by decide];ac_rfl
    rw [h1,h2]]
  rw [←e3]
  ac_rfl

theorem pad_rev (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) :
    paddedReverse (g r) (a-1)=pad r*paddedReverse (d r) (a-1):=by
  have hlt:a-1<10^(d r):=by rw [pow_d];omega
  have hh:=reverse_high_zeros (d r) (g r-d r) (a-1) hlt
  rw [show d r+(g r-d r)=g r by unfold d;have :=ge_g r hr;omega] at hh
  simpa [pad,d,Nat.mul_comm] using hh

theorem pad_rev_high (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) :
    paddedReverse (g r+r) (a-1)=R r*pad r*paddedReverse (d r) (a-1):=by
  have hlt:a-1<10^(d r):=by rw [pow_d];omega
  have hh:=reverse_high_zeros (d r) (g r+r-d r) (a-1) hlt
  rw [show d r+(g r+r-d r)=g r+r by unfold d;have :=ge_g r hr;omega] at hh
  have he:10^(g r+r-d r)=R r*pad r:=by
    unfold R pad d
    rw [←Nat.pow_add]
    congr 1
    have :=ge_g r hr
    omega
  rw [he] at hh
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

theorem rev_neg (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) :
    paddedReverse (g r) (X r-a)+pad r*paddedReverse (d r) (a-1)=X r-1:=by
  have hAx:a<X r:=Nat.lt_of_lt_of_le haH (H_le_X r hr)
  have hh:=reverse_complement (g r) (a-1) (show a-1<10^(g r) by unfold X at hAx;omega)
  rw [pad_rev r a hr ha haH] at hh
  change paddedReverse (g r) (X r-1-(a-1))+pad r*paddedReverse (d r) (a-1)+1=X r at hh
  rw [show X r-1-(a-1)=X r-a by omega] at hh
  omega

theorem rev_neg_high (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) :
    paddedReverse (g r+r) (X r*R r-a)+R r*pad r*paddedReverse (d r) (a-1)=X r*R r-1:=by
  have hXR:X r≤X r*R r:=by simpa using Nat.mul_le_mul_left (X r) (show 1≤R r by have :=R_pos r;omega)
  have hAx:a<X r:=Nat.lt_of_lt_of_le haH (H_le_X r hr)
  have hh:=reverse_complement (g r+r) (a-1) (show a-1<10^(g r+r) by rw [X_high];omega)
  rw [pad_rev_high r a hr ha haH,X_high] at hh
  rw [show X r*R r-1-(a-1)=X r*R r-a by omega] at hh
  omega

def abar (r a : Nat) := X r-pad r*paddedReverse (d r) (a-1)

theorem vp_bound (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) : pad r*paddedReverse (d r) (a-1)<X r:=by
  have h:=rev_neg r a hr ha haH
  have hp:=X_pos r
  omega

theorem pair_back_balance (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r) :
    backwards (pairWord r a b)+abar r b=X r*abar r a:=by
  have hneg:=rev_neg r a hr ha haH
  have hva:=vp_bound r a hr ha haH
  have hvb:=vp_bound r b hr hb hbH
  have he:paddedReverse (g r) (X r-a)+1=abar r a:=by unfold abar;omega
  have hm:=congrArg (fun z:Nat=>X r*z) he
  change X r*(paddedReverse (g r) (X r-a)+1)=X r*abar r a at hm
  rw [Nat.mul_add,Nat.mul_one] at hm
  simp only [pairWord,backwards,scale,Nat.zero_add,Nat.mul_one,Nat.one_mul]
  rw [pad_rev r b hr hb hbH]
  change pad r*paddedReverse (d r) (b-1)+X r*paddedReverse (g r) (X r-a)+abar r b=X r*abar r a
  have hc:pad r*paddedReverse (d r) (b-1)+abar r b=X r:=by unfold abar;omega
  omega

theorem last_back_balance (r a : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) :
    backwards [(g r+r,X r*R r-a),(3,131)]+869=1000*R r*abar r a:=by
  have h:=rev_neg_high r a hr ha haH
  have hv:=vp_bound r a hr ha haH
  have he:paddedReverse (g r+r) (X r*R r-a)+1=R r*abar r a:=by
    have hpos:0<X r*R r:=Nat.mul_pos (X_pos r) (R_pos r)
    calc
      _ = X r*R r-R r*pad r*paddedReverse (d r) (a-1):=by omega
      _ = R r*(X r-pad r*paddedReverse (d r) (a-1)):=by
        rw [Nat.mul_sub_left_distrib]
        ac_rfl
      _ = _ := rfl
  have hm:=congrArg (fun z:Nat=>1000*z) he
  change 1000*(paddedReverse (g r+r) (X r*R r-a)+1)=1000*(R r*abar r a) at hm
  rw [Nat.mul_add,Nat.mul_one] at hm
  simp only [backwards,scale,Nat.zero_add,Nat.mul_one,Nat.one_mul,show paddedReverse 3 131=131 by decide +kernel]
  change 131+1000*paddedReverse (g r+r) (X r*R r-a)+869=1000*R r*abar r a
  rw [Nat.mul_assoc]
  omega

theorem rev_low (r : Nat) (hr:4≤r) : paddedReverse (g r-r) 22=22*R r*pad r:=by
  have hh:=reverse_high_zeros 2 (g r-r-2) 22 (by decide)
  rw [show 2+(g r-r-2)=g r-r by have :=ge_g r hr;omega,show paddedReverse 2 22=22 by decide +kernel] at hh
  have he:10^(g r-r-2)=R r*pad r:=by
    unfold R pad
    rw [←Nat.pow_add]
    congr 1
    have :=ge_g r hr
    omega
  rw [he] at hh
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh

private theorem back_alg (X R P G L a b T : Nat)
    (hp:P+b=X*a) (hl:L+869=1000*R*a) :
    L+1000*X*R*(P*G)+220*T+869+1000*R*b*X*G =
    220*T+1000*R*a*(1+X*X*G) := by
  calc
    _ =220*T+(L+869)+1000*X*R*G*(P+b):=by simp only [Nat.mul_add];ac_rfl
    _ =_ :=by rw [hp,hl];simp only [Nat.mul_add,Nat.mul_one];ac_rfl

theorem back_balance (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r) :
    backwards (word r a b)+869+1000*R r*abar r b*X r*geo (X r) 11 =
    220*Tbig r+1000*R r*abar r a*geo (X r) 12 :=by
  have hp:=pair_back_balance r a b hr ha haH hb hbH
  have hp2:=congrArg (fun z:Nat=>1000*X r*R r*geo (X r) 11*z) hp
  change 1000*X r*R r*geo (X r) 11*(backwards (pairWord r a b)+abar r b)=1000*X r*R r*geo (X r) 11*(X r*abar r a) at hp2
  have hl:=last_back_balance r a hr ha haH
  have hsl:scale [(g r+r,X r*R r-a),(3,131)]=1000*X r*R r:=by
    simp only [scale,X_high,Nat.mul_one]
    change X r*R r*1000=1000*X r*R r
    ac_rfl
  have hrl:backwards [(g r-r,22)]=22*R r*pad r:=by simpa [backwards,scale] using rev_low r hr
  have hlast: X r^22*(1000*X r*R r)*(22*R r*pad r)=220*Tbig r:=by
    have he:X r=100*R r*R r*pad r:=by rw [X_pad r hr];rfl
    calc
      _ = 220*(100*R r*R r*pad r)*X r^23 :=by
        rw [show 23=22+1 by decide,Nat.pow_add,Nat.pow_one]
        calc
          _ = (1000*22)*(X r^22*X r*R r*R r*pad r) := by ac_rfl
          _ = (220*100)*(X r^22*X r*R r*R r*pad r) := by rw [show 1000*22=220*100 by decide]
          _ = _ := by ac_rfl
      _ = 220*X r*X r^23:=by rw [←he]
      _ = _ :=by unfold Tbig;rw [show 24=1+23 by decide,Nat.pow_add,Nat.pow_one];ac_rfl
  rw [word,back_append,back_append,pairs_back]
  -- scale of the full suffix in the first low-block reversal
  rw [scale_append,pairs_scale,hsl,hrl]
  have hpairscale:X r^(2*11)=X r^22:=rfl
  rw [hpairscale,hlast]
  have hgeo:geo (X r) 12=1+X r*X r*geo (X r) 11:=rfl
  rw [hgeo]
  exact back_alg _ _ _ _ _ _ _ _ hp hl

theorem rev_aneg (r : Nat) (hr:4≤r) :
    10*paddedReverse (d r) (aneg r-1)=32*R r*R r+220*R r:=by
  have hR:=R_ge r hr
  have hn:aneg r-1=230+10^r*22:=by unfold aneg R;omega
  rw [hn]
  unfold d
  rw [show 2*r+2=r+(r+2) by omega]
  have hp:230<10^r:=by unfold R at hR;omega
  have hq:22<10^(r+2):=by rw [Nat.pow_add];change 22<R r*100;omega
  rw [reverse_blocks r (r+2) 230 22 hp hq]
  have h230:=reverse_high_zeros 3 (r-3) 230 (by decide)
  have h22:=reverse_high_zeros 2 r 22 (by decide)
  rw [show 3+(r-3)=r by omega,show paddedReverse 3 230=32 by decide +kernel] at h230
  rw [show 2+r=r+2 by omega,show paddedReverse 2 22=22 by decide +kernel] at h22
  rw [h230,h22,Nat.pow_add]
  have e3:R r=1000*10^(r-3):=by unfold R;rw [←show 10^3=1000 by decide,←Nat.pow_add,show 3+(r-3)=r by omega]
  change 10*(R r*22+R r*100*(10^(r-3)*32))=32*R r*R r+220*R r
  rw [Nat.mul_add]
  have h1:10*(R r*22)=220*R r:=by
    calc
      _ = (10*22)*R r := by ac_rfl
      _ = _ := rfl
  have h2:10*(R r*100*(10^(r-3)*32))=32*R r*R r:=by
    -- retain a single factor R by treating the scale explicitly
    have hh:10*(R r*100*(10^(r-3)*32))=32*R r*(1000*10^(r-3)):=by
      calc _=(10*100)*(R r*32*10^(r-3)):=by ac_rfl
           _=_:=by rw [show 10*100=1000 by decide];ac_rfl
    rw [←e3] at hh
    exact hh
  rw [h1,h2]
  ac_rfl

theorem rev_apos (r : Nat) (hr:4≤r) :
    10*paddedReverse (d r) (apos r-1)=32*R r*R r+22*R r:=by
  have hR:=R_ge r hr
  have hn:apos r-1=230+10^r*220:=by unfold apos R;omega
  rw [hn]
  unfold d
  rw [show 2*r+2=r+(r+2) by omega]
  have hp:230<10^r:=by unfold R at hR;omega
  have hq:220<10^(r+2):=by rw [Nat.pow_add];change 220<R r*100;omega
  rw [reverse_blocks r (r+2) 230 220 hp hq]
  have h230:=reverse_high_zeros 3 (r-3) 230 (by decide)
  have h220:=reverse_high_zeros 3 (r-1) 220 (by decide)
  rw [show 3+(r-3)=r by omega,show paddedReverse 3 230=32 by decide +kernel] at h230
  rw [show 3+(r-1)=r+2 by omega,show paddedReverse 3 220=22 by decide +kernel] at h220
  rw [h230,h220,Nat.pow_add]
  have e3:R r=1000*10^(r-3):=by unfold R;rw [←show 10^3=1000 by decide,←Nat.pow_add,show 3+(r-3)=r by omega]
  have e1:R r=10*10^(r-1):=by unfold R;rw [←show 10^1=10 by decide,←Nat.pow_add,show 1+(r-1)=r by omega]
  change 10*(10^(r-1)*22+R r*100*(10^(r-3)*32))=32*R r*R r+22*R r
  rw [Nat.mul_add]
  have h1:10*(10^(r-1)*22)=22*R r:=by rw [e1];ac_rfl
  have h2:10*(R r*100*(10^(r-3)*32))=32*R r*R r:=by
    calc _=(10*100)*(R r*32*10^(r-3)):=by ac_rfl
         _=32*R r*(1000*10^(r-3)):=by rw [show 10*100=1000 by decide];ac_rfl
         _=_:=by rw [←e3]
  rw [h1,h2]
  ac_rfl

def sameCap (r : Nat) :=32*R r*R r+242*R r+231

def gain (r : Nat) :=10*H r-sameCap r

theorem same_K (r : Nat) (hr:4≤r) : K r+10*paddedReverse (d r) (K r-1)=sameCap r:=by
  rw [revK r hr]
  unfold K sameCap
  simp only [Nat.mul_assoc]
  omega

theorem same_a (r : Nat) (hr:4≤r) : aneg r+10*paddedReverse (d r) (aneg r-1)=sameCap r:=by
  rw [rev_aneg r hr]
  unfold aneg sameCap
  omega

theorem same_b (r : Nat) (hr:4≤r) : apos r+10*paddedReverse (d r) (apos r-1)=sameCap r:=by
  rw [rev_apos r hr]
  unfold apos sameCap
  omega

theorem gain_balance (r a : Nat) (hr:4≤r) (_ha:0<a) (_haH:a<H r)
    (hsame:a+10*paddedReverse (d r) (a-1)=sameCap r) :
    1000*R r*abar r a=Z r*(gain r+a):=by
  have hV:paddedReverse (d r) (a-1)<H r:=by
    rw [←pow_d]
    -- padded reversal is always below its declared width
    exact paddedReverse_lt _ _
  have hs:sameCap r≤10*H r:=by
    have hR:=R_ge r hr
    have hm:100*R r≤R r*R r:=Nat.mul_le_mul_right _ (show 100≤R r by omega)
    unfold sameCap H
    simp only [Nat.mul_assoc]
    omega
  have hG:gain r+a=10*(H r-paddedReverse (d r) (a-1)):=by unfold gain;omega
  have hA:abar r a=pad r*(H r-paddedReverse (d r) (a-1)):=by
    unfold abar
    rw [X_pad r hr,Nat.mul_sub_left_distrib]
    ac_rfl
  rw [hA,hG,Z_pad r hr]
  calc _=(1000*R r*pad r)*(H r-paddedReverse (d r) (a-1)):=by ac_rfl
       _=(100*10)*(R r*pad r)*(H r-paddedReverse (d r) (a-1)):=by rw [show 100*10=1000 by decide];ac_rfl
       _=_:=by ac_rfl

private theorem step_alg (n v a b G O E T : Nat)
    (hn:n+a*O=132*T+22+b*E)
    (hv:v+869+(G+b)*E=220*T+(G+a)*O) :
    n+v+847+G*E=352*T+G*O:=by
  simp only [Nat.add_mul] at hv
  omega

theorem step_balance (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r)
    (hsa:a+10*paddedReverse (d r) (a-1)=sameCap r)
    (hsb:b+10*paddedReverse (d r) (b-1)=sameCap r) :
    step (num (word r a b))+847+gain r*E r=352*Tbig r+gain r*O r:=by
  have haX:=Nat.lt_of_lt_of_le haH (H_le_X r hr)
  have hbX:=Nat.lt_of_lt_of_le hbH (H_le_X r hr)
  have hn:=num_balance r a b hr haX hb
  have hv:=back_balance r a b hr ha haH hb hbH
  have hA:=gain_balance r a hr ha haH hsa
  have hB:=gain_balance r b hr hb hbH hsb
  rw [hA,hB] at hv
  have hE:Z r*(gain r+b)*X r*geo (X r) 11=(gain r+b)*E r:=by
    rw [Nat.mul_comm (Z r) (gain r+b),Nat.mul_assoc (gain r+b) (Z r) (X r),Nat.mul_assoc (gain r+b)]
    rfl
  have hO:Z r*(gain r+a)*geo (X r) 12=(gain r+a)*O r:=by
    rw [Nat.mul_comm (Z r) (gain r+a),Nat.mul_assoc]
    rfl
  rw [hE,hO] at hv
  have hF:=word_full r a b hr ha haX hb hbX
  have hBd:=word_bounded r a b hr ha haX hb hbX
  have hrev:=actual_reverse (word r a b) hBd hF
  have he:step (num (word r a b))=num (word r a b)+backwards (word r a b):=by
    unfold step
    rw [hrev]
  rw [he]
  exact step_alg _ _ _ _ _ _ _ _ hn hv

def Y (r : Nat) := num (word r (K r) (K r))
def Yalias (r : Nat) := num (word r (aneg r) (apos r))

theorem common_next (r : Nat) (hr:4≤r) : step (Y r)=step (Yalias r):=by
  have hk:=K_bound r hr
  have ha:=a_bounds r hr
  have h1:=step_balance r (K r) (K r) hr hk.1 hk.2 hk.1 hk.2 (same_K r hr) (same_K r hr)
  have h2:=step_balance r (aneg r) (apos r) hr ha.1.1 ha.1.2 ha.2.1 ha.2.2 (same_a r hr) (same_b r hr)
  exact Nat.add_right_cancel (Nat.add_right_cancel (h1.trans h2.symm))

private theorem Z_dvd1000 (r : Nat) (hr:4≤r) : 1000 ∣ Z r:=by
  unfold Z
  have hh:=ge_g r hr
  refine ⟨10^(g r-r-3),?_⟩
  rw [←show 10^3=1000 by decide,←Nat.pow_add]
  congr 1
  omega
private theorem T_dvd1000 (r : Nat) (hr:4≤r) : 1000 ∣ Tbig r:=by
  have hZ:=Z_dvd1000 r hr
  obtain ⟨k,hk⟩:=hZ
  have hX:=X_eq r hr
  rw [hk] at hX
  refine ⟨R r*k*X r^23,?_⟩
  unfold Tbig
  rw [show 24=1+23 by decide,Nat.pow_add,Nat.pow_one,hX]
  ac_rfl
private theorem dvd_mul_const (d a b : Nat) (h:d∣b) : d∣a*b:=by
  obtain ⟨k,hk⟩:=h
  refine ⟨a*k,?_⟩
  rw [hk]
  ac_rfl
private theorem dvd_mul_after (d a b : Nat) (h:d∣a) : d∣a*b:=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k*b,?_⟩
  rw [hk,Nat.mul_assoc]
private theorem O_dvd1000 (r : Nat) (hr:4≤r) : 1000 ∣ O r:=
  dvd_mul_after 1000 (Z r) (geo (X r) 12) (Z_dvd1000 r hr)
private theorem E_dvd1000 (r : Nat) (hr:4≤r) : 1000 ∣ E r:=
  dvd_mul_after 1000 (Z r*X r) (geo (X r) 11) (dvd_mul_after 1000 (Z r) (X r) (Z_dvd1000 r hr))
private theorem dvd10_of_dvd1000 (n : Nat) (h:1000∣n) : 10∣n:=Nat.dvd_trans (by decide : 10∣1000) h
private theorem dvd1000_four (a b c d : Nat) : 10∣1000*a*b*c*d:=by
  refine ⟨100*a*b*c*d,?_⟩
  rw [show 1000=10*100 by decide]
  ac_rfl
private theorem dvd1000_three (a b c : Nat) : 10∣1000*a*b*c:=by
  refine ⟨100*a*b*c,?_⟩
  rw [show 1000=10*100 by decide]
  ac_rfl
private theorem unit_num_alg (n a b O E T : Nat) (h:n+a*O=132*T+22+b*E)
    (ho:10∣O) (he:10∣E) (ht:10∣T) : n%10=2:=by
  have hao:10∣a*O:=dvd_mul_const _ _ _ ho
  have hbe:10∣b*E:=dvd_mul_const _ _ _ he
  have htt:10∣132*T:=dvd_mul_const _ _ _ ht
  have hmod:=congrArg (fun x:Nat=>x%10) h
  change (n+a*O)%10=(132*T+22+b*E)%10 at hmod
  rw [Nat.add_mod,Nat.add_mod (132*T+22),Nat.add_mod (132*T),Nat.mod_eq_zero_of_dvd hao,Nat.mod_eq_zero_of_dvd hbe,Nat.mod_eq_zero_of_dvd htt] at hmod
  simpa using hmod

theorem num_units (r a b : Nat) (hr:4≤r) (ha:a<X r) (hb:0<b) : num (word r a b)%10=2:=
  unit_num_alg _ _ _ _ _ _ (num_balance r a b hr ha hb)
    (dvd10_of_dvd1000 _ (O_dvd1000 r hr)) (dvd10_of_dvd1000 _ (E_dvd1000 r hr)) (dvd10_of_dvd1000 _ (T_dvd1000 r hr))
private theorem unit_rev_alg (v x y : Nat) (h:v+869+x=y) (hx:10∣x) (hy:10∣y) : v%10=1:=by
  have hm:=congrArg (fun n:Nat=>n%10) h
  change (v+869+x)%10=y%10 at hm
  rw [Nat.add_mod,Nat.add_mod v 869,Nat.mod_eq_zero_of_dvd hx,Nat.mod_eq_zero_of_dvd hy] at hm
  simp only [Nat.add_zero,Nat.mod_mod] at hm
  have he:869%10=9:=by decide
  rw [he] at hm
  have hl:=Nat.mod_lt v (by decide:0<10)
  by_cases hb:v%10+9<10
  · rw [Nat.mod_eq_of_lt hb] at hm;omega
  · rw [Nat.mod_eq_sub_mod (show 10≤v%10+9 by omega),Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem reverse_units_word (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r) :
    reverse10 (num (word r a b))%10=1:=by
  have haX:=Nat.lt_of_lt_of_le haH (H_le_X r hr)
  have hbX:=Nat.lt_of_lt_of_le hbH (H_le_X r hr)
  have hrev:=actual_reverse (word r a b) (word_bounded r a b hr ha haX hb hbX) (word_full r a b hr ha haX hb hbX)
  have h:=back_balance r a b hr ha haH hb hbH
  have hx:10∣1000*R r*abar r b*X r*geo (X r) 11:=dvd1000_four _ _ _ _
  have hy1:10∣220*Tbig r:=dvd_mul_const _ _ _ (dvd10_of_dvd1000 _ (T_dvd1000 r hr))
  have hy2:10∣1000*R r*abar r a*geo (X r) 12:=dvd1000_three _ _ _
  calc
    _ = backwards (word r a b)%10 := congrArg (fun n:Nat=>n%10) hrev
    _ = 1:=unit_rev_alg _ _ _ h hx (Nat.dvd_add hy1 hy2)

theorem word_safe (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r) :
    ¬Palindrome (num (word r a b)):=by
  intro hh
  unfold Palindrome at hh
  have h1:=congrArg (fun n:Nat=>n%10) hh
  change reverse10 (num (word r a b))%10=num (word r a b)%10 at h1
  rw [num_units r a b hr (Nat.lt_of_lt_of_le haH (H_le_X r hr)) hb,reverse_units_word r a b hr ha haH hb hbH] at h1
  omega

private theorem pred_residue (S : Nat) (hS:2<S) : S%(S-1)=1:=by
  calc S%(S-1) = ((S-1)+1)%(S-1):=by congr 1;omega
       _ = _ :=by rw [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
private theorem res_add {M a b u v : Nat} (ha:a%M=u) (hb:b%M=v) (h:u+v<M) : (a+b)%M=u+v:=by
  rw [Nat.add_mod,ha,hb,Nat.mod_eq_of_lt h]
private theorem res_mul {M a b u v : Nat} (ha:a%M=u) (hb:b%M=v) (h:u*v<M) : (a*b)%M=u*v:=by
  rw [Nat.mul_mod,ha,hb,Nat.mod_eq_of_lt h]
private theorem res_const {M a : Nat} (ha:a<M) : a%M=a:=Nat.mod_eq_of_lt ha
private theorem mod_pow_one (x M n : Nat) (hM:1<M) (hx:x%M=1) : x^n%M=1:=by
  induction n with
  | zero => exact res_const hM
  | succ n ih => rw [Nat.pow_succ];exact res_mul ih hx (by omega)
private theorem mod_geo (x M n : Nat) (hM:1<M) (hn:n<M) (hx:x%M=1) : geo x n%M=n:=by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    have hn':n<M:=by omega
    have h:=ih hn'
    have hxx:(x*x)%M=1:=res_mul hx hx (by omega)
    have hm:(x*x*geo x n)%M=n:=by simpa using res_mul hxx h (by omega)
    rw [geo]
    simpa [Nat.add_comm] using res_add (res_const hM) hm (by omega)
private theorem pred_cancel (n M A B : Nat) (hM:0<M) (hA:A<M) (hB:B<M) (hab:A≤B)
    (h:(n+A)%M=B) : n%M=B-A:=by
  have hn:=Nat.mod_lt n hM
  rw [Nat.add_mod,Nat.mod_eq_of_lt hA] at h
  by_cases hh:n%M+A<M
  · rw [Nat.mod_eq_of_lt hh] at h;omega
  · rw [Nat.mod_eq_sub_mod (show M≤n%M+A by omega),Nat.mod_eq_of_lt (show n%M+A-M<M by omega)] at h
    omega

private theorem old_residues (r : Nat) (hr:4≤r) :
    X r%(R r-1)=1 ∧ Z r%(R r-1)=1 ∧ Tbig r%(R r-1)=1 ∧ E r%(R r-1)=11 ∧ O r%(R r-1)=12:=by
  have hR:=R_ge r hr
  have hM:1<R r-1:=by omega
  have hRmod:=pred_residue (R r) (show 2<R r by omega)
  have hx:X r%(R r-1)=1:=by
    unfold X g
    rw [Nat.pow_mul]
    exact mod_pow_one _ _ _ hM hRmod
  have hz:Z r%(R r-1)=1:=by
    unfold Z
    rw [show g r-r=r*r by unfold g;rw [Nat.mul_add,Nat.mul_one];omega,Nat.pow_mul]
    exact mod_pow_one _ _ _ hM hRmod
  have ht:Tbig r%(R r-1)=1:=mod_pow_one _ _ _ hM hx
  have he:E r%(R r-1)=11:=by
    unfold E
    have hg:=mod_geo (X r) (R r-1) 11 hM (by omega) hx
    have hzx:(Z r*X r)%(R r-1)=1:=res_mul hz hx (by omega)
    exact res_mul hzx hg (by omega)
  have ho:O r%(R r-1)=12:=by
    unfold O
    have hg:=mod_geo (X r) (R r-1) 12 hM (by omega) hx
    exact res_mul hz hg (by omega)
  exact ⟨hx,hz,ht,he,ho⟩

private theorem old_rank_alg (n a b E O T M A B : Nat) (hM:6000<M)
    (ha:a%M=A) (hb:b%M=B) (ht:T%M=1) (he:E%M=11) (ho:O%M=12)
    (h:n+a*O=132*T+22+b*E) (hA:12*A≤154+11*B) (hB:154+11*B<M) :
    n%M=154+11*B-12*A:=by
  have hAO:(a*O)%M=A*12:=res_mul ha ho (by omega)
  have hBE:(b*E)%M=B*11:=res_mul hb he (by omega)
  have hT:(132*T)%M=132:=res_mul (res_const (by omega)) ht (by omega)
  have hT2:(132*T+22)%M=154:=res_add hT (res_const (by omega)) (by omega)
  have hR:(132*T+22+b*E)%M=154+B*11:=res_add hT2 hBE (by omega)
  have hL:(n+a*O)%M=(n+12*A)%M:=by
    rw [Nat.add_mod,Nat.add_mod n (12*A),hAO,Nat.mod_eq_of_lt (show 12*A<M by omega),Nat.mul_comm A 12]
  have hZ:(n+12*A)%M=154+11*B:=by rw [←hL,h,hR,Nat.mul_comm B 11]
  exact pred_cancel _ _ _ _ (by omega) (by omega) hB hA hZ

theorem old_rank (r : Nat) (hr:4≤r) : Y r%(R r-1)=0:=by
  have hR:=R_ge r hr
  obtain ⟨_,_,ht,he,ho⟩:=old_residues r hr
  have hk:=K_bound r hr
  have hn:=num_balance r (K r) (K r) hr (Nat.lt_of_lt_of_le hk.2 (H_le_X r hr)) hk.1
  have hRmod:=pred_residue (R r) (show 2<R r by omega)
  have hK:K r%(R r-1)=154:=by
    unfold K
    have h1:(11*R r)%(R r-1)=11:=res_mul (res_const (by omega)) hRmod (by omega)
    have h2:(11*R r*R r)%(R r-1)=11:=res_mul h1 hRmod (by omega)
    have h3:(22*R r)%(R r-1)=22:=res_mul (res_const (by omega)) hRmod (by omega)
    have h4:(11*R r*R r+22*R r)%(R r-1)=33:=res_add h2 h3 (by omega)
    exact res_add h4 (res_const (by omega)) (by omega)
  exact old_rank_alg (Y r) (K r) (K r) (E r) (O r) (Tbig r) (R r-1) 154 154 (by omega) hK hK ht he ho hn (by decide) (by omega)

theorem release (r : Nat) (hr:4≤r) : Yalias r%(R r-1)=2079:=by
  have hR:=R_ge r hr
  obtain ⟨_,_,ht,he,ho⟩:=old_residues r hr
  have hs:=a_bounds r hr
  have hn:=num_balance r (aneg r) (apos r) hr (Nat.lt_of_lt_of_le hs.1.2 (H_le_X r hr)) hs.2.1
  have hRmod:=pred_residue (R r) (show 2<R r by omega)
  have ha:aneg r%(R r-1)=253:=by
    unfold aneg
    have h:(22*R r)%(R r-1)=22:=res_mul (res_const (by omega)) hRmod (by omega)
    exact res_add h (res_const (by omega)) (by omega)
  have hb:apos r%(R r-1)=451:=by
    unfold apos
    have h:(220*R r)%(R r-1)=220:=res_mul (res_const (by omega)) hRmod (by omega)
    exact res_add h (res_const (by omega)) (by omega)
  exact old_rank_alg (Yalias r) (aneg r) (apos r) (E r) (O r) (Tbig r) (R r-1) 253 451 (by omega) ha hb ht he ho hn (by decide) (by omega)

def Rp (r : Nat) :=10*R r

theorem X_new (r : Nat) : X r=(Rp r)^r:=by
  unfold X g Rp R
  rw [show 10*10^r=10^(r+1) by simp [Nat.pow_succ,Nat.mul_comm],←Nat.pow_mul]
  congr 1
  exact Nat.mul_comm _ _

theorem Z_new (r : Nat) (hr:4≤r) : Z r=10*(Rp r)^(r-1):=by
  unfold Z Rp R
  rw [show 10*10^r=10^(r+1) by simp [Nat.pow_succ,Nat.mul_comm],←Nat.pow_mul,←show 10^1=10 by decide,←Nat.pow_add]
  congr 1
  unfold g
  have h:=congrArg (fun n:Nat=>(r+1)*n) (Nat.sub_add_cancel (show 1≤r by omega))
  change (r+1)*(r-1+1)=(r+1)*r at h
  rw [Nat.mul_add,Nat.mul_one, Nat.add_mul r 1 r,Nat.one_mul] at h
  rw [Nat.mul_add,Nat.mul_one]
  omega

private theorem new_residues (r : Nat) (hr:4≤r) :
    X r%(Rp r-1)=1 ∧ (Rp r)^(r-1)%(Rp r-1)=1 ∧ Tbig r%(Rp r-1)=1 ∧
    geo (X r) 11%(Rp r-1)=11 ∧ geo (X r) 12%(Rp r-1)=12:=by
  have hR:=R_ge r hr
  have hp:100000≤Rp r:=by unfold Rp;omega
  have hM:1<Rp r-1:=by omega
  have hpmod:=pred_residue (Rp r) (show 2<Rp r by omega)
  have hx:X r%(Rp r-1)=1:=by rw [X_new];exact mod_pow_one _ _ _ hM hpmod
  exact ⟨hx,mod_pow_one _ _ _ hM hpmod,mod_pow_one _ _ _ hM hx,
    mod_geo _ _ _ hM (by omega) hx,mod_geo _ _ _ hM (by omega) hx⟩

private theorem rank_alg (n A B M : Nat) (hn:n+11*A=11*B) (_hM:0<M) (hm:A%M=B%M) :11*M∣n:=by
  have hAB:A≤B:=by omega
  have hY:n=11*(B-A):=by rw [Nat.mul_sub_left_distrib];omega
  have hdivA:=Nat.mod_add_div A M
  have hdivB:=Nat.mod_add_div B M
  rw [hm] at hdivA
  have he:B-A=M*(B/M-A/M):=by rw [Nat.mul_sub_left_distrib];omega
  exact ⟨B/M-A/M,by rw [hY,he];ac_rfl⟩

private theorem neg_scale (x u : Nat) : (22*x+231)*(10*u)=11*((2*(10*x)+210)*u):=by
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
private theorem pos_scale (x u : Nat) : (220*x+231)*(10*u)=11*((20*(10*x)+210)*u):=by
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
private theorem rank_sum (n A T C : Nat) (h:n+11*A=132*T+22+11*C) : n+11*A=11*(12*T+2+C):=by
  simp only [Nat.mul_add,←Nat.mul_assoc,show 11*12=132 by decide,show 11*2=22 by decide]
  exact h

theorem new_rank (r : Nat) (hr:4≤r) : 11*(Rp r-1) ∣ Yalias r:=by
  have hs:=a_bounds r hr
  have hn:=num_balance r (aneg r) (apos r) hr (Nat.lt_of_lt_of_le hs.1.2 (H_le_X r hr)) hs.2.1
  let S:=Rp r
  let U:=S^(r-1)
  let A:=(2*S+210)*U*geo (X r) 12
  let B:=12*Tbig r+2+(20*S+210)*U*X r*geo (X r) 11
  have hz:Z r=10*U:=Z_new r hr
  have ha:aneg r*Z r=11*((2*S+210)*U):=by
    rw [hz]
    exact neg_scale (R r) U
  have hb:apos r*Z r=11*((20*S+210)*U):=by
    rw [hz]
    exact pos_scale (R r) U
  have h1:aneg r*O r=11*A:=by
    unfold O
    rw [←Nat.mul_assoc,ha,Nat.mul_assoc]
  have h2:apos r*E r=11*((20*S+210)*U*X r*geo (X r) 11):=by
    unfold E
    rw [←Nat.mul_assoc,←Nat.mul_assoc,hb,Nat.mul_assoc,Nat.mul_assoc]
    rw [Nat.mul_assoc ((20*S+210)*U)]
  have hbal:Yalias r+11*A=11*B:=by
    rw [h1,h2] at hn
    exact rank_sum _ _ _ _ hn
  obtain ⟨hx,hu,ht,h11,h12⟩:=new_residues r hr
  have hR:=R_ge r hr
  have hp:100000≤S:=by dsimp [S,Rp];omega
  have hM:1<S-1:=by omega
  have hS:=pred_residue S (show 2<S by omega)
  have ha0:(2*S+210)%(S-1)=212:=by
    have hh:(2*S)%(S-1)=2:=res_mul (res_const (by omega)) hS (by omega)
    exact res_add hh (res_const (by omega)) (by omega)
  have hb0:(20*S+210)%(S-1)=230:=by
    have hh:(20*S)%(S-1)=20:=res_mul (res_const (by omega)) hS (by omega)
    exact res_add hh (res_const (by omega)) (by omega)
  have hAm:A%(S-1)=2544:=by
    have hu':U%(S-1)=1:=hu
    have hh:((2*S+210)*U)%(S-1)=212:=res_mul ha0 hu' (by omega)
    exact res_mul hh h12 (by omega)
  have hBm:B%(S-1)=2544:=by
    have hu':U%(S-1)=1:=hu
    have hh:((20*S+210)*U)%(S-1)=230:=res_mul hb0 hu' (by omega)
    have hh2:((20*S+210)*U*X r)%(S-1)=230:=res_mul hh hx (by omega)
    have hh3:((20*S+210)*U*X r*geo (X r) 11)%(S-1)=2530:=res_mul hh2 h11 (by omega)
    have hT:(12*Tbig r)%(S-1)=12:=res_mul (res_const (by omega)) ht (by omega)
    have hT2:(12*Tbig r+2)%(S-1)=14:=res_add hT (res_const (by omega)) (by omega)
    exact res_add hT2 hh3 (by omega)
  exact rank_alg _ _ _ _ hbal (by omega) (hAm.trans hBm.symm)

private theorem H10 (r : Nat) : 10*H r=1000*(R r*R r):=by
  unfold H
  rw [Nat.mul_assoc 100,←Nat.mul_assoc 10 100,show 10*100=1000 by decide]
set_option maxHeartbeats 50000
private theorem geom_expand (z x p : Nat) : z*(1+x*x*p)=z+x*(z*x*p):=by
  rw [Nat.mul_add,Nat.mul_one]
  ac_rfl
theorem O_eq (r : Nat) : O r=Z r+X r*E r:=geom_expand (Z r) (X r) (geo (X r) 11)
private theorem O_ge (r : Nat) : Z r+E r≤O r:=by
  have hx:1≤X r:=by have:=X_pos r;omega
  have hle:E r≤X r*E r:=by simpa using Nat.mul_le_mul_right (E r) hx
  rw [O_eq]
  omega
private theorem gain_pos_alg (x : Nat) (hx:10000≤x) (hm:100*x≤x*x) :
    0<1000*(x*x)-(32*(x*x)+242*x+231):=by omega
private theorem gain_pos (r : Nat) (hr:4≤r) : 0<gain r:=by
  have hR:=R_ge r hr
  have hm:100*R r≤R r*R r:=Nat.mul_le_mul_right _ (show 100≤R r by omega)
  have he:10*H r=1000*(R r*R r):=by unfold H;rw [Nat.mul_assoc 100,←Nat.mul_assoc 10 100,show 10*100=1000 by decide]
  unfold gain sameCap
  rw [he,Nat.mul_assoc 32]
  exact gain_pos_alg _ hR hm
private theorem step_lower_alg (n G E O T Z : Nat) (h:n+847+G*E=352*T+G*O)
    (hG:0<G) (hZ:847<Z) (hO:Z+E≤O):352*T≤n:=by
  have hm:=Nat.mul_le_mul_left G hO
  rw [Nat.mul_add] at hm
  have hM:Z≤G*Z:=by simpa using Nat.mul_le_mul_right Z (show 1≤G by omega)
  omega
private theorem step_lower (r a b : Nat) (hr:4≤r) (ha:0<a) (haH:a<H r) (hb:0<b) (hbH:b<H r)
    (hsa:a+10*paddedReverse (d r) (a-1)=sameCap r)
    (hsb:b+10*paddedReverse (d r) (b-1)=sameCap r) : 352*Tbig r≤step (num (word r a b)):=by
  have h:=step_balance r a b hr ha haH hb hbH hsa hsb
  have hZ:847<Z r:=by
    unfold Z
    have hh:=ge_g r hr
    exact Nat.lt_of_lt_of_le (by decide:847<10^3) (Nat.pow_le_pow_right (by decide:0<10) (show 3≤g r-r by omega))
  exact step_lower_alg _ _ _ _ _ _ h (gain_pos r hr) hZ (O_ge r)

theorem Tbig_pow (r : Nat) : Tbig r=10^(24*g r):=by unfold Tbig X;rw [←Nat.pow_mul,Nat.mul_comm]
theorem X_old_pow (r : Nat) : X r=(R r)^(r+1):=by unfold X g R;rw [Nat.pow_mul]
theorem Z_old_pow (r : Nat) : Z r=(R r)^r:=by unfold Z;rw [show g r-r=r*r by unfold g;rw [Nat.mul_add,Nat.mul_one];omega];unfold R;rw [Nat.pow_mul]
private theorem Y_small_alg (n K O E T : Nat) (h:n+K*O=132*T+22+K*E) (hOE:E≤O) (hT:22<T) : n<200*T:=by
  have hm:=Nat.mul_le_mul_left K hOE
  omega
private theorem Y_small (r : Nat) (hr:4≤r) : Y r<200*Tbig r:=by
  have hk:=K_bound r hr
  have hn:=num_balance r (K r) (K r) hr (Nat.lt_of_lt_of_le hk.2 (H_le_X r hr)) hk.1
  have hT:22<Tbig r:=by
    rw [Tbig_pow]
    have hh:=ge_g r hr
    exact Nat.lt_of_lt_of_le (by decide:22<10^2) (Nat.pow_le_pow_right (by decide:0<10) (show 2≤24*g r by omega))
  exact Y_small_alg _ _ _ _ _ hn (by have :=O_ge r;omega) hT
private theorem reverse_prefix_bound (n L : Nat) (hL:0<L) (hlo:10^(L-1)≤n) (hhi:n<10^L)
    (hu:n%10=2) : reverse10 n<3*10^(L-1):=by
  have hq:n/10<10^(L-1):=by
    have hx:10^L=10*10^(L-1):=by rw [←show 10^1=10 by decide,←Nat.pow_add,show 1+(L-1)=L by omega]
    rw [hx] at hhi
    omega
  have hn:n=2+10*(n/10):=by have hh:=Nat.mod_add_div n 10;rw [hu] at hh;omega
  have hb:=reverse_blocks 1 (L-1) 2 (n/10) (by decide) hq
  rw [show 1+(L-1)=L by omega,←hn,show paddedReverse 1 2=2 by decide +kernel] at hb
  have hh:=paddedReverse_lt (L-1) (n/10)
  rw [reverse_canonical L n hL hlo hhi,hb]
  omega
private theorem Y_reverse_upper (r : Nat) (hr:4≤r) : reverse10 (Y r)<300*Tbig r:=by
  have hk:=K_bound r hr
  have hx:=Nat.lt_of_lt_of_le hk.2 (H_le_X r hr)
  obtain ⟨hL,hlo,hhi⟩:=word_full r (K r) (K r) hr hk.1 hx hk.1 hx
  have hU:=num_units r (K r) (K r) hr hx hk.1
  have h:=reverse_prefix_bound _ _ hL hlo hhi hU
  rw [word_width r (K r) (K r) hr,show 24*g r+3-1=24*g r+2 by omega,Nat.pow_add,←Tbig_pow] at h
  have he:3*(Tbig r*10^2)=300*Tbig r:=by
    rw [Nat.mul_comm (Tbig r) (10^2),←Nat.mul_assoc]
  rw [he] at h
  exact h

private theorem step_low_alg (n x y : Nat) (h:n+847+x=y) (hx:1000∣x) (hy:1000∣y) : n%1000=153:=by
  have hm:=congrArg (fun z:Nat=>z%1000) h
  change (n+847+x)%1000=y%1000 at hm
  rw [Nat.add_mod,Nat.add_mod n 847,Nat.mod_eq_zero_of_dvd hx,Nat.mod_eq_zero_of_dvd hy] at hm
  simp only [Nat.add_zero,Nat.mod_mod] at hm
  have he:847%1000=847:=by decide
  rw [he] at hm
  have hl:=Nat.mod_lt n (by decide:0<1000)
  by_cases hb:n%1000+847<1000
  · rw [Nat.mod_eq_of_lt hb] at hm;omega
  · rw [Nat.mod_eq_sub_mod (show 1000≤n%1000+847 by omega),Nat.mod_eq_of_lt (by omega)] at hm
    omega

theorem next_safe (r : Nat) (hr:4≤r) : ¬Palindrome (step (Y r)):=by
  let n:=step (Y r)
  have hk:=K_bound r hr
  have h:=step_balance r (K r) (K r) hr hk.1 hk.2 hk.1 hk.2 (same_K r hr) (same_K r hr)
  have hlow:=step_lower r (K r) (K r) hr hk.1 hk.2 hk.1 hk.2 (same_K r hr) (same_K r hr)
  have hu:n%1000=153:=step_low_alg _ _ _ h (dvd_mul_const _ _ _ (E_dvd1000 r hr))
    (Nat.dvd_add (dvd_mul_const _ _ _ (T_dvd1000 r hr)) (dvd_mul_const _ _ _ (O_dvd1000 r hr)))
  have hT:=Tbig_pow r
  have hhi:n<500*Tbig r:=by
    have h1:=Y_small r hr
    have h2:=Y_reverse_upper r hr
    change Y r+reverse10 (Y r)<500*Tbig r
    omega
  have hN:352*Tbig r≤n:=hlow
  have hloW:10^(24*g r+2)≤n:=by rw [Nat.pow_add,←hT];omega
  have hhiW:n<10^(24*g r+3):=by rw [Nat.pow_add,←hT];omega
  have hq:n/1000<Tbig r:=by omega
  have hn:n=153+1000*(n/1000):=by have hh:=Nat.mod_add_div n 1000;rw [hu] at hh;omega
  have hrev:=reverse_canonical (24*g r+3) n (by omega) (by rw [show 24*g r+3-1=24*g r+2 by omega];exact hloW) hhiW
  have hbks:=reverse_blocks 3 (24*g r) 153 (n/1000) (by decide) (by rw [←hT];exact hq)
  rw [show 3+24*g r=24*g r+3 by omega,show (10^3:Nat)=1000 by decide,←hn,←hT,show paddedReverse 3 153=351 by decide +kernel] at hbks
  have hsmall:=paddedReverse_lt (24*g r) (n/1000)
  rw [←hT] at hsmall
  intro hp
  change reverse10 n=n at hp
  rw [hrev,hbks] at hp
  omega

#print axioms common_next
#print axioms word_safe
#print axioms old_rank
#print axioms release
#print axioms new_rank
#print axioms next_safe

end AlignedPulseRank
