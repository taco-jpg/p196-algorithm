import MixedPulseReversal

namespace Fusion196.ScaledAdjacentDiagonal
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge Fusion196.MixedPulseReversal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

def m (r:Nat):=r+3
def X (r:Nat):=10^r
def P (r:Nat):=10^(m r)
def H (r:Nat):=10*P r
def M (r:Nat):=H r-1
theorem Xpos (r:Nat):0<X r:=Nat.pow_pos (by decide)
theorem Psplit (r:Nat):P r=1000*X r:=by simp [P,m,X,Nat.pow_add,Nat.mul_comm]
theorem Hsplit (r:Nat):10^(m r+1)=H r:=by simp [H,P,Nat.pow_succ,Nat.mul_comm]
theorem Pbound (r:Nat):1000≤P r:=by have h:=Xpos r;have hP:=Psplit r;omega
theorem Mpos (r:Nat):0<M r:=by have h:=Pbound r;unfold M H;omega

def wd (r:Nat):List Block :=[(m r+1,1),(m r+1,H r-2)]
def wS (r:Nat):List Block :=[(m r,0),(m r,P r-11),(3,109)]
def wc (r A:Nat):List Block :=[(m r,P r-(110-A)),(m r,1099-11*A),(3,10*A)]
def w9 (r:Nat):List Block :=[(m r,9),(m r,P r-99),(2,89)]
def wY (r:Nat):List Block :=[(m r,7),(m r,P r-88),(3,179)]

theorem pcomp (r c:Nat) (hc:0<c)(hfit:c≤100):
 paddedReverse (m r) (P r-c)+10*X r*paddedReverse 2 (c-1)+1=P r:=by
 have hp:=Pbound r
 have h:=complement_rev (m r) 2 c (by unfold m;omega) hc (by omega) (by change c≤P r;omega)
 change paddedReverse (m r) (P r-c)+10^(m r-2)*paddedReverse 2 (c-1)+1=P r at h
 rw [show m r-2=r+1 by unfold m;omega,Nat.pow_succ] at h
 simpa [X,Nat.mul_comm (10^r) 10] using h

theorem small2 (r c:Nat)(hc:c<100):
 paddedReverse (m r) c=10*X r*paddedReverse 2 c:=by
 unfold m
 rw [show r+3=2+(r+1) by omega,reverse_high_zeros 2 (r+1) c hc,Nat.pow_succ]
 simp [X,Nat.mul_comm (10^r) 10]
theorem small3 (r c:Nat)(hc:c<1000):
 paddedReverse (m r) c=X r*paddedReverse 3 c:=by
 unfold m
 rw [show r+3=3+r by omega,reverse_high_zeros 3 r c hc]
 rfl
theorem small1 (r c:Nat)(hc:c<10):
 paddedReverse (m r) c=100*X r*paddedReverse 1 c:=by
 unfold m
 rw [show r+3=1+(r+2) by omega,reverse_high_zeros 1 (r+2) c hc,Nat.pow_add]
 change 10^r*100*paddedReverse 1 c=_
 simp [X,Nat.mul_comm (10^r) 100]

theorem wd_full (r:Nat):Bounded (wd r) ∧ Full (wd r):=by
 have hp:=Pbound r
 have h1:1<10^(m r+1):=by rw [Hsplit];unfold H;omega
 have h2:H r-2<10^(m r+1):=by rw [Hsplit];unfold H;omega
 have h3:P r≤H r-2:=by unfold H;omega
 refine ⟨⟨h1,h2,True.intro⟩,?_⟩
 unfold wd
 exact full_cons _ _ _ h1 (full_single _ _ (by unfold m;omega) h3 h2)
theorem wS_full (r:Nat):Bounded (wS r) ∧ Full (wS r):=by
 have hp:=Pbound r
 have h0:0<10^(m r):=Nat.pow_pos (by decide)
 have h1:P r-11<10^(m r):=by change P r-11<P r;omega
 refine ⟨⟨h0,h1,by decide,True.intro⟩,?_⟩
 unfold wS
 exact full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_single _ _ (by decide) (by decide) (by decide)))
theorem wc_full (r A:Nat)(hA:A=11∨A=22∨A=44∨A=88):
 Bounded (wc r A) ∧ Full (wc r A):=by
 have hp:=Pbound r
 have h0: P r-(110-A)<10^(m r):=by change _<P r;omega
 have h1:1099-11*A<10^(m r):=by change _<P r;omega
 have h2:10*A<10^3:=by omega
 have h3:10^(3-1)≤10*A:=by omega
 refine ⟨⟨h0,h1,h2,True.intro⟩,?_⟩
 unfold wc
 exact full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_single _ _ (by decide) h3 h2))
theorem w9_full (r:Nat):Bounded (w9 r) ∧ Full (w9 r):=by
 have hp:=Pbound r
 have h0:9<10^(m r):=by change 9<P r;omega
 have h1:P r-99<10^(m r):=by change _<P r;omega
 refine ⟨⟨h0,h1,by decide,True.intro⟩,?_⟩
 unfold w9
 exact full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_single _ _ (by decide) (by decide) (by decide)))
theorem wY_full (r:Nat):Bounded (wY r) ∧ Full (wY r):=by
 have hp:=Pbound r
 have h0:7<10^(m r):=by change 7<P r;omega
 have h1:P r-88<10^(m r):=by change _<P r;omega
 refine ⟨⟨h0,h1,by decide,True.intro⟩,?_⟩
 unfold wY
 exact full_cons _ _ _ h0 (full_cons _ _ _ h1 (full_single _ _ (by decide) (by decide) (by decide)))

-- Unnormalized balances; every normalized word has the actual width.
theorem nd (r:Nat):num (wd r)+20*P r=100*(P r*P r)+1:=by
 have hp:=Pbound r
 simp only [wd,num,Nat.mul_zero,Nat.add_zero,Hsplit,H]
 have hh:=congrArg (fun n:Nat=>(10*P r)*n) (Nat.sub_add_cancel (show 2≤10*P r by omega))
 simp only [Nat.mul_add,Nat.mul_assoc] at hh ⊢
 have h1:10*(P r*2)=20*P r:=by ac_rfl
 rw [h1] at hh
 have h2:10*(P r*(10*P r))=100*(P r*P r):=by
  calc _=(10*10)*(P r*P r):=by ac_rfl
       _=_:=rfl
 rw [h2] at hh
 omega

theorem bd (r:Nat):backwards (wd r)+1=10*(P r*P r)+9*P r:=by
 have hp:=Pbound r
 have he:=reverse_complement (m r+1) 1 (by rw [Hsplit];unfold H;omega)
 have h1:paddedReverse (m r+1) 1=P r:=by
  rw [show m r+1=1+m r by omega,reverse_high_zeros 1 (m r) 1 (by decide)]
  change P r*1=P r
  simp
 rw [h1,Hsplit] at he
 change paddedReverse (m r+1) (H r-1-1)+P r+1=H r at he
 rw [show H r-1-1=H r-2 by omega] at he
 simp only [wd,backwards,scale,Nat.mul_one,Nat.zero_add,Hsplit,h1]
 unfold H at he ⊢
 rw [Nat.mul_assoc]
 omega

theorem nS (r:Nat):num (wS r)+11*P r=110*(P r*P r):=by
 have hp:=Pbound r
 simp only [wS,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
 change P r*(P r-11+P r*109)+11*P r=_
 rw [Nat.mul_add,Nat.mul_comm 11 (P r)]
 have hh:=congrArg (fun n:Nat=>P r*n) (Nat.sub_add_cancel (show 11≤P r by omega))
 simp only [Nat.mul_add] at hh
 have he:P r*(P r*109)=109*(P r*P r):=by ac_rfl
 rw [he]
 omega

theorem bS (r:Nat):backwards (wS r)+99=990*P r:=by
 have h:=pcomp r 11 (by decide) (by decide)
 rw [show paddedReverse 2 (11-1)=1 by decide] at h
 have hp:=Psplit r
 have hh:=congrArg (fun n:Nat=>1000*n) h
 simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hh
 simp only [wS,backwards,scale,Nat.mul_one,Nat.zero_add,
   show paddedReverse 3 109=901 by decide,reverse_zero,Nat.mul_zero,Nat.add_zero,Nat.one_mul]
 change 901+1000*paddedReverse (m r) (P r-11)+99=_
 omega

theorem nc (r A:Nat)(hA:A=11∨A=22∨A=44∨A=88):
 num (wc r A)+(110-A)=10*A*(P r*P r)+(1100-11*A)*P r:=by
 have hp:=Pbound r
 simp only [wc,num,Nat.mul_zero,Nat.add_zero]
 change P r-(110-A)+P r*(1099-11*A+P r*(10*A))+(110-A)=_
 rw [Nat.mul_add]
 have h0:P r-(110-A)+(110-A)=P r:=Nat.sub_add_cancel (by omega)
 have h1:1099-11*A+1=1100-11*A:=by omega
 have h2:P r*(1099-11*A)+P r=(1100-11*A)*P r:=by
  calc _=P r*((1099-11*A)+1):=by simp [Nat.mul_add]
       _=_:=by rw [h1,Nat.mul_comm]
 have h3:P r*(P r*(10*A))=10*A*(P r*P r):=by ac_rfl
 rw [h3]
 omega

theorem bc (r A:Nat)(hA:A=11∨A=22∨A=44):
 backwards (wc r A)+11*A*P r=10*A*(P r*P r)+A:=by
 have hp:=Pbound r
 have hX:=Psplit r
 have hc:=pcomp r (110-A) (by omega) (by omega)
 have hm:=small3 r (1099-11*A) (by omega)
 have hrTop:paddedReverse 3 (10*A)=A:=by rcases hA with h|h|h<;>subst A<;>decide
 have hrMid:paddedReverse 3 (1099-11*A)=1000-11*A:=by rcases hA with h|h|h<;>subst A<;>decide
 have hrLow:10*paddedReverse 2 (110-A-1)=1000-10*A:=by rcases hA with h|h|h<;>subst A<;>decide
 rw [hrMid] at hm
 simp only [wc,backwards,scale,Nat.mul_one,Nat.zero_add,hrTop,hm,Nat.mul_assoc,Nat.one_mul]
 change A+1000*(X r*(1000-11*A))+P r*(1000*paddedReverse (m r) (P r-(110-A)))+11*(A*P r)=10*(A*(P r*P r))+A
 rw [show P r*(1000*paddedReverse (m r) (P r-(110-A)))=1000*(P r*paddedReverse (m r) (P r-(110-A))) by ac_rfl,←Nat.mul_assoc 11 A (P r),←Nat.mul_assoc 10 A (P r*P r)]
 have he:1000*(X r*(1000-11*A))=(1000-11*A)*P r:=by rw [hX];ac_rfl
 rw [he]
 have hh:=congrArg (fun n:Nat=>1000*(P r*n)) hc
 simp only [Nat.mul_add,Nat.mul_one] at hh
 have hmid:1000*(P r*(10*X r*paddedReverse 2 (110-A-1)))=(1000-10*A)*(P r*P r):=by
  calc _=(10*paddedReverse 2 (110-A-1))*(P r*(1000*X r)):=by ac_rfl
       _=_:=by rw [hrLow,←hX]
 rw [hmid] at hh
 have hlin:(1000-11*A)*P r+11*A*P r=1000*P r:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
 have hquad:(1000-10*A)*(P r*P r)+10*A*(P r*P r)=1000*(P r*P r):=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
 have hcancel:1000*(P r*1)=1000*P r:=by simp
 have hmul:1000*(P r*P r)=1000*(P r*P r):=rfl
 omega

theorem n9 (r:Nat):num (w9 r)+99*P r=90*(P r*P r)+9:=by
 have hp:=Pbound r
 simp only [w9,num,Nat.mul_zero,Nat.add_zero]
 change 9+P r*(P r-99+P r*89)+99*P r=_
 rw [Nat.mul_add]
 have hh:=congrArg (fun n:Nat=>P r*n) (Nat.sub_add_cancel (show 99≤P r by omega))
 simp only [Nat.mul_add] at hh
 rw [Nat.mul_comm (P r) 99] at hh
 have hm:P r*(P r*89)=89*(P r*P r):=by ac_rfl
 rw [hm]
 omega

theorem b9 (r:Nat):backwards (w9 r)+2=90*(P r*P r)+11*P r:=by
 have hc:=pcomp r 99 (by decide) (by decide)
 have hm:=small1 r 9 (by decide)
 rw [show paddedReverse 1 9=9 by decide] at hm
 rw [show paddedReverse 2 (99-1)=89 by decide] at hc
 simp only [w9,backwards,scale,Nat.mul_one,Nat.zero_add,show paddedReverse 2 89=98 by decide,hm,Nat.one_mul]
 change 98+100*paddedReverse (m r) (P r-99)+P r*100*(100*X r*9)+2=_
 rw [show P r*100*(100*X r*9)=100*(P r*(100*X r*9)) by ac_rfl]
 have hh:=congrArg (fun n:Nat=>100*n) hc
 simp only [Nat.mul_add,Nat.mul_one] at hh
 have hp:=Psplit r
 have h1:100*(10*X r*89)=89*P r:=by rw [hp];ac_rfl
 rw [h1] at hh
 have h2:100*(P r*(100*X r*9))=90*(P r*P r):=by
  calc _=(100*100*9)*(P r*X r):=by ac_rfl
       _=90*(1000*(P r*X r)):=by rw [show 100*100*9=90*1000 by decide,Nat.mul_assoc]
       _=90*(P r*(1000*X r)):=by ac_rfl
       _=_:=by rw [←hp]
 rw [h2]
 omega

theorem nY (r:Nat):num (wY r)+88*P r=180*(P r*P r)+7:=by
 have hp:=Pbound r
 simp only [wY,num,Nat.mul_zero,Nat.add_zero]
 change 7+P r*(P r-88+P r*179)+88*P r=_
 rw [Nat.mul_add]
 have hh:=congrArg (fun n:Nat=>P r*n) (Nat.sub_add_cancel (show 88≤P r by omega))
 simp only [Nat.mul_add] at hh
 rw [Nat.mul_comm (P r) 88] at hh
 have hm:P r*(P r*179)=179*(P r*P r):=by ac_rfl
 rw [hm]
 omega

theorem bY (r:Nat):backwards (wY r)+29=700*(P r*P r)+220*P r:=by
 have hc:=pcomp r 88 (by decide) (by decide)
 have hm:=small1 r 7 (by decide)
 rw [show paddedReverse 1 7=7 by decide] at hm
 rw [show paddedReverse 2 (88-1)=78 by decide] at hc
 simp only [wY,backwards,scale,Nat.mul_one,Nat.zero_add,show paddedReverse 3 179=971 by decide,hm,Nat.one_mul]
 change 971+1000*paddedReverse (m r) (P r-88)+P r*1000*(100*X r*7)+29=_
 rw [show P r*1000*(100*X r*7)=1000*(P r*(100*X r*7)) by ac_rfl]
 have hh:=congrArg (fun n:Nat=>1000*n) hc
 simp only [Nat.mul_add,Nat.mul_one] at hh
 have hp:=Psplit r
 have h1:1000*(10*X r*78)=780*P r:=by rw [hp];ac_rfl
 rw [h1] at hh
 have h2:1000*(P r*(100*X r*7))=700*(P r*P r):=by
  calc _=(1000*100*7)*(P r*X r):=by ac_rfl
       _=700*(1000*(P r*X r)):=by rw [show 1000*100*7=700*1000 by decide,Nat.mul_assoc]
       _=700*(P r*(1000*X r)):=by ac_rfl
       _=_:=by rw [←hp]
 rw [h2]
 omega

theorem step_d (r:Nat):step (num (wd r))=num (wS r):=by
 obtain ⟨hb,hf⟩:=wd_full r
 unfold step
 rw [actual_reverse _ hb hf]
 have h1:=nd r
 have h2:=bd r
 have h3:=nS r
 omega

theorem step_S (r:Nat):step (num (wS r))=num (wc r 11):=by
 obtain ⟨hb,hf⟩:=wS_full r
 unfold step
 rw [actual_reverse _ hb hf]
 have h1:=nS r
 have h2:=bS r
 have h3:=nc r 11 (Or.inl rfl)
 omega

theorem step_c (r A:Nat)(hA:A=11∨A=22∨A=44):
 step (num (wc r A))=num (wc r (2*A)):=by
 have hA0:A=11∨A=22∨A=44∨A=88:=by omega
 have hA1:2*A=11∨2*A=22∨2*A=44∨2*A=88:=by omega
 obtain ⟨hb,hf⟩:=wc_full r A hA0
 unfold step
 rw [actual_reverse _ hb hf]
 have h1:=nc r A hA0
 have h2:=bc r A hA
 have h3:=nc r (2*A) hA1
 rcases hA with h|h|h<;>subst A<;>omega

theorem step_9 (r:Nat):step (num (w9 r))=num (wY r):=by
 obtain ⟨hb,hf⟩:=w9_full r
 unfold step
 rw [actual_reverse _ hb hf]
 have h1:=n9 r
 have h2:=b9 r
 have h3:=nY r
 omega

theorem step_Y (r:Nat):step (num (wY r))=num (wc r 88):=by
 obtain ⟨hb,hf⟩:=wY_full r
 unfold step
 rw [actual_reverse _ hb hf]
 have h1:=nY r
 have h2:=bY r
 have h3:=nc r 88 (Or.inr (Or.inr (Or.inr rfl)))
 omega

theorem diag_eq (r:Nat):num (wd r)=M r*M r:=by
 have hp:=Pbound r
 have hm:M r+1=H r:=by unfold M H;omega
 have hh:H r*H r=(M r+1)*(M r+1):=by rw [hm]
 have hh1:H r*H r=100*(P r*P r):=by unfold H; calc _=(10*10)*(P r*P r):=by ac_rfl
                                                         _=_:=rfl
 rw [hh1] at hh
 simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at hh
 have hn:=nd r
 change M r+1=10*P r at hm
 omega

theorem nine_eq (r:Nat):num (w9 r)=9*((P r-1)*M r):=by
 have hp:=Pbound r
 have hm:M r+1=10*P r:=by unfold M H;omega
 have h1:P r-1+1=P r:=Nat.sub_add_cancel (by omega)
 have h2:(P r-1)*M r+(P r-1)=10*(P r*P r)-10*P r:=by
  calc _=(P r-1)*(M r+1):=by simp [Nat.mul_add]
       _=(P r-1)*(10*P r):=by rw [hm]
       _=_:=by
        have h:=congrArg (fun v:Nat=>v*(10*P r)) h1
        simp only [Nat.add_mul,Nat.one_mul] at h
        have hv:P r*(10*P r)=10*(P r*P r):=by ac_rfl
        rw [hv] at h
        omega
 have hQ:10*P r≤10*(P r*P r):=Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
 have h3:(P r-1)*M r+11*P r=10*(P r*P r)+1:=by omega
 have h4:=congrArg (fun v:Nat=>9*v) h3
 simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at h4
 have hn:=n9 r
 omega

theorem safe_d (r:Nat):¬Palindrome (num (wd r)):=by
 obtain ⟨hb,hf⟩:=wd_full r
 have h1:=nd r
 have h2:=bd r
 have hp:=Pbound r
 have h3:P r≤P r*P r:=Nat.le_mul_of_pos_right _ (by omega)
 intro h
 change reverse10 (num (wd r))=num (wd r) at h
 rw [actual_reverse _ hb hf] at h
 omega

theorem safe_S (r:Nat):¬Palindrome (num (wS r)):=by
 obtain ⟨hb,hf⟩:=wS_full r
 have h1:=nS r
 have h2:=bS r
 have hp:=Pbound r
 have h3:1000*P r≤P r*P r:=Nat.mul_le_mul_right _ hp
 intro h
 change reverse10 (num (wS r))=num (wS r) at h
 rw [actual_reverse _ hb hf] at h
 omega

theorem safe_c (r A:Nat)(hA:A=11∨A=22∨A=44):
 ¬Palindrome (num (wc r A)):=by
 have hA0:A=11∨A=22∨A=44∨A=88:=by omega
 obtain ⟨hb,hf⟩:=wc_full r A hA0
 have h1:=nc r A hA0
 have h2:=bc r A hA
 have hp:=Pbound r
 intro h
 change reverse10 (num (wc r A))=num (wc r A) at h
 rw [actual_reverse _ hb hf] at h
 rcases hA with hA|hA|hA<;>subst A<;>omega

theorem safe_9 (r:Nat):¬Palindrome (num (w9 r)):=by
 obtain ⟨hb,hf⟩:=w9_full r
 have h1:=n9 r
 have h2:=b9 r
 have hp:=Pbound r
 intro h
 change reverse10 (num (w9 r))=num (w9 r) at h
 rw [actual_reverse _ hb hf] at h
 omega

theorem safe_Y (r:Nat):¬Palindrome (num (wY r)):=by
 obtain ⟨hb,hf⟩:=wY_full r
 have h1:=nY r
 have h2:=bY r
 have hp:=Pbound r
 have h3:P r≤P r*P r:=Nat.le_mul_of_pos_right _ (by omega)
 intro h
 change reverse10 (num (wY r))=num (wY r) at h
 rw [actual_reverse _ hb hf] at h
 omega

theorem safe_target (r:Nat):¬Palindrome (num (wc r 88)):=by
 obtain ⟨hb,hf⟩:=wc_full r 88 (Or.inr (Or.inr (Or.inr rfl)))
 have hp:=Pbound r
 have hx:=Xpos r
 have hP:=Psplit r
 have hmod:P r%1000=0:=by rw [hP,Nat.mul_mod];simp
 have hz:P r-22=1000*(X r-1)+978:=by
  have h:=congrArg (fun n:Nat=>1000*n) (Nat.sub_add_cancel (show 1≤X r by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h
  omega
 have hn:num (wc r 88)%1000=978:=by
  simp only [wc,num,Nat.mul_zero,Nat.add_zero,Nat.reduceSub,Nat.reduceMul]
  change (P r-22+P r*(131+P r*880))%1000=978
  rw [hz,Nat.add_mod,Nat.mul_mod,hmod]
  simp
 have hB:backwards (wc r 88)%1000=88:=by
  simp only [wc,backwards,scale,Nat.mul_one,Nat.zero_add,Nat.reduceSub,Nat.reduceMul,
   show paddedReverse 3 880=88 by decide,Nat.one_mul,Nat.reducePow]
  change (88+1000*paddedReverse (m r) 131+P r*1000*paddedReverse (m r) (P r-22))%1000=88
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.mod_mod]
  simp
 intro h
 change reverse10 (num (wc r 88))=num (wc r 88) at h
 rw [actual_reverse _ hb hf] at h
 have hh:=congrArg (fun n:Nat=>n%1000) h
 change backwards (wc r 88)%1000=num (wc r 88)%1000 at hh
 rw [hB,hn] at hh
 omega

theorem common (r:Nat):
 step (step (9*((P r-1)*M r)))=step (step (step (step (step (M r*M r))))):=by
 rw [←nine_eq,step_9,step_Y,←diag_eq,step_d,step_S,step_c _ 11 (Or.inl rfl)]
 change num (wc r 88)=step (step (num (wc r 22)))
 rw [step_c _ 22 (Or.inr (Or.inl rfl))]
 change num (wc r 88)=step (num (wc r 44))
 rw [step_c _ 44 (Or.inr (Or.inr rfl))]

theorem all_safe (r:Nat):
 ¬Palindrome (num (wd r)) ∧ ¬Palindrome (num (wS r)) ∧
 ¬Palindrome (num (wc r 11)) ∧ ¬Palindrome (num (wc r 22)) ∧
 ¬Palindrome (num (wc r 44)) ∧ ¬Palindrome (num (wc r 88)) ∧
 ¬Palindrome (num (w9 r)) ∧ ¬Palindrome (num (wY r)) :=
 ⟨safe_d r,safe_S r,safe_c r 11 (Or.inl rfl),safe_c r 22 (Or.inr (Or.inl rfl)),
  safe_c r 44 (Or.inr (Or.inr rfl)),safe_target r,safe_9 r,safe_Y r⟩

def D (b:Nat):Nat:=(10^(b+1)-1)*(10^(b+1)-1)
def A (b:Nat):Nat:=9*((10^b-1)*(10^(b+1)-1))

theorem general_common (b:Nat)(hb:2≤b):
 step (step (A b))=step (step (step (step (step (D b))))):=by
 by_cases he:b=2
 · subst b
   decide
 · let r:=b-3
   have h:b=m r:=by unfold m r;omega
   rw [h]
   unfold A D
   rw [Hsplit]
   change step (step (9*((P r-1)*M r)))=step (step (step (step (step (M r*M r)))))
   exact common r

theorem general_safe (b:Nat)(hb:2≤b):
 ¬Palindrome (A b) ∧ ¬Palindrome (step (A b)) ∧ ¬Palindrome (step (step (A b))) ∧
 ¬Palindrome (D b) ∧ ¬Palindrome (step (D b)) ∧ ¬Palindrome (step (step (D b))) ∧
 ¬Palindrome (step (step (step (D b)))) ∧ ¬Palindrome (step (step (step (step (D b))))) ∧
 ¬Palindrome (step (step (step (step (step (D b)))))):=by
 by_cases he:b=2
 · subst b
   decide
 · let r:=b-3
   have h:b=m r:=by unfold m r;omega
   rw [h]
   have hA:A (m r)=num (w9 r):=by unfold A;rw [Hsplit];exact (nine_eq r).symm
   have hD:D (m r)=num (wd r):=by unfold D;rw [Hsplit];exact (diag_eq r).symm
   rw [hA,hD,step_9,step_Y,step_d,step_S,step_c _ 11 (Or.inl rfl)]
   change ¬Palindrome (num (w9 r)) ∧ ¬Palindrome (num (wY r)) ∧ ¬Palindrome (num (wc r 88)) ∧
    ¬Palindrome (num (wd r)) ∧ ¬Palindrome (num (wS r)) ∧ ¬Palindrome (num (wc r 11)) ∧
    ¬Palindrome (num (wc r 22)) ∧ ¬Palindrome (step (num (wc r 22))) ∧
    ¬Palindrome (step (step (num (wc r 22))))
   rw [step_c _ 22 (Or.inr (Or.inl rfl))]
   change ¬Palindrome (num (w9 r)) ∧ ¬Palindrome (num (wY r)) ∧ ¬Palindrome (num (wc r 88)) ∧
    ¬Palindrome (num (wd r)) ∧ ¬Palindrome (num (wS r)) ∧ ¬Palindrome (num (wc r 11)) ∧
    ¬Palindrome (num (wc r 22)) ∧ ¬Palindrome (num (wc r 44)) ∧ ¬Palindrome (step (num (wc r 44)))
   rw [step_c _ 44 (Or.inr (Or.inr rfl))]
   exact ⟨safe_9 r,safe_Y r,safe_target r,safe_d r,safe_S r,safe_c r 11 (Or.inl rfl),
     safe_c r 22 (Or.inr (Or.inl rfl)),safe_c r 44 (Or.inr (Or.inr rfl)),safe_target r⟩

#print axioms general_common
#print axioms general_safe
#print axioms common
#print axioms all_safe
#print axioms step_d
#print axioms step_S
#print axioms step_c
#print axioms step_9
#print axioms step_Y
#print axioms diag_eq
#print axioms nine_eq
end Fusion196.ScaledAdjacentDiagonal
