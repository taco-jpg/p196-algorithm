import IndependentGapRankRelay
import DerivativeNumericAdapter
import P196.Foundations.SafeComponent

namespace Fusion196.PlusCyclotomicCrossSign
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity
open Fusion196.CompressedRankBridge
open Fusion196.DerivativeNumericAdapter (connected_of_same_next)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 200000

def X (j:Nat):=10^(j+2)
def Q (j:Nat):=X j^3
def Vword (j A:Nat):List Block:=[(j+2,X j-1),(j+2,A),(j+2,X j-1)]
def V (j A:Nat):=num (Vword j A)
def VR (j A:Nat):=V j (paddedReverse (j+2) A)
def source (j A:Nat):=(Q j+1)*V j A
def overlapWord (j:Nat):List Block:=[
  (j+2,X j-2),(j+2,0),(j+2,X j-1),(j+2,X j-1),
  (j+2,0),(j+2,X j-1),(1,1)]
def targetWord (j:Nat):List Block:=[
  (j+2,X j-11),(j+2,10),(j+2,X j-11),(j+2,X j-1),
  (j+2,10),(j+2,X j-11),(2,10)]
def overlap (j:Nat):=num (overlapWord j)
def target (j:Nat):=num (targetWord j)
def minusCapWord (j:Nat):List Block:=[(j+2,10),(j+2,X j-22),(2,10)]
def capD (j:Nat):=num (minusCapWord j)
def minusSource (j:Nat):=(X j^4-1)*(capD j+1)

private theorem xpos (j:Nat):0<X j:=Nat.pow_pos (by decide)
private theorem xge (j:Nat):100≤X j:=by unfold X;exact Nat.pow_le_pow_right (by decide:0<10) (show 2≤j+2 by omega)
private theorem qpower (j:Nat):Q j=10^(3*(j+2)):=by
  unfold Q X
  rw [←Nat.pow_mul]
  congr 1
  omega

private theorem Xmul (j i:Nat):X j^i*X j=X j^(i+1):=by rw [Nat.pow_succ]
private theorem pow_balance (j i c:Nat) (h:c≤X j):
    X j^i*(X j-c)+c*X j^i=X j^(i+1):=by
  rw [Nat.mul_comm c (X j^i),←Nat.mul_add,Nat.sub_add_cancel h,Nat.pow_succ]
private theorem Vbounded (j A:Nat) (hA:A<X j):Bounded (Vword j A):=by
  have h:=xpos j
  exact ⟨by change X j-1<X j;omega,hA,by change X j-1<X j;omega,True.intro⟩
private theorem Vfull (j A:Nat) (hA:A<X j):Full (Vword j A):=by
  have h:=xge j
  refine full_cons _ _ _ (by change X j-1<X j;omega) (full_cons _ _ _ hA ?_)
  have hp:X j=10*10^(j+1):=by unfold X;rw [Nat.pow_succ];ac_rfl
  exact full_single (j+2) (X j-1) (by omega) (by rw [show j+2-1=j+1 by omega,hp];have z:0<10^(j+1):=Nat.pow_pos (by decide);omega) (by change X j-1<X j;omega)
private theorem Vwidth (j A:Nat):width (Vword j A)=3*(j+2):=by simp [Vword,width];omega
private theorem Vnum (j A:Nat):V j A=(X j-1)*X j^2+A*X j+(X j-1):=by
  unfold V Vword
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
  change X j-1+(X j*A+X j*(X j*(X j-1)))=_
  rw [show X j^2=X j*X j by simp [Nat.pow_succ]]
  ac_rfl
private theorem Vreverse (j A:Nat) (hA:A<X j):
    paddedReverse (3*(j+2)) (V j A)=VR j A:=by
  unfold VR
  have hr:=padded_num (Vword j A) (Vbounded j A hA)
  rw [Vwidth] at hr
  unfold V at *
  rw [hr]
  simp only [Vword,backwards,scale,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,
    reverse_nines,Nat.mul_one,Nat.one_mul]
  rw [show paddedReverse (j+2) (X j-1)=X j-1 by unfold X;exact reverse_nines (j+2)]
  simp only [Nat.mul_add]
  ac_rfl

private theorem source_reverse (j A:Nat) (hA:A<X j):
    reverse10 (source j A)=(Q j+1)*VR j A:=by
  have hf:=Vfull j A hA
  unfold Full at hf
  rw [Vwidth] at hf
  have hv:Full [(3*(j+2),V j A)]:=full_single _ _ hf.1 hf.2.1 hf.2.2
  have hB:Bounded [(3*(j+2),V j A),(3*(j+2),V j A)]:=⟨hf.2.2,hf.2.2,True.intro⟩
  have hF:=full_cons _ _ _ hf.2.2 hv
  have hN:num [(3*(j+2),V j A),(3*(j+2),V j A)]=source j A:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,source,qpower,Nat.add_mul,Nat.one_mul];ac_rfl
  have hR:=actual_reverse _ hB hF
  rw [hN] at hR
  simp only [backwards,scale,Nat.mul_one,Nat.zero_add,Vreverse j A hA] at hR
  rw [hR,qpower,Nat.add_mul,Nat.one_mul]
  ac_rfl
private theorem source_safe (j A:Nat) (hA:A<X j)
    (hanti:A+paddedReverse (j+2) A=X j-1):¬Palindrome (source j A):=by
  intro hp
  unfold Palindrome at hp
  rw [source_reverse j A hA,source] at hp
  have he:=Nat.eq_of_mul_eq_mul_left (show 0<Q j+1 by omega) hp
  unfold VR at he
  rw [Vnum,Vnum] at he
  have hmul:paddedReverse (j+2) A*X j=A*X j:=by omega
  have hEq:=Nat.eq_of_mul_eq_mul_right (xpos j) hmul
  rw [hEq] at hanti
  have hh:X j=10*10^(j+1):=by unfold X;rw [Nat.pow_succ];ac_rfl
  rw [hh] at hanti
  omega
private theorem source_balance (j A:Nat) (hanti:A+paddedReverse (j+2) A=X j-1):
    V j A+VR j A+X j^2+2=2*X j^3+X j:=by
  have hx:=xge j
  have hb:=pow_balance j 2 1 (by omega)
  have hc:=pow_balance j 1 1 (by omega)
  have ha:=congrArg (fun z=>z*X j) hanti
  simp only [Nat.add_mul] at ha
  unfold VR
  rw [Vnum,Vnum]
  rw [show (X j-1)*X j^2=X j^2*(X j-1) by ac_rfl] 
  simp only [Nat.pow_one,Nat.one_mul,show (1+1:Nat)=2 by decide,show (2+1:Nat)=3 by decide] at hc hb
  rw [show X j* (X j-1)=(X j-1)*X j by ac_rfl] at hc
  omega

private theorem overlapBound (j:Nat):Bounded (overlapWord j):=by
  have h:=xge j
  change X j-2<X j ∧ 0<X j ∧ X j-1<X j ∧ X j-1<X j ∧ 0<X j ∧ X j-1<X j ∧ 1<10 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by decide,True.intro⟩
private theorem targetBound (j:Nat):Bounded (targetWord j):=by
  have h:=xge j
  change X j-11<X j ∧ 10<X j ∧ X j-11<X j ∧ X j-1<X j ∧ 10<X j ∧ X j-11<X j ∧ 10<100 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by decide,True.intro⟩
private theorem overlapFull (j:Nat):Full (overlapWord j):=by
  have h:=xge j
  exact full_cons _ _ _ (by change X j-2<X j;omega)
    (full_cons _ _ _ (by change 0<X j;omega)
    (full_cons _ _ _ (by change X j-1<X j;omega)
    (full_cons _ _ _ (by change X j-1<X j;omega)
    (full_cons _ _ _ (by change 0<X j;omega)
    (full_cons _ _ _ (by change X j-1<X j;omega)
    (full_single 1 1 (by decide) (by decide) (by decide)))))))
private theorem targetFull (j:Nat):Full (targetWord j):=by
  have h:=xge j
  exact full_cons _ _ _ (by change X j-11<X j;omega)
    (full_cons _ _ _ (by change 10<X j;omega)
    (full_cons _ _ _ (by change X j-11<X j;omega)
    (full_cons _ _ _ (by change X j-1<X j;omega)
    (full_cons _ _ _ (by change 10<X j;omega)
    (full_cons _ _ _ (by change X j-11<X j;omega)
    (full_single 2 10 (by decide) (by decide) (by decide)))))))

private theorem overlap_expr (j:Nat):
    overlap j=X j^6+X j^5*(X j-1)+X j^3*(X j-1)+X j^2*(X j-1)+(X j-2):=by
  unfold overlap overlapWord
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one]
  simp only [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one],
    show X j^3=X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^4=X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^5=X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^6=X j*X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
  ac_rfl
private theorem target_expr (j:Nat):
    target j=10*X j^6+X j^5*(X j-11)+10*X j^4+X j^3*(X j-1)+X j^2*(X j-11)+10*X j+(X j-11):=by
  unfold target targetWord
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.mul_one]
  simp only [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one],
    show X j^3=X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^4=X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^5=X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^6=X j*X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
  simp only [X]
  ac_rfl

private theorem overlap_balance (j:Nat):
    overlap j+X j^5+X j^2+2=2*X j^6+X j^4+X j:=by
  have h:=xge j
  have h2:=pow_balance j 2 1 (by omega)
  have h3:=pow_balance j 3 1 (by omega)
  have h5:=pow_balance j 5 1 (by omega)
  simp only [show (2+1:Nat)=3 by decide,show (3+1:Nat)=4 by decide,show (5+1:Nat)=6 by decide,Nat.one_mul] at h2 h3 h5
  rw [overlap_expr];omega
private theorem target_balance (j:Nat):
    target j+11*X j^5+11*X j^2+11=11*X j^6+11*X j^4+11*X j:=by
  have h:=xge j
  have h2:=pow_balance j 2 11 (by omega)
  have h3:=pow_balance j 3 1 (by omega)
  have h5:=pow_balance j 5 11 (by omega)
  simp only [show (2+1:Nat)=3 by decide,show (3+1:Nat)=4 by decide,show (5+1:Nat)=6 by decide,Nat.one_mul] at h2 h3 h5
  rw [target_expr];omega

private theorem rev10pad (j:Nat):paddedReverse (j+2) 10=10^j:=by
  have he:=reverse_high_zeros 2 j 10 (by decide)
  rw [show paddedReverse 2 10=1 by decide +kernel,Nat.mul_one] at he
  simpa [Nat.add_comm] using he
private theorem rev2_balance (j:Nat):10*paddedReverse (j+2) (X j-2)+10=9*X j:=by
  have h:=xge j
  have he:=reverse_complement (j+2) 1 (by change 1<X j;omega)
  have h1:=reverse_high_zeros 1 (j+1) 1 (by decide)
  rw [show paddedReverse 1 1=1 by decide +kernel,Nat.mul_one,show 1+(j+1)=j+2 by omega] at h1
  change paddedReverse (j+2) (X j-1-1)+paddedReverse (j+2) 1+1=X j at he
  rw [show X j-1-1=X j-2 by omega,h1] at he
  have hm:=congrArg (fun z=>10*z) he
  simp only [Nat.mul_add,Nat.mul_one] at hm
  have hx:X j=10*10^(j+1):=by unfold X;rw [Nat.pow_succ];ac_rfl
  omega
private theorem rev11_balance (j:Nat):100*paddedReverse (j+2) (X j-11)+100=99*X j:=by
  have h:=xge j
  have he:=reverse_complement (j+2) 10 (by change 10<X j;omega)
  change paddedReverse (j+2) (X j-1-10)+paddedReverse (j+2) 10+1=X j at he
  rw [show X j-1-10=X j-11 by omega,rev10pad] at he
  have hm:=congrArg (fun z=>100*z) he
  simp only [Nat.mul_add,Nat.mul_one] at hm
  have hx:X j=100*10^j:=by unfold X;rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm]
  omega
private theorem x100 (j:Nat):X j=100*10^j:=by
  unfold X
  rw [Nat.pow_add,show (10:Nat)^2=100 by decide,Nat.mul_comm]
private theorem overlap_rev_expr (j:Nat):backwards (overlapWord j)=
    1+10*(X j-1)+10*X j^2*(X j-1)+10*X j^3*(X j-1)+10*X j^5*paddedReverse (j+2) (X j-2):=by
  unfold overlapWord
  simp only [backwards,scale,reverse_zero,reverse_nines,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.one_mul,
    show paddedReverse 1 1=1 by decide +kernel]
  simp only [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one],
    show X j^3=X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^4=X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^5=X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^6=X j*X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
  simp only [X,reverse_nines]
  ac_rfl
private theorem target_rev_expr (j:Nat):backwards (targetWord j)=
    1+100*paddedReverse (j+2) (X j-11)+100*X j*10^j+100*X j^2*(X j-1)+
    100*X j^3*paddedReverse (j+2) (X j-11)+100*X j^4*10^j+
    100*X j^5*paddedReverse (j+2) (X j-11):=by
  unfold targetWord
  simp only [backwards,scale,reverse_zero,reverse_nines,rev10pad,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.one_mul,
    show paddedReverse 2 10=1 by decide +kernel,show (10:Nat)^2=100 by decide]
  simp only [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one],
    show X j^3=X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^4=X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^5=X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one],
    show X j^6=X j*X j*X j*X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
  simp only [X,reverse_nines]
  ac_rfl
private theorem overlap_rev_balance (j:Nat):
    backwards (overlapWord j)+10*X j^5+10*X j^2+9=9*X j^6+10*X j^4+10*X j:=by
  have h:=xge j
  have h2:=congrArg (fun z=>10*z) (pow_balance j 2 1 (by omega))
  have h3:=congrArg (fun z=>10*z) (pow_balance j 3 1 (by omega))
  have h5:=congrArg (fun z=>X j^5*z) (rev2_balance j)
  simp only [Nat.mul_add,Nat.one_mul] at h2 h3 h5
  rw [show X j^5*(10*paddedReverse (j+2) (X j-2))=10*X j^5*paddedReverse (j+2) (X j-2) by ac_rfl,
    Nat.mul_comm (X j^5) 10,
    show X j^5*(9*X j)=9*X j^6 by rw [←Xmul j 5];ac_rfl] at h5
  have he:=congrArg (fun z=>10*z) (Nat.sub_add_cancel (show 1≤X j by omega))
  simp only [Nat.mul_add,Nat.mul_one] at he
  simp only [←Nat.mul_assoc,show (2+1:Nat)=3 by decide,show (3+1:Nat)=4 by decide] at h2 h3
  rw [overlap_rev_expr];omega
private theorem target_rev_balance (j:Nat):
    backwards (targetWord j)+99*X j^5+99*X j^2+99=99*X j^6+99*X j^4+99*X j:=by
  have h:=xge j
  have h2:=congrArg (fun z=>100*z) (pow_balance j 2 1 (by omega))
  have h3:=congrArg (fun z=>X j^3*z) (rev11_balance j)
  have h5:=congrArg (fun z=>X j^5*z) (rev11_balance j)
  simp only [Nat.mul_add,Nat.one_mul] at h2 h3 h5
  rw [show X j^3*(100*paddedReverse (j+2) (X j-11))=100*X j^3*paddedReverse (j+2) (X j-11) by ac_rfl,
    Nat.mul_comm (X j^3) 100,
    show X j^3*(99*X j)=99*X j^4 by rw [←Xmul j 3];ac_rfl] at h3
  rw [show X j^5*(100*paddedReverse (j+2) (X j-11))=100*X j^5*paddedReverse (j+2) (X j-11) by ac_rfl,
    Nat.mul_comm (X j^5) 100,
    show X j^5*(99*X j)=99*X j^6 by rw [←Xmul j 5];ac_rfl] at h5
  have he:=rev11_balance j
  simp only [←Nat.mul_assoc,show (2+1:Nat)=3 by decide] at h2
  rw [target_rev_expr,
    show 100*X j*10^j=X j^2 by
      calc
        _=X j*(100*10^j):=by ac_rfl
        _=X j*X j:=by rw [←x100 j]
        _=_:=by rw [Nat.pow_succ,Nat.pow_one],
    show 100*X j^4*10^j=X j^5 by
      calc
        _=X j^4*(100*10^j):=by ac_rfl
        _=X j^4*X j:=by rw [←x100 j]
        _=_:=Xmul j 4]
  omega

theorem step_source (j A:Nat) (hA:A<X j) (hanti:A+paddedReverse (j+2) A=X j-1):
    step (source j A)=overlap j:=by
  rw [step,source_reverse j A hA,source,←Nat.mul_add]
  have hs:=source_balance j A hanti
  have hm:=congrArg (fun z=>(Q j+1)*z) hs
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at hm
  unfold Q at hm
  rw [show X j^3*X j^2=X j^5 by rw [←Nat.pow_add],
    show X j^3*(2*X j^3)=2*X j^6 by rw [←Nat.mul_assoc,Nat.mul_comm (X j^3) 2,Nat.mul_assoc,←Nat.pow_add],
    show X j^3*X j=X j^4 by exact Xmul j 3,
    show X j^3*2=2*X j^3 by ac_rfl] at hm
  have h:=overlap_balance j
  change (X j^3+1)*(V j A+VR j A)=overlap j
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  omega

theorem step_overlap (j:Nat):step (overlap j)=target j:=by
  unfold overlap
  rw [step,actual_reverse _ (overlapBound j) (overlapFull j)]
  have h1:=overlap_balance j
  have h2:=overlap_rev_balance j
  have h3:=target_balance j
  unfold overlap at h1
  omega
theorem reverse_target (j:Nat):reverse10 (target j)=9*target j:=by
  unfold target
  rw [actual_reverse _ (targetBound j) (targetFull j)]
  have h1:=target_balance j
  have h2:=target_rev_balance j
  unfold target at h1
  omega
theorem safe_overlap (j:Nat):¬Palindrome (overlap j):=by
  intro hp
  unfold Palindrome overlap at hp
  rw [actual_reverse _ (overlapBound j) (overlapFull j)] at hp
  have h1:=overlap_balance j
  have h2:=overlap_rev_balance j
  unfold overlap at h1
  have h:=xge j
  have hb:X j^5≤X j^6:=by rw [Nat.pow_succ];simpa using Nat.mul_le_mul_left (X j^5) (show 1≤X j by omega)
  have hc:X j^2≤X j^4:=Nat.pow_le_pow_right (by omega) (by decide)
  have hp:9*X j^5≤X j^6:=by rw [←Xmul j 5,Nat.mul_comm (X j^5) (X j)];exact Nat.mul_le_mul_right _ (by omega)
  omega
theorem safe_target (j:Nat):¬Palindrome (target j):=by
  intro hp
  unfold Palindrome at hp
  rw [reverse_target] at hp
  have hf:10^(width (targetWord j)-1)≤num (targetWord j):=(targetFull j).2.1
  unfold target at hp
  have h:0<10^(width (targetWord j)-1):=Nat.pow_pos (by decide)
  omega

private theorem capBound (j:Nat):Bounded (minusCapWord j):=by
  have h:=xge j
  exact ⟨by change 10<X j;omega,by change X j-22<X j;omega,by decide,True.intro⟩
private theorem capFull (j:Nat):Full (minusCapWord j):=by
  have h:=xge j
  exact full_cons _ _ _ (by change 10<X j;omega)
    (full_cons _ _ _ (by change X j-22<X j;omega) (full_single 2 10 (by decide) (by decide) (by decide)))
private theorem capWidth (j:Nat):width (minusCapWord j)=2*(j+2)+2:=by simp [minusCapWord,width];omega
private theorem capNum (j:Nat):capD j=10*X j^2+X j*(X j-22)+10:=by
  unfold capD minusCapWord
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
  rw [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one]]
  simp only [X]
  ac_rfl
private theorem capBalance (j:Nat):capD j+22*X j=11*X j^2+10:=by
  have h:=xge j
  have hp:=pow_balance j 1 22 (by omega)
  simp only [Nat.pow_one,show (1+1:Nat)=2 by decide] at hp
  rw [capNum]
  omega
private theorem capProduct (j:Nat):capD j+1=11*(X j-1)^2:=by
  have h := xge j
  have hb:=pow_balance j 1 1 (by omega)
  simp only [Nat.pow_one,Nat.one_mul,show (1+1:Nat)=2 by decide] at hb
  have hs:=congrArg (fun z=>z*(X j-1)) (Nat.sub_add_cancel (show 1≤X j by omega))
  simp only [Nat.add_mul,Nat.one_mul] at hs
  rw [show (X j-1)^2=(X j-1)*(X j-1) by rw [Nat.pow_succ,Nat.pow_one]]
  have he:=capBalance j
  omega
private theorem rev22_balance (j:Nat):100*paddedReverse (j+2) (X j-22)+100+12*X j=100*X j:=by
  have h:=xge j
  have hr:=reverse_high_zeros 2 j 21 (by decide)
  rw [show paddedReverse 2 21=12 by decide +kernel,show 2+j=j+2 by omega] at hr
  have hc:=reverse_complement (j+2) 21 (by change 21<X j;omega)
  change paddedReverse (j+2) (X j-1-21)+paddedReverse (j+2) 21+1=X j at hc
  rw [show X j-1-21=X j-22 by omega,hr] at hc
  have hm:=congrArg (fun z=>100*z) hc
  simp only [Nat.mul_add,Nat.mul_one] at hm
  rw [show 100*(10^j*12)=12*X j by rw [x100];ac_rfl] at hm
  omega
private theorem capRevExpr (j:Nat):paddedReverse (2*(j+2)+2) (capD j)=
    1+100*paddedReverse (j+2) (X j-22)+100*X j*10^j:=by
  have h:=padded_num (minusCapWord j) (capBound j)
  rw [capWidth] at h
  unfold capD
  rw [h]
  simp only [minusCapWord,backwards,scale,rev10pad,Nat.zero_add,Nat.mul_one,Nat.one_mul,
    show paddedReverse 2 10=1 by decide +kernel,show (10:Nat)^2=100 by decide]
  simp only [X]
  ac_rfl
private theorem capRevBalance (j:Nat):
    paddedReverse (2*(j+2)+2) (capD j)+99=X j^2+88*X j:=by
  have h:=rev22_balance j
  rw [capRevExpr,show 100*X j*10^j=X j^2 by
    calc
      _=X j*(100*10^j):=by ac_rfl
      _=X j*X j:=by rw [←x100 j]
      _=_:=by rw [Nat.pow_succ,Nat.pow_one]]
  omega
private theorem capSum (j:Nat):
    capD j+1+(10^(2*(j+2)+2)-paddedReverse (2*(j+2)+2) (capD j))=
      110*(X j^2-X j+1):=by
  have h:=xge j
  have h1:=capBalance j
  have h2:=capRevBalance j
  have h3: X j≤X j^2:=by rw [Nat.pow_succ,Nat.pow_one];simpa using Nat.mul_le_mul_left (X j) (show 1≤X j by omega)
  have h4:=paddedReverse_lt (2*(j+2)+2) (capD j)
  have hp:10^(2*(j+2)+2)=100*X j^2:=by
    unfold X
    rw [Nat.pow_add,show (10:Nat)^2=100 by decide,←Nat.pow_mul,show (j+2)*2=2*(j+2) by omega,Nat.mul_comm]
  rw [hp] at *
  omega
private theorem minusFactorStep (j:Nat):step (minusSource j)=(X j^4-1)*(110*(X j^2-X j+1)):=by
  let d:=2*(j+2)+2
  let e:=2*(j+2)-2
  have hD:=capFull j
  have hcap:10^(d-1)≤capD j ∧ capD j<10^d:=by
    unfold Full at hD
    rw [capWidth] at hD
    exact hD.2
  have hpow:10^(d+e)=X j^4:=by
    unfold d e X
    rw [←Nat.pow_mul]
    congr 1
    omega
  have hDhi:capD j+1<10^(d+e):=by
    have h1:10^(d+1)≤10^(d+e):=Nat.pow_le_pow_right (by decide:0<10) (by unfold d e;omega)
    rw [Nat.pow_succ] at h1
    have hpos:0<10^d:=Nat.pow_pos (by decide)
    omega
  have he:=Fusion196.IndependentGapRankRelay.reverse_factor d e (capD j+1) (by unfold d;omega)
    (by omega) hDhi (by simpa only [Nat.add_sub_cancel] using hcap.1)
    (by simpa only [Nat.add_sub_cancel] using hcap.2)
  rw [show capD j+1-1=capD j by omega,hpow] at he
  unfold minusSource
  rw [step,he,←Nat.mul_add]
  exact congrArg (fun z=>(X j^4-1)*z) (capSum j)
private theorem skewProdBalance (j:Nat):
    (X j^4-1)*(X j^2-X j+1)+X j^5+X j^2+1=X j^6+X j^4+X j:=by
  let C:=X j^2-X j+1
  have h:=xge j
  have h1:X j≤X j^2:=by rw [Nat.pow_succ,Nat.pow_one];simpa using Nat.mul_le_mul_left (X j) (show 1≤X j by omega)
  have hc:C+X j=X j^2+1:=by unfold C;omega
  have hp:1≤X j^4:=Nat.pow_pos (by omega)
  have hb:=congrArg (fun z=>X j^4*z) hc
  simp only [Nat.mul_add,Nat.mul_one] at hb
  rw [show X j^4*X j=X j^5 by exact Xmul j 4,
      show X j^4*X j^2=X j^6 by rw [←Nat.pow_add]] at hb
  have he:=congrArg (fun z=>z*C) (Nat.sub_add_cancel hp)
  simp only [Nat.add_mul,Nat.one_mul] at he
  change (X j^4-1)*C+X j^5+X j^2+1=X j^6+X j^4+X j
  omega
private theorem scaled_skew_balance (j a:Nat):
    a*((X j^4-1)*(X j^2-X j+1))+a*X j^5+a*X j^2+a=
      a*X j^6+a*X j^4+a*X j := by
  calc
    _=a*((X j^4-1)*(X j^2-X j+1)+X j^5+X j^2+1):=by simp only [Nat.mul_add,Nat.mul_one]
    _=a*(X j^6+X j^4+X j):=congrArg (fun z=>a*z) (skewProdBalance j)
    _=_:=by simp only [Nat.mul_add]
theorem step_minus (j:Nat):step (minusSource j)=10*target j:=by
  rw [minusFactorStep]
  have h1:=scaled_skew_balance j 110
  have h2:=congrArg (fun z=>10*z) (target_balance j)
  simp only [Nat.mul_add] at h2
  simp only [←Nat.mul_assoc] at h2
  change 10*target j+110*X j^5+110*X j^2+110=110*X j^6+110*X j^4+110*X j at h2
  rw [show (X j^4-1)*(110*(X j^2-X j+1))=110*((X j^4-1)*(X j^2-X j+1)) by ac_rfl]
  omega
theorem safe_minus (j:Nat):¬Palindrome (minusSource j):=by
  intro hp
  unfold Palindrome at hp
  have hs:=minusFactorStep j
  unfold step at hs
  rw [hp] at hs
  unfold minusSource at hs
  rw [←Nat.mul_add] at hs
  have h:=xge j
  have hp:0<X j^4-1:=by
    have hb:(X j)^1≤X j^4:=Nat.pow_le_pow_right (by omega) (by decide)
    simp only [Nat.pow_one] at hb
    omega
  have he:=Nat.eq_of_mul_eq_mul_left hp hs
  have hc:=capBalance j
  have hsq:X j≤X j^2:=by rw [Nat.pow_succ,Nat.pow_one];simpa using Nat.mul_le_mul_left (X j) (show 1≤X j by omega)
  omega

private theorem diff_squares (Z:Nat) (h:0<Z):
    (Z-1)*(Z+1)=Z^2-1:=by
  have he:=congrArg (fun z=>z*(Z+1)) (Nat.sub_add_cancel (show 1≤Z by omega))
  change (Z-1+1)*(Z+1)=Z*(Z+1) at he
  simp only [Nat.add_mul,Nat.one_mul] at he
  rw [Nat.mul_add Z Z 1,Nat.mul_one] at he
  rw [show Z^2=Z*Z by rw [Nat.pow_succ,Nat.pow_one]]
  omega
private theorem phi6_factor (j:Nat):(X j+1)*(X j^2-X j+1)=X j^3+1:=by
  let C:=X j^2-X j+1
  have h:=xge j
  have h1:X j≤X j^2:=by rw [Nat.pow_succ,Nat.pow_one];simpa using Nat.mul_le_mul_left (X j) (show 1≤X j by omega)
  have hc:C+X j=X j^2+1:=by unfold C;omega
  have he:=congrArg (fun z=>X j*z) hc
  simp only [Nat.mul_add,Nat.mul_one] at he
  rw [show X j*X j^2=X j^3 by rw [Nat.mul_comm];exact Xmul j 2,
      show X j*X j=X j^2 by rw [Nat.pow_succ,Nat.pow_one]] at he
  change (X j+1)*C=X j^3+1
  rw [Nat.add_mul,Nat.one_mul]
  omega
private theorem quad_factor (j:Nat):(X j-1)*(X j+1)*(X j^2+1)=X j^4-1:=by
  rw [diff_squares _ (xpos j),diff_squares _ (Nat.pow_pos (xpos j))]
  congr 1
  rw [←Nat.pow_mul]

theorem target_plus_form (j:Nat):target j=11*(X j-1)*(X j^2+1)*(X j^3+1):=by
  have h1:=scaled_skew_balance j 11
  have h2:=target_balance j
  have h3:target j=11*((X j^4-1)*(X j^2-X j+1)):=by omega
  rw [h3,←quad_factor j,←phi6_factor j]
  ac_rfl
theorem minus_form (j:Nat):minusSource j=11*(X j^4-1)*(X j-1)^2:=by
  unfold minusSource
  rw [capProduct]
  ac_rfl

theorem source_widths (j A:Nat) (hA:A<X j):
    10^(6*(j+2)-1)≤source j A ∧ source j A<10^(6*(j+2)) ∧
    10^(6*(j+2))≤overlap j ∧ overlap j<10^(6*(j+2)+1) ∧
    10^(6*(j+2)+1)≤target j ∧ target j<10^(6*(j+2)+2) := by
  have hv:=Vfull j A hA
  unfold Full at hv
  rw [Vwidth] at hv
  have h1:Full [(3*(j+2),V j A),(3*(j+2),V j A)]:=full_cons _ _ _ hv.2.2 (full_single _ _ hv.1 hv.2.1 hv.2.2)
  have hN:num [(3*(j+2),V j A),(3*(j+2),V j A)]=source j A:=by
    simp only [num,Nat.mul_zero,Nat.add_zero,source,qpower,Nat.add_mul,Nat.one_mul];ac_rfl
  unfold Full at h1
  rw [hN,show width [(3*(j+2),V j A),(3*(j+2),V j A)]=6*(j+2) by simp [width];omega] at h1
  have h2:=overlapFull j
  have h3:=targetFull j
  unfold Full at h2 h3
  rw [show width (overlapWord j)=6*(j+2)+1 by simp [overlapWord,width];omega] at h2
  rw [show width (targetWord j)=6*(j+2)+2 by simp [targetWord,width];omega] at h3
  exact ⟨h1.2.1,h1.2.2,by simpa only [show 6*(j+2)+1-1=6*(j+2) by omega] using h2.2.1,h2.2.2,
    by simpa only [show 6*(j+2)+2-1=6*(j+2)+1 by omega] using h3.2.1,h3.2.2⟩

/-- Actual finite cross-sign component edge. No return to the source
family at larger precision is asserted. -/
theorem component_edge (j A:Nat) (hA:A<X j) (hanti:A+paddedReverse (j+2) A=X j-1):
    step (source j A)=overlap j ∧ step (overlap j)=target j ∧
    step (target j)=10*target j ∧ step (minusSource j)=10*target j ∧
    ¬Palindrome (source j A) ∧ ¬Palindrome (overlap j) ∧ ¬Palindrome (target j) ∧ ¬Palindrome (minusSource j) ∧
    SafeComponent.Connected step Palindrome (source j A) (minusSource j) := by
  have h1:=step_source j A hA hanti
  have h2:=step_overlap j
  have h3:step (target j)=10*target j:=by rw [step,reverse_target];omega
  have h4:=step_minus j
  have s1:=source_safe j A hA hanti
  have s2:=safe_overlap j
  have s3:=safe_target j
  have s4:=safe_minus j
  have c1:SafeComponent.Connected step Palindrome (source j A) (overlap j):=by
    rw [←h1];exact SafeComponent.Connected.forward SafeComponent.Connected.refl s1
  have c2:SafeComponent.Connected step Palindrome (source j A) (target j):=by
    rw [←h2];exact SafeComponent.Connected.forward c1 s2
  have c3:SafeComponent.Connected step Palindrome (source j A) (step (minusSource j)):=by
    rw [h4,←h3];exact SafeComponent.Connected.forward c2 s3
  exact ⟨h1,h2,h3,h4,s1,s2,s3,s4,SafeComponent.Connected.backward c3 s4⟩

/-- Explicit anti-pal payload at every even precision: high zero half,
low all-nine half. This realizes the preceding conditional source
family, without asserting that its different parameters lie in a
single component. -/
theorem anti_payload (m:Nat) :
    let j:=2*m
    let A:=10^(m+1)-1
    A<X j ∧ A+paddedReverse (j+2) A=X j-1 := by
  let j:=2*m
  let A:=10^(m+1)-1
  have hp:0<10^(m+1):=Nat.pow_pos (by decide)
  have hX:X j=10^(m+1)*10^(m+1):=by
    unfold X j
    rw [←Nat.pow_add]
    congr 1
    omega
  have hP:10^(m+1)≤X j:=by rw [hX];simpa using Nat.mul_le_mul_left (10^(m+1)) (show 1≤10^(m+1) by omega)
  have hA:A<10^(m+1):=by unfold A;omega
  have hr:=reverse_high_zeros (m+1) (m+1) A hA
  change paddedReverse (m+1+(m+1)) A=10^(m+1)*paddedReverse (m+1) A at hr
  rw [show m+1+(m+1)=j+2 by unfold j;omega,
    show paddedReverse (m+1) A=A by unfold A;exact reverse_nines (m+1)] at hr
  change A<X j ∧ A+paddedReverse (j+2) A=X j-1
  refine ⟨Nat.lt_of_lt_of_le hA hP,?_⟩
  rw [hr,hX]
  have he:=congrArg (fun z=>10^(m+1)*z) (Nat.sub_add_cancel (show 1≤10^(m+1) by omega))
  simp only [Nat.mul_add,Nat.mul_one] at he
  unfold A at *
  omega

theorem explicit_component_family (m:Nat) :
    let j:=2*m
    let A:=10^(m+1)-1
    SafeComponent.Connected step Palindrome (source j A) (minusSource j) ∧
    ¬Palindrome (source j A) ∧ ¬Palindrome (minusSource j) := by
  obtain ⟨ha,hanti⟩:=anti_payload m
  obtain ⟨_,_,_,_,s1,_,_,s4,hc⟩:=component_edge (2*m) (10^(m+1)-1) ha hanti
  exact ⟨hc,s1,s4⟩

theorem minus_width (j:Nat):
    10^(6*(j+2)+1)≤minusSource j ∧ minusSource j<10^(6*(j+2)+2):=by
  let d:=2*(j+2)+2
  let R:=X j^4
  have hf:=capFull j
  unfold Full at hf
  rw [capWidth] at hf
  have hb:10^(d-1)≤capD j ∧ capD j<10^d:=hf.2
  have hR:10^(4*(j+2))=R:=by unfold R X;rw [←Nat.pow_mul];congr 1;omega
  have hD:capD j+1≤R:=by
    have hp:10^d≤10^(4*(j+2)):=Nat.pow_le_pow_right (by decide:0<10) (by unfold d;omega)
    rw [hR] at hp
    omega
  have hr:0<R:=Nat.pow_pos (xpos j)
  have he:minusSource j=R*capD j+(R-(capD j+1)):=by
    unfold minusSource
    change (R-1)*(capD j+1)=_
    have h1:(R-1)*(capD j+1)+(capD j+1)=R*(capD j+1):=by
      calc
        _=(R-1+1)*(capD j+1):=by rw [Nat.add_mul,Nat.one_mul]
        _=_:=by rw [Nat.sub_add_cancel (show 1≤R by omega)]
    rw [Nat.mul_add R (capD j) 1,Nat.mul_one] at h1
    have h2:R-(capD j+1)+(capD j+1)=R:=Nat.sub_add_cancel hD
    omega
  have hlo:=Nat.mul_le_mul_left R hb.1
  have hhi:=Nat.mul_le_mul_left R (show capD j+1≤10^d by omega)
  simp only [Nat.mul_add,Nat.mul_one] at hhi
  have hlp:R*10^(d-1)=10^(6*(j+2)+1):=by rw [←hR,←Nat.pow_add];congr 1;unfold d;omega
  have hhp:R*10^d=10^(6*(j+2)+2):=by rw [←hR,←Nat.pow_add];congr 1;unfold d;omega
  rw [hlp] at hlo
  rw [hhp] at hhi
  omega

/-- The same component has an actual rank-one trailing-zero Pal9
representative with symmetric nine stocks k,2k,k and zero gaps k. -/
def pal9Word (j:Nat):List Block:=[
    (j+2,X j-1),(j+2,0),(j+2,X j-1),
    (j+2,X j-1),(j+2,0),(j+2,X j-1)]
def pal9P (j:Nat):=num (pal9Word j)

private theorem pal9Bound (j:Nat):Bounded (pal9Word j):=by
  have h:=xge j
  exact ⟨by change X j-1<X j;omega,by change 0<X j;omega,
    by change X j-1<X j;omega,by change X j-1<X j;omega,
    by change 0<X j;omega,by change X j-1<X j;omega,True.intro⟩
private theorem pal9Full (j:Nat):Full (pal9Word j):=by
  have h:=xge j
  refine full_cons _ _ _ (by change X j-1<X j;omega) (full_cons _ _ _ (by change 0<X j;omega)
    (full_cons _ _ _ (by change X j-1<X j;omega) (full_cons _ _ _ (by change X j-1<X j;omega)
    (full_cons _ _ _ (by change 0<X j;omega) ?_))))
  have hp:X j=10*10^(j+1):=by unfold X;rw [Nat.pow_succ];ac_rfl
  exact full_single _ _ (by omega) (by rw [show j+2-1=j+1 by omega,hp];have z:0<10^(j+1):=Nat.pow_pos (by decide);omega) (by change X j-1<X j;omega)
private theorem pal9_value (j:Nat):pal9P j=(X j-1)*(X j^2+1)*(X j^3+1):=by
  unfold pal9P pal9Word
  simp only [num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  simp only [show X j^2=X j*X j by rw [Nat.pow_succ,Nat.pow_one],
    show X j^3=X j*X j*X j by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]]
  rw [show (X j-1)*(X j*X j)=X j*(X j*(X j-1)) by ac_rfl]
  simp only [X]
  ac_rfl
theorem pal9_pal (j:Nat):Palindrome (pal9P j):=by
  unfold Palindrome pal9P
  rw [actual_reverse _ (pal9Bound j) (pal9Full j)]
  simp only [pal9Word,backwards,scale,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.mul_add]
  simp only [X,reverse_nines,reverse_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  ac_rfl
theorem step_pal9 (j:Nat):step (10*pal9P j)=target j:=by
  let w:=(1,0)::pal9Word j
  have hb:Bounded w:=⟨by decide,pal9Bound j⟩
  have hf:Full w:=full_cons _ _ _ (by decide) (pal9Full j)
  have hn:num w=10*pal9P j:=by simp [w,num,pal9P]
  have hr:=actual_reverse w hb hf
  rw [hn] at hr
  change reverse10 (10*pal9P j)=backwards (pal9Word j)+scale (pal9Word j)*paddedReverse 1 0 at hr
  rw [reverse_zero,Nat.mul_zero,Nat.add_zero,←actual_reverse _ (pal9Bound j) (pal9Full j)] at hr
  change reverse10 (10*pal9P j)=reverse10 (pal9P j) at hr
  have hp:=pal9_pal j
  unfold Palindrome at hp
  rw [hp] at hr
  rw [step,hr,target_plus_form,show 11*(X j-1)*(X j^2+1)*(X j^3+1)=11*((X j-1)*(X j^2+1)*(X j^3+1)) by ac_rfl,←pal9_value]
  omega
theorem pal9_safe (j:Nat):¬Palindrome (10*pal9P j):=by
  apply Fusion196.IndependentGapRankRelay.safe_ten_mul
  · have h:0<pal9P j:=by
      have hf:10^(width (pal9Word j)-1)≤pal9P j:=(pal9Full j).2.1
      have h:0<10^(width (pal9Word j)-1):=Nat.pow_pos (by decide)
      omega
    omega
  · exact ⟨pal9P j,rfl⟩
theorem pal9_component (j A:Nat) (hA:A<X j) (hanti:A+paddedReverse (j+2) A=X j-1):
    SafeComponent.Connected step Palindrome (source j A) (10*pal9P j):=by
  have h1:=step_source j A hA hanti
  have h2:=step_overlap j
  have h3:=step_pal9 j
  have c1:SafeComponent.Connected step Palindrome (source j A) (overlap j):=by
    rw [←h1];exact SafeComponent.Connected.forward SafeComponent.Connected.refl (source_safe j A hA hanti)
  have c2:SafeComponent.Connected step Palindrome (source j A) (target j):=by
    rw [←h2];exact SafeComponent.Connected.forward c1 (safe_overlap j)
  rw [←h3] at c2
  exact SafeComponent.Connected.backward c2 (pal9_safe j)

#print axioms pal9_component
#print axioms step_pal9

#print axioms explicit_component_family
#print axioms minus_width

#print axioms component_edge
#print axioms source_widths
#print axioms target_plus_form
#print axioms minus_form

#print axioms step_source
#print axioms step_overlap
#print axioms reverse_target
#print axioms safe_overlap
#print axioms safe_target
end Fusion196.PlusCyclotomicCrossSign
