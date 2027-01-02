import SquareCenterAncestor
import ScaledAdjacentDiagonal
import ScaledAdjacentDiagonal

namespace Fusion196.PalQuotientNextSquare
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def W (j:Nat):=10^j
def X (j:Nat):=100*W j
def A (a b:Nat):=10*a+b
def E (a b:Nat):=10*b+a
def B (a b z:Nat):=100*z+E a b
def C (j a b z:Nat):=A a b*X j+B a b z
def word (j a b z:Nat):List Block :=
    [(j+2,X j-B a b z),(j+2,B a b z-A a b-1),(2,A a b)]

theorem pow_x (j:Nat):10^(j+2)=X j:=by
  unfold X W
  rw [Nat.pow_add]
  simp [Nat.mul_comm]

structure Guard (j a b z:Nat):Prop where
  lo:1≤a
  ord:a<b
  hi:b≤9
  zlt:z<W j
  zpal:paddedReverse j z=z

theorem ab_bound (j a b z:Nat) (h:Guard j a b z):
    10≤A a b ∧ A a b<100 ∧ A a b+1≤E a b ∧ E a b<100 ∧ 0<E a b := by
  have h1:=h.lo
  have h2:=h.ord
  have h3:=h.hi
  unfold A E
  omega

theorem b_bound (j a b z:Nat) (h:Guard j a b z):
    A a b+1≤B a b z ∧ B a b z<X j := by
  have h0:=ab_bound j a b z h
  have h1:=h.zlt
  unfold B X
  omega

theorem reverse_two (a b:Nat) (ha:a<10) (hb:b<10):
    paddedReverse 2 (10*a+b)=10*b+a := by
  rw [show 2=1+1 by decide,show 10*a+b=b+10^1*a by omega,
    reverse_blocks 1 1 b a (by simpa using hb) (by simpa using ha)]
  simp [reverse_one,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.add_comm]

theorem C_pal (j a b z:Nat) (h:Guard j a b z):
    let Cword:List Block:=[(2,E a b),(j,z),(2,A a b)]
    Full Cword ∧ width Cword=j+4 ∧ num Cword=C j a b z ∧ Palindrome (C j a b z) := by
  dsimp
  have hb:=ab_bound j a b z h
  have hz:=h.zlt
  have hA:A a b<10^2:=by simpa using hb.2.1
  have hE:E a b<10^2:=by simpa using hb.2.2.2.1
  have hf:=full_cons 2 (E a b) _ hE (full_cons j z _ hz
    (full_single 2 (A a b) (by decide) (by simpa using hb.1) hA))
  have hbd:Bounded [(2,E a b),(j,z),(2,A a b)]:=⟨hE,hz,hA,True.intro⟩
  have ha1:=h.ord
  have hb1:=h.hi
  have hArev:paddedReverse 2 (A a b)=E a b := reverse_two _ _ (by omega) (by omega)
  have hErev:paddedReverse 2 (E a b)=A a b := by
    rw [←hArev,reverse_involution 2 _ hA]
  have hn:num [(2,E a b),(j,z),(2,A a b)]=C j a b z := by
    simp only [num,Nat.mul_zero,Nat.add_zero,show (10:Nat)^2=100 by decide,C,B,X,W,Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  refine ⟨hf,?_,hn,?_⟩
  · simp [width];omega
  · rw [←hn]
    unfold Palindrome
    rw [actual_reverse _ hbd hf]
    simp only [backwards,scale,hArev,hErev,h.zpal,show (10:Nat)^2=100 by decide,Nat.mul_one,Nat.zero_add]
    simp only [num,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_assoc,show (10:Nat)^2=100 by decide]
    ac_rfl

theorem word_full (j a b z:Nat) (h:Guard j a b z):
    Bounded (word j a b z) ∧ Full (word j a b z) ∧ width (word j a b z)=2*(j+2)+2 := by
  have hb:=b_bound j a b z h
  have ha:=ab_bound j a b z h
  have hx:0<X j:=by rw [←pow_x]; exact Nat.pow_pos (by decide)
  have he:0<B a b z:=by omega
  have hl:X j-B a b z<10^(j+2):=by rw [pow_x];omega
  have hm:B a b z-A a b-1<10^(j+2):=by rw [pow_x];omega
  have hA:A a b<10^2:=by simpa using ha.2.1
  unfold word
  refine ⟨⟨hl,hm,hA,True.intro⟩,full_cons _ _ _ hl (full_cons _ _ _ hm
    (full_single _ _ (by decide) (by simpa using ha.1) hA)),?_⟩
  simp [width];omega

theorem num_factor (j a b z:Nat) (h:Guard j a b z):
    num (word j a b z)=(X j-1)*C j a b z := by
  have hb:=b_bound j a b z h
  have hX:0<X j:=by rw [←pow_x];exact Nat.pow_pos (by decide)
  have hl:X j-B a b z+B a b z=X j:=Nat.sub_add_cancel (by omega)
  have hm:B a b z-A a b-1+(A a b+1)=B a b z:=by
    have hh:=Nat.sub_add_cancel (by omega:A a b+1≤B a b z)
    rw [←Nat.sub_sub] at hh
    exact hh
  have hc:=congrArg (fun n=>X j*n) hm
  have hfac:=congrArg (fun n=>n*C j a b z) (Nat.sub_add_cancel (by omega:1≤X j))
  simp only [Nat.mul_add,Nat.mul_one] at hc
  simp only [Nat.add_mul,Nat.one_mul] at hfac
  have htot : num (word j a b z)+C j a b z=X j*C j a b z := by
    simp only [word,num,pow_x,Nat.mul_zero,Nat.add_zero,C,Nat.mul_add]
    have he:X j*(X j*A a b)=X j*(A a b*X j):=by ac_rfl
    -- both terms contain the same middle block balance hc
    rw [he,Nat.mul_comm (A a b) (X j)] 
    rw [Nat.mul_comm (X j) (X j*A a b)] -- normalize the cubic product
    omega
  omega

theorem low_rev_balance (j a b z:Nat) (h:Guard j a b z) :
    paddedReverse (j+2) (X j-B a b z)+z+W j*(A a b-10)+1=X j := by
  have hb:=b_bound j a b z h
  have ha:=ab_bound j a b z h
  have h1:=h.lo
  have h2:=h.ord
  have h3:=h.hi
  have hBpos:0<B a b z:=by omega
  have hD:paddedReverse 2 (E a b-1)=A a b-10:=by
    unfold E A
    rw [show 10*b+a-1=10*b+(a-1) by omega,reverse_two b (a-1) (by omega) (by omega)]
    omega
  have hB:B a b z-1=(E a b-1)+10^2*z:=by
    unfold B
    have he:0<E a b:=ha.2.2.2.2
    omega
  have hR:paddedReverse (j+2) (B a b z-1)=z+W j*(A a b-10) := by
    rw [hB,show j+2=2+j by omega,reverse_blocks 2 j (E a b-1) z
      (by have he:=ha.2.2.2.1;omega) h.zlt,h.zpal,hD]
    rfl
  have hc:=reverse_complement (j+2) (B a b z-1) (by rw [pow_x];omega)
  rw [pow_x,hR] at hc
  rw [show X j-1-(B a b z-1)=X j-B a b z by omega] at hc
  omega

theorem mid_rev (j a b z:Nat) (h:Guard j a b z):
    paddedReverse (j+2) (B a b z-A a b-1)=z+W j*(89-9*(b-a)) := by
  have ha:=h.lo
  have hab:=h.ord
  have hb:=h.hi
  have he:E a b=A a b+10*(b-a-1)+(9-(b-a))+1:=by unfold E A;omega
  have hB:B a b z-A a b-1=10*(b-a-1)+(9-(b-a))+10^2*z:=by
    unfold B
    omega
  have hsmall:10*(b-a-1)+(9-(b-a))<10^2:=by omega
  rw [hB,show j+2=2+j by omega,reverse_blocks _ _ _ _ hsmall h.zlt,h.zpal,
    reverse_two (b-a-1) (9-(b-a)) (by omega) (by omega)]
  rw [show 10*(9-(b-a))+(b-a-1)=89-9*(b-a) by omega]
  rfl

theorem step_balance (j a b z:Nat) (h:Guard j a b z):
    step (num (word j a b z))+11*X j=110*(X j*X j) := by
  have hFull:=word_full j a b z h
  have hF:=num_factor j a b z h
  have hLo:=low_rev_balance j a b z h
  have hMi:=mid_rev j a b z h
  have ha:=h.lo
  have hab:=h.ord
  have hb:=h.hi
  have hA:=ab_bound j a b z h
  have hx:0<X j:=by rw [←pow_x];exact Nat.pow_pos (by decide)
  have hrA:paddedReverse 2 (A a b)=E a b:=reverse_two _ _ (by omega) (by omega)
  rw [step,actual_reverse _ hFull.1 hFull.2.1,hF]
  simp only [word,backwards,scale,pow_x,hMi,hrA,show (10:Nat)^2=100 by decide,Nat.mul_one,Nat.zero_add]
  let L:=paddedReverse (j+2) (X j-B a b z)
  change (X j-1)*C j a b z+(1*E a b+100*(z+W j*(89-9*(b-a)))+X j*100*L)+11*X j=_
  rw [Nat.one_mul,Nat.mul_add,
    show 100*(W j*(89-9*(b-a)))=X j*(89-9*(b-a)) by unfold X;ac_rfl,
    show X j*100*L=X j*(100*L) by ac_rfl]
  have hLow:=congrArg (fun n=>100*n) hLo
  change 100*(L+z+W j*(A a b-10)+1)=100*X j at hLow
  simp only [Nat.mul_add,Nat.mul_one] at hLow
  rw [show 100*(W j*(A a b-10))=X j*(A a b-10) by unfold X;ac_rfl] at hLow
  have hc:A a b-10+10=A a b:=Nat.sub_add_cancel hA.1
  have hc2:=congrArg (fun n=>X j*n) hc
  simp only [Nat.mul_add] at hc2
  have e3:E a b+(89-9*(b-a))=A a b+89:=by unfold A E;omega
  have hInside:C j a b z+(89-9*(b-a))+100*L+11=110*X j+A a b := by
    unfold C B
    rw [Nat.mul_comm (A a b) (X j)]
    omega
  have hMul:=congrArg (fun n=>X j*n) hInside
  simp only [Nat.mul_add] at hMul
  have hC:C j a b z=A a b*X j+100*z+E a b:=by unfold C B;omega
  have hNet' : (X j-1)*C j a b z+C j a b z=X j*C j a b z:=by
    calc _ = ((X j-1)+1)*C j a b z := by rw [Nat.add_mul,Nat.one_mul]
         _ = _ := by rw [Nat.sub_add_cancel (by omega:1≤X j)]
  rw [show X j*(110*X j)=110*(X j*X j) by ac_rfl] at hMul
  omega


theorem source_safe (j a b z:Nat) (h:Guard j a b z): ¬Palindrome (num (word j a b z)) := by
  have hf:=word_full j a b z h
  have hb:=ab_bound j a b z h
  have hz:=h.zlt
  have hlow:X j-B a b z=100*(W j-z-1)+(100-E a b) := by
    unfold X B
    have h1:=Nat.sub_add_cancel (by omega :z+1≤W j)
    rw [←Nat.sub_sub] at h1
    have hm:=congrArg (fun n=>100*n) h1
    simp only [Nat.mul_add,Nat.mul_one] at hm
    omega
  have hN:num (word j a b z)%100=100-E a b := by
    simp only [word,num,pow_x,Nat.mul_zero,Nat.add_zero]
    rw [hlow]
    unfold X
    have h0:100-E a b<100:=by omega
    simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt h0]
  have hRev:backwards (word j a b z)%100=E a b := by
    have hr:paddedReverse 2 (A a b)=E a b :=reverse_two _ _ (by have hh:=h.ord;have hk:=h.hi;omega) (by have hh:=h.hi;omega)
    simp [word,backwards,scale,pow_x,hr,X,W,Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hb.2.2.2.1]
  intro hp
  unfold Palindrome at hp
  rw [actual_reverse _ hf.1 hf.2.1] at hp
  have he:=congrArg (fun n=>n%100) hp
  change backwards (word j a b z)%100=num (word j a b z)%100 at he
  rw [hRev,hN] at he
  have ha1:=h.lo
  have hb1:=h.ord
  have hb2:=h.hi
  unfold E at he
  omega

theorem same_next_square (j a b z:Nat) (h:Guard j a b z):
    step (num (word j a b z))=step ((10*X j-1)*(10*X j-1)) := by
  have hp:=step_balance j a b z h
  have hx:X j=SquareCenterAncestor.X j:=by rw [←pow_x];rfl
  have hX:0<X j:=by rw [←pow_x];exact Nat.pow_pos (by decide)
  have hQ:(10*X j-1)*(10*X j-1)+20*X j=100*(X j*X j)+1 := by
    have h1:=congrArg (fun n=>n*(10*X j-1)) (Nat.sub_add_cancel (by omega:1≤10*X j))
    have h2:=congrArg (fun n=>10*X j*n) (Nat.sub_add_cancel (by omega:1≤10*X j))
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h1 h2
    rw [show (10*X j)*(10*X j)=100*(X j*X j) by ac_rfl] at h2
    omega
  have hY:=SquareCenterAncestor.y_value j
  rw [←hx] at hY
  have hc:step ((10*X j-1)*(10*X j-1))=
      (10*X j-1)*(10*X j-1)+num (SquareCenterAncestor.wY j) := by
    rw [hx,←SquareCenterAncestor.k_value,step,(SquareCenterAncestor.reverse_pair j).1]
  rw [hc]
  omega

theorem actual_component (j a b z:Nat) (h:Guard j a b z):
    SafeComponent.Connected step Palindrome ((10*X j-1)*(10*X j-1)) (num (word j a b z)) := by
  let root:=(10*X j-1)*(10*X j-1)
  have hK:¬Palindrome root := by
    have hS:=Fusion196.ScaledAdjacentDiagonal.general_safe (j+2) (by omega)
    have he:root=Fusion196.ScaledAdjacentDiagonal.D (j+2) := by
      unfold root Fusion196.ScaledAdjacentDiagonal.D
      rw [show j+2+1=(j+2)+1 by rfl,Nat.pow_succ,pow_x,Nat.mul_comm (X j) 10]
    rw [he]
    exact hS.2.2.2.1
  have h0:SafeComponent.Connected step Palindrome root root:=.refl
  have h1:=SafeComponent.Connected.forward h0 hK
  change SafeComponent.Connected step Palindrome root (step ((10*X j-1)*(10*X j-1))) at h1
  rw [←same_next_square j a b z h] at h1
  exact SafeComponent.Connected.backward h1 (source_safe j a b z h)

#print axioms Fusion196.PalQuotientNextSquare.source_safe
#print axioms Fusion196.PalQuotientNextSquare.same_next_square
#print axioms Fusion196.PalQuotientNextSquare.actual_component
#print axioms Fusion196.PalQuotientNextSquare.C_pal
#print axioms Fusion196.PalQuotientNextSquare.word_full
#print axioms Fusion196.PalQuotientNextSquare.num_factor
#print axioms Fusion196.PalQuotientNextSquare.step_balance
end Fusion196.PalQuotientNextSquare
