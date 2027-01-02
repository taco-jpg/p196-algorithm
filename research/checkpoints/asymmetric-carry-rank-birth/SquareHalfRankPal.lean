import CompressedRankBridge
import P196.Foundations.SafeComponent
import ScaledAdjacentDiagonal

namespace Fusion196.SquareHalfRankPal
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def W (j:Nat) := 10^j
def X (j:Nat) := 10^(j+3)
def Q (j:Nat) := 88*10^(2*(j+3)-1)+22
def word (j:Nat) : List Block :=
    [(2,78),(j+1,10^(j+1)-1),(2,21),(j,0),(2,12),(j+1,10^(j+1)-1),(2,87)]

theorem wx (j:Nat) : X j=1000*W j := by
  unfold X W
  rw [Nat.pow_add]
  simp [Nat.mul_comm]

theorem q_value (j:Nat) : Q j=8800000*W j*W j+22 := by
  unfold Q W
  rw [show 2*(j+3)-1=j+j+5 by omega,Nat.pow_add,Nat.pow_add]
  simp only [show (10:Nat)^5=100000 by decide]
  rw [show 88*(10^j*10^j*100000)=(88*100000)*10^j*10^j by ac_rfl]

theorem word_bounded (j:Nat) : Bounded (word j) := by
  have h0 : 0<10^j:=Nat.pow_pos (by decide)
  have h1 : 0<10^(j+1):=Nat.pow_pos (by decide)
  simp [word,Bounded] <;> omega

theorem word_full (j:Nat) : Full (word j) := by
  have h0 : 0<10^j:=Nat.pow_pos (by decide)
  have h1 : 0<10^(j+1):=Nat.pow_pos (by decide)
  unfold word
  exact full_cons 2 78 _ (by decide)
    (full_cons (j+1) _ _ (by omega) (full_cons 2 21 _ (by decide)
      (full_cons j 0 _ h0 (full_cons 2 12 _ (by decide)
        (full_cons (j+1) _ _ (by omega) (full_single 2 87 (by decide) (by decide) (by decide)))))))

theorem word_width (j:Nat) : width (word j)=3*(j+3)+1 := by
  simp [word,width]
  omega

theorem word_pal (j:Nat) : backwards (word j)=num (word j) := by
  simp only [word,backwards,scale,num,reverse_nines,reverse_zero]
  simp only [show paddedReverse 2 78=87 by decide,show paddedReverse 2 21=12 by decide,
    show paddedReverse 2 12=21 by decide,show paddedReverse 2 87=78 by decide]
  simp only [Nat.mul_add,Nat.mul_zero,Nat.mul_one,Nat.zero_add,Nat.add_zero]
  ac_rfl

theorem word_group (j:Nat) : num (word j)=
    (880*W j-1)*(10000000*W j*W j)+(1200*W j+21)*(1000*W j)+(1000*W j-22) := by
  have hw:0<W j:=Nat.pow_pos (by decide)
  have hp:10^(j+1)=10*W j:=by unfold W; rw [Nat.pow_succ,Nat.mul_comm]
  have hb:100*(10*W j-1)+78=1000*W j-22:=by
    have h := congrArg (fun x=>100*x) (Nat.sub_add_cancel (by omega : 1≤10*W j))
    simp only [Nat.mul_add,Nat.mul_one] at h
    omega
  have ht:(10*W j-1)+10*W j*87=880*W j-1:=by
    have h : 10*W j-1+1=10*W j:=Nat.sub_add_cancel (by omega)
    rw [show 10*W j*87=870*W j by ac_rfl]
    omega
  simp only [word,num,show (10:Nat)^2=100 by decide,hp,W]
  -- three literal groups, with the middle zero gap.
  change 78+100*((10*10^j-1)+(10*10^j)*(21+100*(0+10^j*(12+100*((10*10^j-1)+(10*10^j)*87)))))=
    (880*10^j-1)*(10000000*10^j*10^j)+(1200*10^j+21)*(1000*10^j)+(1000*10^j-22)
  rw [show (10*10^j-1)+(10*10^j)*87=880*10^j-1 from ht]
  simp only [Nat.mul_add,Nat.add_mul,Nat.zero_add]
  rw [show 100*(10*10^j*21)=21*(1000*10^j) by
        calc _=21*((100*10)*10^j):=by ac_rfl
             _=_:=rfl,
      show 100*(10*10^j*(100*(10^j*12)))=(1200*10^j)*(1000*10^j) by
        calc _=((100*12)*10^j)*((100*10)*10^j):=by ac_rfl
             _=_:=rfl,
      show 100*(10*10^j*(100*(10^j*(100*(880*10^j-1)))))=(880*10^j-1)*(10000000*10^j*10^j) by
        calc _=(880*10^j-1)*((100*10*100*100)*10^j*10^j):=by ac_rfl
             _=_:=rfl]
  calc
    _ = (78+100*(10*10^j-1))+
        ((1200*10^j)*(1000*10^j)+21*(1000*10^j))+
        (880*10^j-1)*(10000000*10^j*10^j) := by
        ac_rfl
    _ = _ := by
      rw [show 78+100*(10*10^j-1)=1000*10^j-22 by
        simpa [W,Nat.add_comm] using hb]
      ac_rfl

theorem word_factor (j:Nat) : num (word j)=(X j-1)*Q j := by
  have hw:0<W j:=Nat.pow_pos (by decide)
  rw [word_group,wx,q_value]
  have hA:880*W j-1+1=880*W j:=Nat.sub_add_cancel (by omega)
  have hD:1000*W j-22+22=1000*W j:=Nat.sub_add_cancel (by omega)
  have hx:1000*W j-1+1=1000*W j:=Nat.sub_add_cancel (by omega)
  have h1 : (880*W j-1)*(10000000*W j*W j)+10000000*W j*W j
      =8800000000*W j*W j*W j := by
    calc
      _ = (880*W j-1+1)*(10000000*W j*W j) := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by rw [hA]; ac_rfl
  have h2 : (1000*W j-1)*(8800000*W j*W j+22)+(8800000*W j*W j+22)
      =8800000000*W j*W j*W j+22000*W j := by
    calc
      _ = (1000*W j-1+1)*(8800000*W j*W j+22) := by rw [Nat.add_mul,Nat.one_mul]
      _ = _ := by
        rw [hx,Nat.mul_add]
        congr 1 <;> ac_rfl
  have hm : (1200*W j+21)*(1000*W j)=1200000*W j*W j+21000*W j := by
    rw [Nat.add_mul]
    congr 1 <;> ac_rfl
  have hq : 10000000*W j*W j=8800000*W j*W j+1200000*W j*W j := by
    rw [←Nat.add_mul,←Nat.add_mul]
  rw [hm]
  omega

def source (j:Nat):=num ((j+3,0)::word j)

theorem full_source (j:Nat) : Full ((j+3,0)::word j) ∧
    width ((j+3,0)::word j)=4*(j+3)+1 := by
  refine ⟨full_cons _ _ _ (Nat.pow_pos (by decide)) (word_full j),?_⟩
  simp only [width,word_width]
  omega

theorem actual_endpoint (j:Nat) :
    source j=X j*(X j-1)*Q j ∧
    step (source j)=(10^(2*(j+3))-1)*Q j ∧ ¬Palindrome (source j) := by
  have hf:Full ((j+3,0)::word j):=(full_source j).1
  have hb:Bounded ((j+3,0)::word j):=⟨Nat.pow_pos (by decide),word_bounded j⟩
  have hp:reverse10 (source j)=num (word j) := by
    unfold source
    rw [actual_reverse _ hb hf]
    simp [backwards,reverse_zero,word_pal]
  have hs:source j=X j*num (word j):=by simp [source,num,X]
  have hx:0<X j:=Nat.pow_pos (by decide)
  have hx1:1<X j:=by
    rw [wx]
    have hw:0<W j:=Nat.pow_pos (by decide)
    omega
  have hn:0<num (word j):=by
    have hp:0<10^(width (word j)-1):=Nat.pow_pos (by decide)
    exact Nat.lt_of_lt_of_le hp (word_full j).2.1
  refine ⟨?_,?_,?_⟩
  · rw [hs,word_factor,Nat.mul_assoc]
  · rw [step,hp,hs,word_factor]
    have he:(X j+1)*(X j-1)=X j*X j-1:=by
      rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.add_mul,Nat.one_mul]
      omega
    have hp2:10^(2*(j+3))=X j*X j:=by unfold X; rw [show 2*(j+3)=(j+3)+(j+3) by omega,Nat.pow_add]
    rw [hp2,←he]
    simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  · intro h
    unfold Palindrome at h
    rw [hp,hs] at h
    have hlt:=Nat.mul_lt_mul_of_pos_right hx1 hn
    omega


namespace D
abbrev r (j:Nat):=2*j+2
open Fusion196.ScaledAdjacentDiagonal

theorem p_eq (j:Nat): ScaledAdjacentDiagonal.P (r j)=10^(2*(j+3)-1) := by
  unfold ScaledAdjacentDiagonal.P m r
  congr 1

theorem m_eq (j:Nat): M (r j)=10^(2*(j+3))-1 := by
  unfold M
  rw [←Hsplit]
  unfold m r
  congr 2

theorem wc88_factor (r:Nat) : num (wc r 88)=M r*(88*ScaledAdjacentDiagonal.P r+22) := by
  have h:=nc r 88 (Or.inr (Or.inr (Or.inr rfl)))
  have hp:=Pbound r
  change num (wc r 88)+22=880*(ScaledAdjacentDiagonal.P r*ScaledAdjacentDiagonal.P r)+132*ScaledAdjacentDiagonal.P r at h
  have hr:=congrArg (fun x=>x*(88*ScaledAdjacentDiagonal.P r+22)) (Nat.sub_add_cancel (by omega : 1≤10*ScaledAdjacentDiagonal.P r))
  simp only [Nat.add_mul,Nat.one_mul] at hr
  change (10*ScaledAdjacentDiagonal.P r-1)*(88*ScaledAdjacentDiagonal.P r+22)+(88*ScaledAdjacentDiagonal.P r+22)=10*ScaledAdjacentDiagonal.P r*(88*ScaledAdjacentDiagonal.P r+22) at hr
  have hprod:(10*ScaledAdjacentDiagonal.P r)*(88*ScaledAdjacentDiagonal.P r+22)=880*(ScaledAdjacentDiagonal.P r*ScaledAdjacentDiagonal.P r)+220*ScaledAdjacentDiagonal.P r := by
    rw [Nat.mul_add]
    congr 1 <;> ac_rfl
  rw [hprod] at hr
  unfold M H
  omega

theorem same_next (j:Nat) :
    step (source j)=step (num (wc (r j) 44)) := by
  rw [(actual_endpoint j).2.1,step_c _ 44 (Or.inr (Or.inr rfl)),wc88_factor,m_eq,p_eq]
  rfl

theorem component (j:Nat) :
    SafeComponent.Connected step Palindrome
      ((10^(2*(j+3))-1)*(10^(2*(j+3))-1)) (source j) := by
  rw [←m_eq,←diag_eq]
  let root:=num (wd (r j))
  have h0:SafeComponent.Connected step Palindrome root root:=.refl
  have h1:=SafeComponent.Connected.forward h0 (safe_d (r j))
  change SafeComponent.Connected step Palindrome root (step (num (wd (r j)))) at h1
  rw [step_d] at h1
  have h2:=SafeComponent.Connected.forward h1 (safe_S (r j))
  rw [step_S] at h2
  have h3:=SafeComponent.Connected.forward h2 (safe_c (r j) 11 (Or.inl rfl))
  rw [step_c _ 11 (Or.inl rfl)] at h3
  have h4:=SafeComponent.Connected.forward h3 (safe_c (r j) 22 (Or.inr (Or.inl rfl)))
  rw [step_c _ 22 (Or.inr (Or.inl rfl))] at h4
  have h5:=SafeComponent.Connected.forward h4 (safe_c (r j) 44 (Or.inr (Or.inr rfl)))
  rw [←same_next] at h5
  exact SafeComponent.Connected.backward h5 (actual_endpoint j).2.2

end D

#print axioms Fusion196.SquareHalfRankPal.D.same_next
#print axioms Fusion196.SquareHalfRankPal.D.component
#print axioms Fusion196.SquareHalfRankPal.word_pal
#print axioms Fusion196.SquareHalfRankPal.word_factor
#print axioms Fusion196.SquareHalfRankPal.full_source
#print axioms Fusion196.SquareHalfRankPal.actual_endpoint
end Fusion196.SquareHalfRankPal
