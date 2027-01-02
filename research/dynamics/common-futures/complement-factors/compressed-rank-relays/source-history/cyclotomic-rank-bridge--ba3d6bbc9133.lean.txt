import IndependentGapRankRelay

namespace Fusion196.CyclotomicRankBridge
open Lychrel196 DecimalDigits X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def P (j : Nat) := 10^(j+3)
def X (j : Nat) := 10^(j+1)
def Q (j : Nat) := P j*P j
def C (j : Nat) := P j*Q j
def F (j : Nat) := P j*C j
def old (j : Nat) := 11*(Q j-1)*((P j-1)*(P j-1))
def new (j : Nat) := 110*(P j-1)*(C j+1)

theorem p_ge (j : Nat) : 1000≤P j := by
  unfold P
  exact Nat.pow_le_pow_right (by decide : 0<10) (show 3≤j+3 by omega)
theorem px (j : Nat) : P j=100*X j := by
  unfold P X
  rw [show j+3=(j+1)+2 by omega,Nat.pow_add]
  simp [Nat.mul_comm]

def word (j : Nat) : List Block :=
  [(j+3,P j-11),(j+3,21),(j+3,0),(j+3,P j-22),(2,10)]

theorem word_bound (j : Nat) : Bounded (word j) := by
  have h:=p_ge j
  change P j-11<P j ∧ 21<P j ∧ 0<P j ∧ P j-22<P j ∧ 10<100 ∧ True
  exact ⟨by omega,by omega,by omega,by omega,by decide,True.intro⟩

theorem word_full (j : Nat) : Full (word j) := by
  have h:=p_ge j
  unfold word
  refine full_cons (j+3) (P j-11) _ (by change P j-11<P j; omega)
    (full_cons (j+3) 21 _ (by change 21<P j; omega)
      (full_cons (j+3) 0 _ (by change 0<P j; omega)
        (full_cons (j+3) (P j-22) _ (by change P j-22<P j; omega) ?_)))
  exact full_single 2 10 (by decide) (by decide) (by decide)

private theorem r10 : paddedReverse 2 10=1 := by decide +kernel
private theorem r21 : paddedReverse 2 21=12 := by decide +kernel

theorem pr10 (j : Nat) : paddedReverse (j+3) 10=X j := by
  have h:=reverse_high_zeros 2 (j+1) 10 (by decide)
  rw [r10] at h
  simpa [X,show 2+(j+1)=j+3 by omega] using h
theorem pr21 (j : Nat) : paddedReverse (j+3) 21=12*X j := by
  have h:=reverse_high_zeros 2 (j+1) 21 (by decide)
  rw [r21] at h
  simpa [X,show 2+(j+1)=j+3 by omega,Nat.mul_comm] using h

theorem num_expr (j : Nat) :
    num (word j) = P j-11+21*P j+C j*(P j-22)+10*F j := by
  simp only [word,num,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
  simp only [C,F,Q,P]
  simp [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem num_balance (j : Nat) :
    num (word j)+22*C j+11=11*F j+22*P j := by
  have hp:=p_ge j
  have h1 : P j-11+11=P j := Nat.sub_add_cancel (by omega)
  have h2:=congrArg (fun z=>C j*z) (Nat.sub_add_cancel (show 22≤P j by omega))
  simp only [Nat.mul_add] at h2
  have h3 : C j*22=22*C j := Nat.mul_comm _ _
  have h4 : C j*P j=F j := by unfold F; ac_rfl
  rw [h3,h4] at h2
  rw [num_expr]
  omega

theorem old_balance (j : Nat) :
    old j+22*C j+11=11*F j+22*P j := by
  have hp:=p_ge j
  have hq : P j≤Q j := by
    unfold Q
    simpa using Nat.mul_le_mul_left (P j) (show 1≤P j by omega)
  let D := P j-1
  let M := Q j-1
  have hD : D+1=P j := Nat.sub_add_cancel (by omega)
  have hM : M+1=Q j := Nat.sub_add_cancel (by omega)
  have h1 := congrArg (fun z=>P j*z) hD
  simp only [Nat.mul_add,Nat.mul_one] at h1
  change P j*D+P j=Q j at h1
  have h2:=congrArg (fun z=>z*D) hD
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have hD2 : D*D+2*P j=Q j+1 := by omega
  have h3:=congrArg (fun z=>M*z) hD2
  simp only [Nat.mul_add,Nat.mul_one] at h3
  rw [show M*(2*P j)=2*(M*P j) by ac_rfl] at h3
  have h4:=congrArg (fun z=>z*P j) hM
  simp only [Nat.add_mul,Nat.one_mul] at h4
  have h4a : Q j*P j=C j := by unfold C; ac_rfl
  rw [h4a] at h4
  have h5:=congrArg (fun z=>z*Q j) hM
  simp only [Nat.add_mul,Nat.one_mul] at h5
  have h5a : Q j*Q j=F j := by unfold F C Q; ac_rfl
  rw [h5a] at h5
  have h6 : M*(D*D)+2*C j+1=F j+2*P j := by omega
  have h7:=congrArg (fun z=>11*z) h6
  simp only [Nat.mul_add,Nat.mul_one] at h7
  change 11*(M*(D*D))+11*(2*C j)+11=11*F j+11*(2*P j) at h7
  have he : old j=11*(M*(D*D)) := by unfold old M D; ac_rfl
  rw [he]
  omega

theorem num_old (j : Nat) : num (word j)=old j := by
  have ha:=num_balance j
  have hb:=old_balance j
  omega

theorem back_expr (j : Nat) :
    backwards (word j)=1+100*paddedReverse (j+3) (P j-22)+
      (100*Q j)*(12*X j)+(100*C j)*paddedReverse (j+3) (P j-11) := by
  simp only [word,backwards,scale,r10,pr21,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one,Nat.one_mul]
  simp [reverse_zero,Q,C,P,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem back_balance (j : Nat) :
    backwards (word j)+88*C j+99=99*F j+88*P j := by
  have hp:=p_ge j
  have hpx:=px j
  have h1:=reverse_complement (j+3) 21 (by change 21<P j; omega)
  rw [pr21] at h1
  change paddedReverse (j+3) (P j-1-21)+12*X j+1=P j at h1
  rw [show P j-1-21=P j-22 by omega] at h1
  have h2:=reverse_complement (j+3) 10 (by change 10<P j; omega)
  rw [pr10] at h2
  change paddedReverse (j+3) (P j-1-10)+X j+1=P j at h2
  rw [show P j-1-10=P j-11 by omega] at h2
  have h3:=congrArg (fun z=>100*z) h1
  simp only [Nat.mul_add,Nat.mul_one] at h3
  have h3a : 100*(12*X j)=12*P j := by rw [hpx]; ac_rfl
  rw [h3a] at h3
  have h4:=congrArg (fun z=>(100*C j)*z) h2
  simp only [Nat.mul_add,Nat.mul_one] at h4
  have h4a : (100*C j)*X j=F j := by unfold F; rw [hpx]; ac_rfl
  have h4b : (100*C j)*P j=100*F j := by unfold F; ac_rfl
  rw [h4a,h4b] at h4
  have h5 : (100*Q j)*(12*X j)=12*C j := by unfold C; rw [hpx]; ac_rfl
  rw [back_expr,h5]
  omega

theorem new_balance (j : Nat) :
    new j+110*C j+110=110*F j+110*P j := by
  have hp:=p_ge j
  have h1 : P j-1+1=P j := Nat.sub_add_cancel (by omega)
  have h2:=congrArg (fun z=>z*C j) h1
  simp only [Nat.add_mul,Nat.one_mul] at h2
  change (P j-1)*C j+C j=F j at h2
  have he : (P j-1)*(C j+1)=(P j-1)*C j+(P j-1) := by simp [Nat.mul_add]
  have h3 : (P j-1)*(C j+1)+C j+1=F j+P j := by rw [he]; omega
  have h4:=congrArg (fun z=>110*z) h3
  simp only [Nat.mul_add,Nat.mul_one] at h4
  unfold new
  rw [Nat.mul_assoc]
  simpa only [Nat.mul_add,Nat.mul_one] using h4

theorem step_old (j : Nat) : step (old j)=new j := by
  rw [←num_old,step,actual_reverse _ (word_bound j) (word_full j)]
  have h1:=num_balance j
  have h2:=back_balance j
  have h3:=new_balance j
  omega

theorem safe_old (j : Nat) : ¬Palindrome (old j) := by
  rw [←num_old]
  intro hb
  unfold Palindrome at hb
  rw [actual_reverse _ (word_bound j) (word_full j)] at hb
  have h1:=num_balance j
  have h2:=back_balance j
  have hp:=p_ge j
  have h3 : C j≤F j := by unfold F; simpa using Nat.mul_le_mul_right (C j) (show 1≤P j by omega)
  omega

theorem safe_new (j : Nat) : ¬Palindrome (new j) := by
  have hp:=p_ge j
  apply Fusion196.IndependentGapRankRelay.safe_ten_mul
  · unfold new
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  · refine ⟨11*(P j-1)*(C j+1),?_⟩
    unfold new
    rw [show (110 : Nat)=10*11 by decide]
    ac_rfl

theorem cyclotomic_bridge (j : Nat) :
    step (old j)=new j ∧ ¬Palindrome (old j) ∧ ¬Palindrome (new j) :=
  ⟨step_old j,safe_old j,safe_new j⟩

#print axioms cyclotomic_bridge
#print axioms step_old
#print axioms safe_old
#print axioms safe_new
end Fusion196.CyclotomicRankBridge
