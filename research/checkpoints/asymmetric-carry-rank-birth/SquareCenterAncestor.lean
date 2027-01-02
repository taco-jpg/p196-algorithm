import CompressedRankBridge
import AdaptivePalRelay
import P196.Foundations.SafeComponent

namespace Fusion196.SquareCenterAncestor
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
set_option autoImplicit false
set_option warningAsError true

def X (j:Nat):=10^(j+2)
def wN (j:Nat):List Block :=[(j+2,5),(j+2,X j-1),(1,4)]
def wK (j:Nat):List Block :=[(j+3,1),(1,8),(j+2,X j-1)]
def wY (j:Nat):List Block :=[(j+2,X j-1),(1,8),(j+2,0),(1,1)]

theorem xp (j:Nat):0<X j:=Nat.pow_pos (by decide)
theorem x100 (j:Nat):100≤X j:=by
  unfold X
  rw [Nat.pow_add]
  have h:0<10^j:=Nat.pow_pos (by decide)
  omega

theorem bounds_N (j:Nat):Bounded (wN j) ∧ Full (wN j) := by
  have hp:=x100 j
  have hx:=xp j
  refine ⟨?_,?_⟩
  · unfold wN
    change 5<X j ∧ X j-1<X j ∧ 4<10^1 ∧ True
    exact ⟨by omega,by omega,by decide,True.intro⟩
  · unfold wN
    exact full_cons _ _ _ (by omega :5<X j)
      (full_cons _ _ _ (by omega :X j-1<X j) (full_single 1 4 (by decide) (by decide) (by decide)))

theorem bounds_K (j:Nat):Bounded (wK j) ∧ Full (wK j) := by
  have hp:=x100 j
  have hx:10^(j+3)=10*X j:=by unfold X; rw [show j+3=(j+2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  refine ⟨?_,?_⟩
  · unfold wK
    exact ⟨by rw [hx];omega,by decide,by change X j-1<X j;omega,True.intro⟩
  · unfold wK
    exact full_cons _ _ _ (by rw [hx];omega)
      (full_cons _ _ _ (by decide) (full_single (j+2) (X j-1) (by omega) (by
        change 10^(j+2-1)≤X j-1
        have h:0<10^(j+1):=Nat.pow_pos (by decide)
        unfold X
        rw [show j+2-1=j+1 by omega,show j+2=(j+1)+1 by omega,Nat.pow_succ]
        omega) (by change X j-1<X j;omega)))

theorem bounds_Y (j:Nat):Bounded (wY j) ∧ Full (wY j) := by
  have hx:=xp j
  refine ⟨?_,?_⟩
  · unfold wY
    exact ⟨by change X j-1<X j;omega,by decide,hx,by decide,True.intro⟩
  · unfold wY
    exact full_cons _ _ _ (by change X j-1<X j;omega)
      (full_cons _ _ _ (by decide) (full_cons _ _ _ hx (full_single 1 1 (by decide) (by decide) (by decide))))

theorem widths (j:Nat):width (wN j)=2*(j+2)+1 ∧
    width (wK j)=2*(j+2)+2 ∧ width (wY j)=2*(j+2)+2 := by
  simp [wN,wK,wY,width]
  omega

theorem n_value (j:Nat):num (wN j)+X j=5*(X j*X j)+5 := by
  have hp:=xp j
  change 5+X j*(X j-1+X j*4)+X j=_
  have h:=congrArg (fun n=>X j*n) (Nat.sub_add_cancel (by omega :1≤X j))
  simp only [Nat.mul_add,Nat.mul_one] at h ⊢
  rw [show X j*(X j*4)=4*(X j*X j) by ac_rfl]
  omega

theorem k_value (j:Nat):num (wK j)=(10*X j-1)*(10*X j-1) := by
  have hp:=x100 j
  have hx:10^(j+3)=10*X j:=by unfold X; rw [show j+3=(j+2)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  simp only [wK,num,hx,Nat.mul_zero,Nat.add_zero,show (10:Nat)^1=10 by decide]
  change 1+10*X j*(8+10*(X j-1))=(10*X j-1)*(10*X j-1)
  have hm:=congrArg (fun n=>10*n) (Nat.sub_add_cancel (by omega:1≤X j))
  simp only [Nat.mul_add,Nat.mul_one] at hm
  have hh:8+10*(X j-1)+2=10*X j:=by omega
  have hc:8+10*(X j-1)=10*X j-2:=by omega
  rw [hc]
  have h1:=congrArg (fun n=>(10*X j)*n) (Nat.sub_add_cancel (by omega:2≤10*X j))
  have h2:=congrArg (fun n=>n*(10*X j-1)) (Nat.sub_add_cancel (by omega:1≤10*X j))
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at h1 h2
  have h3:=congrArg (fun n=>(10*X j)*n) (Nat.sub_add_cancel (by omega:1≤10*X j))
  simp only [Nat.mul_add,Nat.mul_one] at h3
  omega

theorem y_value (j:Nat):num (wY j)+1=10*(X j*X j)+9*X j := by
  have h:=Nat.sub_add_cancel (by have hp:=xp j;omega:1≤X j)
  simp only [wY,num,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,show (10:Nat)^1=10 by decide]
  change X j-1+X j*(8+10*X j)+1=_
  simp only [Nat.mul_add]
  rw [show X j*(10*X j)=10*(X j*X j) by ac_rfl]
  omega

theorem n_reverse_value (j:Nat):reverse10 (num (wN j))+6=5*(X j*X j)+10*X j := by
  rw [actual_reverse _ (bounds_N j).1 (bounds_N j).2]
  have hR:paddedReverse (j+2) 5=5*10^(j+1):=by
    rw [show j+2=1+(j+1) by omega,reverse_high_zeros 1 (j+1) 5 (by decide)]
    simp [show paddedReverse 1 5=5 by decide,Nat.mul_comm]
  have hpow:10^(j+2)=10*10^(j+1):=by rw [show j+2=(j+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have h9:paddedReverse (j+2) (X j-1)=X j-1:=reverse_nines _
  simp only [wN,backwards,scale,h9,hR,Nat.mul_one,Nat.one_mul,
    show paddedReverse 1 4=4 by decide,show (10:Nat)^1=10 by decide,Nat.zero_add]
  change 4+10*(X j-1)+(X j*10)*(5*10^(j+1))+6=_
  have hh:(X j*10)*(5*10^(j+1))=5*(X j*X j):=by
    calc _=5*(X j*(10*10^(j+1))):=by ac_rfl
         _=_:=by rw [←hpow];rfl
  rw [hh]
  have hp:=xp j
  have hc:=congrArg (fun n=>10*n) (Nat.sub_add_cancel (by omega:1≤X j))
  simp only [Nat.mul_add,Nat.mul_one] at hc
  omega

theorem reverse_pair (j:Nat):reverse10 (num (wK j))=num (wY j) ∧
    reverse10 (num (wY j))=num (wK j) := by
  rw [actual_reverse _ (bounds_K j).1 (bounds_K j).2,actual_reverse _ (bounds_Y j).1 (bounds_Y j).2]
  have h1:paddedReverse (j+3) 1=X j:=by
    rw [show j+3=1+(j+2) by omega,reverse_high_zeros 1 (j+2) 1 (by decide)]
    simp [show paddedReverse 1 1=1 by decide,X]
  have h2:paddedReverse (j+2) 0=0:=reverse_zero _
  have h9:paddedReverse (j+2) (X j-1)=X j-1:=reverse_nines _
  simp only [wK,wY,backwards,scale,num,Nat.mul_one,Nat.zero_add,Nat.mul_zero,Nat.add_zero,
    h9,h1,h2,show (10:Nat)^1=10 by decide,show paddedReverse 1 8=8 by decide,
    show paddedReverse 1 1=1 by decide]
  constructor
  · simp only [Nat.mul_one,Nat.mul_add]
    unfold X
    ac_rfl
  · rw [show 10^(j+3)=10*X j by unfold X;rw [show j+3=(j+2)+1 by omega,Nat.pow_succ,Nat.mul_comm]]
    simp only [Nat.mul_add,Nat.mul_assoc]
    unfold X
    ac_rfl

theorem ancestor (j:Nat):step (num (wN j))=reverse10 ((10*X j-1)*(10*X j-1)) ∧
    SafeComponent.Connected step Palindrome ((10*X j-1)*(10*X j-1)) (num (wN j)) := by
  have hN:=n_value j
  have hR:=n_reverse_value j
  have hY:=y_value j
  have hNY:step (num (wN j))=num (wY j):=by unfold step;omega
  have hsafe:¬Palindrome (num (wN j)):=by
    intro h
    unfold Palindrome at h
    have hp:=x100 j
    omega
  have hYsafe:¬Palindrome (num (wY j)):=by
    intro h
    unfold Palindrome at h
    rw [(reverse_pair j).2,k_value] at h
    rw [←k_value] at h
    have hh:=congrArg (fun n=>n%10) h
    have hp: X j%10=0:=by
      unfold X
      rw [show j+2=(j+1)+1 by omega,Nat.pow_succ,Nat.mul_mod]
      simp
    -- compare the actual last digits of the two literal numerals.
    have hKN:num (wK j)%10=1:=by
      simp only [wK,num]
      have h0:10^(j+3)%10=0:=by rw [show j+3=(j+2)+1 by omega,Nat.pow_succ,Nat.mul_mod];simp
      simp [Nat.add_mod,Nat.mul_mod,h0]
    have hYN:num (wY j)%10=9:=by
      simp only [wY,num]
      change (X j-1+X j*_)%10=9
      have hx:=xp j
      have hh: (X j-1)%10=9:=by omega
      simp [Nat.add_mod,Nat.mul_mod,hp,hh]
    change num (wK j)%10=num (wY j)%10 at hh
    rw [hKN,hYN] at hh
    omega
  have hKsafe:¬Palindrome (num (wK j)):=by
    intro h
    apply hYsafe
    unfold Palindrome at h ⊢
    rw [(reverse_pair j).2,←(reverse_pair j).1]
    exact h.symm
  refine ⟨?_,?_⟩
  · rw [hNY,←k_value,(reverse_pair j).1]
  · rw [←k_value]
    let root:=num (wK j)
    have h0:SafeComponent.Connected step Palindrome root root:=.refl
    have h1:=SafeComponent.Connected.forward h0 hKsafe
    have hsame:step (num (wK j))=step (num (wY j)):=by
      unfold step
      rw [(reverse_pair j).1,(reverse_pair j).2]
      omega
    rw [hsame] at h1
    have h2:=SafeComponent.Connected.backward h1 hYsafe
    rw [←hNY] at h2
    exact SafeComponent.Connected.backward h2 hsafe


namespace PalFour
open Fusion196.AdaptivePalRelay

def v0:Form:=⟨2,45,45,2,99,54,3,540⟩
def v1:Form:=⟨1,5,0,4,594,99,2,94⟩
def v2:Form:=⟨1,1,0,4,8,99,3,999⟩

theorem hv0:Valid v0:=by decide
theorem hv1:Valid v1:=by decide
theorem hv2:Valid v2:=by decide

theorem v0_step (j:Nat):step (num (wf v0 j))=num (wf v1 j) := by
  apply step_form _ _ _ hv0
  decide

theorem v1_step (j:Nat):step (num (wf v1 j))=num (wf v2 j) := by
  apply step_form _ _ _ hv1
  decide

theorem v0_safe (j:Nat):¬Palindrome (num (wf v0 j)) := by
  apply nonpal_gt _ _ hv0 <;> decide

theorem v1_safe (j:Nat):¬Palindrome (num (wf v1 j)) := by
  apply nonpal_gt _ _ hv1 <;> decide

theorem v2_safe (j:Nat):¬Palindrome (num (wf v2 j)) := by
  apply nonpal_lt _ _ hv2 <;> decide

theorem v2_eq (j:Nat):num (wf v2 j)=num (wY (2*j+1)) := by
  have hY:=y_value (2*j+1)
  have hx:X (2*j+1)=1000*(1+99*G j) := by
    unfold X
    rw [show 2*j+1+2=2*j+3 by omega,Nat.pow_add,gp]
    rw [show (10:Nat)^3=1000 by decide,Nat.mul_comm]
  rw [hx] at hY
  rw [wf_eval]
  simp only [v2,coeff,eval] 
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at hY
  -- normalize the two quadratic terms around the common atom G j * G j.
  have ha:G j*(1000*(99*G j))=99000*(G j*G j):=by
    calc _=(1000*99)*(G j*G j):=by ac_rfl
         _=_:=rfl
  rw [ha] at hY
  simp only [Nat.mul_assoc]
  omega

theorem pal4_path (j:Nat):
    step (step (num (wf v0 j)))=reverse10 ((10*X (2*j+1)-1)*(10*X (2*j+1)-1)) ∧
    SafeComponent.Connected step Palindrome ((10*X (2*j+1)-1)*(10*X (2*j+1)-1)) (num (wf v0 j)) := by
  let k:=2*j+1
  have hstep:step (step (num (wf v0 j)))=num (wY k):=by rw [v0_step,v1_step,v2_eq]
  have hYsafe:¬Palindrome (num (wY k)) := by
    rw [←v2_eq j]
    exact v2_safe j
  have hKsafe:¬Palindrome (num (wK k)):=by
    intro h
    apply hYsafe
    unfold Palindrome at h ⊢
    rw [(reverse_pair k).2,←(reverse_pair k).1]
    exact h.symm
  refine ⟨?_,?_⟩
  · rw [hstep,←k_value,(reverse_pair k).1]
  · rw [←k_value]
    let root:=num (wK k)
    have h0:SafeComponent.Connected step Palindrome root root:=.refl
    have h1:=SafeComponent.Connected.forward h0 hKsafe
    have hsame:step (num (wK k))=step (num (wY k)):=by
      unfold step
      rw [(reverse_pair k).1,(reverse_pair k).2]
      omega
    rw [hsame] at h1
    have h2:=SafeComponent.Connected.backward h1 hYsafe
    rw [←v2_eq j,←v1_step j] at h2
    have h3:=SafeComponent.Connected.backward h2 (v1_safe j)
    rw [←v0_step j] at h3
    exact SafeComponent.Connected.backward h3 (v0_safe j)

theorem pal4_widths (j:Nat):Full (wf v0 j) ∧ Full (wf v1 j) ∧
    width (wf v0 j)=4*j+7 ∧ width (wf v1 j)=4*j+7 := by
  refine ⟨wf_full _ _ hv0,wf_full _ _ hv1,?_,?_⟩
  · simp [wf,width,v0]; omega
  · simp [wf,width,v1]; omega

end PalFour

#print axioms Fusion196.SquareCenterAncestor.PalFour.pal4_path
#print axioms Fusion196.SquareCenterAncestor.PalFour.pal4_widths
#print axioms Fusion196.SquareCenterAncestor.widths
#print axioms Fusion196.SquareCenterAncestor.ancestor
end Fusion196.SquareCenterAncestor
