import P196.Dynamics.RepunitQuotients.MovingCuts.Complement
namespace Fusion196.VariableShiftOverlap
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.MovingCutComplement
set_option autoImplicit false
set_option warningAsError true
local notation "R" => paddedReverse

def high (k J U : Nat) : Nat := U+10^k*J
def lowComp (p r U : Nat) : Nat := r+10^p*U
def word (p k m J r U W : Nat) : Nat :=
  num (k+p) m (high k J U) W (10^(k+p)-1-lowComp p r U)

theorem high_reverse (p k J U : Nat) (hJ:J<10^p) (hU:U<10^k) :
    R (k+p) (high k J U)=R p J+10^p*R k U := by
  exact reverse_blocks k p U J hU hJ

theorem low_reverse (p k r U : Nat) (hr:r<10^p) (hU:U<10^k) :
    R (k+p) (lowComp p r U)=R k U+10^k*R p r := by
  rw [Nat.add_comm k p]
  exact reverse_blocks p k r U hr hU

theorem cap_bound (p k r U : Nat) (hr:r<10^p) (hU:U<10^k) :
    lowComp p r U<10^(k+p) := by
  have h:=Nat.mul_le_mul_left (10^p) (show U+1≤10^k by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  unfold lowComp
  rw [Nat.pow_add,Nat.mul_comm (10^k) (10^p)]
  omega

theorem cap_update (p k J r U J' r' U' l h : Nat)
    (hJ:J<10^p) (hr:r<10^p) (hU:U<10^k)
    (hr':r'<10^p) (hU':U'<10^k)
    (hJm:J'+R p r+l=J+10^p)
    (hrm:r'+R p J+10^p*h=r+10^p)
    (hUm:U'+R k U+1=U+h+l*10^k) :
    (10^(k+p)-1-lowComp p r U)+R (k+p) (high k J U)=
      (10^(k+p)-1-lowComp p r' U')+10^(k+p)*l ∧
    high k J U+R (k+p) (10^(k+p)-1-lowComp p r U)+h=high k J' U' := by
  have hv:=cap_bound p k r U hr hU
  have hv':=cap_bound p k r' U' hr' hU'
  have hrevA:=high_reverse p k J U hJ hU
  have hrevV:=low_reverse p k r U hr hU
  have hc:=reverse_complement (k+p) (lowComp p r U) hv
  have hU1:=congrArg (fun n=>10^p*n) hUm
  have hJ1:=congrArg (fun n=>10^k*n) hJm
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hU1 hJ1
  rw [hrevV] at hc
  constructor
  · rw [hrevA]
    unfold lowComp at *
    simp only [Nat.pow_add] at *
    rw [Nat.mul_comm (10^k) (10^p)] at hv hv' ⊢
    have hL:10^p*(l*10^k)=10^p*10^k*l:=by ac_rfl
    rw [hL] at hU1
    omega
  · unfold high
    simp only [Nat.pow_add] at *
    have hL:10^k*l=l*10^k:=Nat.mul_comm _ _
    rw [hL] at hJ1
    omega

theorem step_flat (p k m J r U W J' r' U' W' l h : Nat)
    (hp:0<p) (hJ:J<10^p) (hr:r<10^p) (hU:U<10^k)
    (hW:W<10^m) (hr':r'<10^p) (hU':U'<10^k)
    (hlead:10^(k+p-1)≤high k J U)
    (hAb:high k J U<10^(k+p))
    (hJm:J'+R p r+l=J+10^p)
    (hrm:r'+R p J+10^p*h=r+10^p)
    (hUm:U'+R k U+1=U+h+l*10^k)
    (hWm:W+R m W+l=W'+10^m*h) :
    step (word p k m J r U W)=word p k m J' r' U' W' := by
  have hv:=cap_bound p k r U hr hU
  have hz:10^(k+p)-1-lowComp p r U<10^(k+p):=by omega
  obtain ⟨hlo,hhi⟩:=cap_update p k J r U J' r' U' l h hJ hr hU hr' hU' hJm hrm hUm
  unfold word
  have q:=step_carries (k+p) m (high k J U) W (10^(k+p)-1-lowComp p r U)
    (high k J' U') W' (10^(k+p)-1-lowComp p r' U') l h 0 0
    (by omega) hAb hlead hW hz hlo hWm (by simpa using hhi)
  simpa using q

theorem step_grow (p k m J r U W J' r' U' W' l h Ug kap : Nat)
    (hp:0<p) (hJ:J<10^p) (hr:r<10^p) (hU:U<10^(k+1))
    (hW:W<10^m) (hr':r'<10^p) (hU':U'<10^(k+1))
    (hLead:10^(k+1+p-1)≤high (k+1) J U)
    (hAb:high (k+1) J U<10^(k+1+p))
    (hJm:J'+R p r+l=J+10^p)
    (hrm:r'+R p J+10^p*h=r+10^p)
    (hUm:U'+R (k+1) U+1=U+h+l*10^(k+1))
    (hWm:W+R m W+l=W'+10^m*h)
    (hsplit:U'=10*Ug+kap) :
    step (word p (k+1) m J r U W)=
      word (p+1) k (m+1) J' (r'+10^p*kap) Ug (W'+10^m*kap) := by
  have hv:=cap_bound p (k+1) r U hr hU
  have hz:10^(k+1+p)-1-lowComp p r U<10^(k+1+p):=by omega
  obtain ⟨hlo,hhi⟩:=cap_update p (k+1) J r U J' r' U' l h hJ hr hU hr' hU' hJm hrm hUm
  have hV:lowComp p r' U'=lowComp (p+1) (r'+10^p*kap) Ug:=by
    unfold lowComp
    rw [hsplit,Nat.pow_succ]
    simp only [Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  have hA:high (k+1) J' U'=10^1*high k J' Ug+kap:=by
    unfold high
    rw [hsplit,Nat.pow_succ,Nat.pow_one]
    simp only [Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  rw [hA] at hhi
  rw [hV] at hlo
  unfold word
  have q:=step_carries (k+1+p) m (high (k+1) J U) W
    (10^(k+1+p)-1-lowComp p r U) (high k J' Ug) W'
    (10^(k+1+p)-1-lowComp (p+1) (r'+10^p*kap) Ug) l h 1 kap
    (by omega) hAb hLead hW hz hlo hWm hhi
  simpa only [show k+1+p=k+(p+1) by omega] using q

#print axioms Fusion196.VariableShiftOverlap.cap_update
#print axioms Fusion196.VariableShiftOverlap.step_flat
#print axioms Fusion196.VariableShiftOverlap.step_grow
end Fusion196.VariableShiftOverlap
