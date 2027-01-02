import GeneralizedQNumeric

namespace Fusion196.DerivativePhysicalBounds
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.GeneralizedQNumeric
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

/-- The highest 9-run of length at least a+2 makes the inner N2
product begin with 2 at the precise overlap position. -/
theorem inner_contact_interval (a l Z : Nat) (ha:2≤a) (hl:a+3≤l)
    (hZlo:10^(l-1)-10^(l-a-3)≤Z) (hZhi:Z<10^(l-1)) :
    2*10^(a+l-1)≤(2*10^a+9)*Z ∧
    (2*10^a+9)*Z<3*10^(a+l-1) := by
  let D:=10^a
  let E:=10^(l-a-3)
  let B:=10^(l-1)
  let F:=2*D+9
  have hD:100≤D:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hE:0<E:=pow_pos _
  have hB:B=100*D*E:=by
    unfold B D E
    rw [show (100:Nat)=10^2 by decide,←Nat.pow_add,←Nat.pow_add]
    congr 1; omega
  have hB':10^(a+l-1)=D*B:=by
    unfold D B
    rw [←Nat.pow_add]
    congr 1; omega
  have he:E≤B:=by
    rw [hB,show 100*D*E=E*(100*D) by ac_rfl]
    exact Nat.le_mul_of_pos_right E (by omega)
  have h1:=Nat.mul_le_mul_left F hZlo
  change F*(B-E)≤F*Z at h1
  have h2:=congrArg (fun t=>F*t) (Nat.sub_add_cancel he)
  simp only [Nat.mul_add] at h2
  have h3:F*E≤9*B:=by
    rw [hB,show 9*(100*D*E)=(900*D)*E by
      rw [show (900:Nat)=9*100 by decide]; ac_rfl]
    exact Nat.mul_le_mul_right E (by unfold F;omega)
  have h4:F*B=2*(D*B)+9*B:=by unfold F;rw [Nat.add_mul,Nat.mul_assoc]
  have hlo:2*(D*B)≤F*Z:=by omega
  have hhi:F*Z<3*(D*B):=by
    have hpos:0<F:=by unfold F;omega
    have hh:=Nat.mul_lt_mul_of_pos_left hZhi hpos
    change F*Z<F*B at hh
    have hz:9*B≤D*B:=Nat.mul_le_mul_right B (by omega)
    omega
  rw [hB']
  exact ⟨hlo,hhi⟩

/-- The coefficient F=2*10^a+9 has a nonzero last digit, and its
subtracted coefficient admits the exact padded reversal 8*10^a+2. -/
theorem F_phi (a : Nat) (ha:2≤a) :
    Phi (a+1) (2*10^a+9)=2*10^a-2 := by
  have hD:100≤10^a:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hp2:10^a=10^(a-1)*10:=by
    calc
      _ = 10^(a-1+1) := by congr 1; omega
      _ = _ := by rw [Nat.pow_succ]
  have hrev:=reverse_blocks a 1 8 2 (by omega) (by decide)
  rw [show paddedReverse 1 2=2 by decide +kernel] at hrev
  have hrev8:=reverse_high_zeros 1 (a-1) 8 (by decide)
  rw [show 1+(a-1)=a by omega,show paddedReverse 1 8=8 by decide +kernel] at hrev8
  rw [hrev8,show 10^1=10 by decide] at hrev
  have hpow:10*(10^(a-1)*8)=8*10^a:=by rw [hp2];ac_rfl
  rw [hpow] at hrev
  unfold Phi
  rw [show 2*10^a+9-1=8+10^a*2 by omega,hrev,Nat.pow_succ]
  omega


/-- A source whose exact derivative successor has the long-run
form cannot itself be palindromic. This does not require a
separate leading-unit analysis for the central repdigit 5 case. -/
theorem derivative_source_safe (n A a M l Z : Nat)
    (ha:2≤a) (hl:a+3≤l) (hM:l+a+2≤M)
    (hA:A<10^a) (hZ:Z<10^(l-1))
    (hn:n+A=A*10^M+(10^a-1)*Z)
    (hstep:step n+11*10^(a+l-1)=11*10^(M+a-1)+(2*10^a+9)*Z) :
    ¬Palindrome n := by
  let D:=10^a
  let T:=10^M
  let B:=10^(l-1)
  let P:=10^(a-1)
  have hD:100≤D:=Nat.pow_le_pow_right (by decide :0<10) ha
  have hB:100≤B:=by
    have he : (10:Nat)^2≤10^(l-1) := Nat.pow_le_pow_right (by decide :0<10) (by omega)
    exact he
  have hp1:10^(a+l-1)=D*B:=by unfold D B;rw [←Nat.pow_add];congr 1;omega
  have hp2:10^(M+a-1)=P*T:=by unfold P T;rw [←Nat.pow_add];congr 1;omega
  rw [hp1,hp2] at hstep
  change n+A=A*T+(D-1)*Z at hn
  have hzbal:((D-1)*Z)+Z=D*Z:=by
    have h:=congrArg (fun z=>z*Z) (Nat.sub_add_cancel (show 1≤D by omega))
    simp only [Nat.add_mul,Nat.one_mul] at h
    exact h
  have hstep':step n+11*(D*B)=11*P*T+(2*D+9)*Z:=by simpa only [Nat.mul_assoc] using hstep
  have hT:1000*(D*B)≤T:=by
    unfold D B T
    rw [show (1000:Nat)=10^3 by decide,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide :0<10) (by omega)
  intro hp
  have hnp:step n=n+n:=by
    unfold Palindrome at hp
    unfold step
    rw [hp]
  rw [hnp] at hstep'
  have ht:2*(A*T)+11*(D*B)=11*(P*T)+11*Z+2*A:=by
    simp only [Nat.add_mul,Nat.mul_add] at hstep'
    rw [show 2*D*Z=2*(D*Z) by ac_rfl] at hstep'
    rw [show 11*P*T=11*(P*T) by ac_rfl] at hstep'
    omega
  by_cases hsmall:2*A<11*P
  · have hh:=Nat.mul_le_mul_right T (show 2*A+1≤11*P by omega)
    simp only [Nat.add_mul,Nat.one_mul] at hh
    rw [show 2*A*T=2*(A*T) by ac_rfl,show 11*P*T=11*(P*T) by ac_rfl] at hh
    have hDB : 0<D*B := Nat.mul_pos (by omega) (by omega)
    omega
  · have hh:=Nat.mul_le_mul_right T (show 11*P≤2*A by omega)
    rw [show 2*A*T=2*(A*T) by ac_rfl,show 11*P*T=11*(P*T) by ac_rfl] at hh
    have hDB:D*100≤D*B:=Nat.mul_le_mul_left D hB
    have hBD:100*B≤D*B:=Nat.mul_le_mul_right B hD
    omega

/-- Palindromic positive outer coefficient with nonzero units. -/
theorem pal_cap_phi (a A : Nat) (ha:0<a) (_hA:A<10^a) (hU:A%10≠0)
    (hpal:paddedReverse a A=A) :
    A+Phi a A=11*10^(a-1) := by
  have hr:=reverse_predecessor_unit (a-1) A hU
  rw [show a-1+1=a by omega,hpal] at hr
  have hb:=paddedReverse_lt a (A-1)
  have hp:10^a=10^(a-1)*10:=by
    calc
      _ = 10^(a-1+1) := by congr 1; omega
      _ = _ := by rw [Nat.pow_succ]
  unfold Phi
  omega

theorem nine_run_phi (a : Nat) (ha:2≤a) :
    Phi a (10^a-1)=10^(a-1)+1 := by
  have hD:100≤10^a:=Nat.pow_le_pow_right (by decide :0<10) ha
  have h1:=reverse_high_zeros 1 (a-1) 1 (by decide)
  rw [show 1+(a-1)=a by omega,show paddedReverse 1 1=1 by decide +kernel,Nat.mul_one] at h1
  have hR:=reverse_complement a 1 (by omega)
  rw [h1] at hR
  unfold Phi
  omega

#print axioms pal_cap_phi
#print axioms nine_run_phi
#print axioms derivative_source_safe
#print axioms inner_contact_interval
#print axioms F_phi
end Fusion196.DerivativePhysicalBounds
