import ScalarRenewalMacroNumeric
namespace Fusion196.StrictGFDeficit
open DecimalDigits Lychrel196
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
open Fusion196.ScalarRenewalMacroNumeric
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Gdigits (d:Row)(m:Nat):Row:=surround 9 8 (comp d) m
def Fdigits (d:Row)(m:Nat):Row:=surround 1 7 (comp (Hdigits 1 d m)) (m+1)
def Gnum (d:Row)(m:Nat):Nat:=value (Gdigits d m) (m+2)
def Fnum (d:Row)(m:Nat):Nat:=value (Fdigits d m) (m+3)

theorem surround_bound (a b:Nat)(d:Row)(m:Nat)
    (ha:a≤9)(hb:b≤9)(hd:∀i,i<m→d i≤9):
    ∀i,i<m+2→surround a b d m i≤9:=by
  intro i hi
  unfold surround
  split
  · exact hb
  · split
    · exact ha
    · exact hd (i-1) (by omega)

theorem surround_canonical (a b:Nat)(d:Row)(m:Nat)
    (ha:a≤9)(hapos:0<a)(hb:b≤9)(hd:∀i,i<m→d i≤9):
    Canonical (value (surround a b d m) (m+2)) (surround a b d m) (m+2):=by
  refine ⟨by omega,surround_bound a b d m ha hb hd,?_,rfl⟩
  rw [show m+2-1=m+1 by omega]
  simpa [surround] using hapos

theorem comp_bound (d:Row)(m:Nat):∀i,i<m→comp d i≤9:=by
  intro i _
  unfold comp
  omega

theorem Gcanonical (d:Row)(m:Nat):Canonical (Gnum d m) (Gdigits d m) (m+2):=
  surround_canonical 9 8 (comp d) m (by decide) (by decide) (by decide) (comp_bound d m)

theorem Fcanonical (d:Row)(m:Nat):Canonical (Fnum d m) (Fdigits d m) (m+3):=
  surround_canonical 1 7 (comp (Hdigits 1 d m)) (m+1) (by decide) (by decide) (by decide)
    (comp_bound (Hdigits 1 d m) (m+1))

theorem Gnotpal (d:Row)(m:Nat):¬Palindrome (Gnum d m):=by
  intro h
  have hc:=Gcanonical d m
  have hq:∀i,i<m+2→Gdigits d m i=Gdigits d m (m+2-1-i):=
    (palindrome_value_iff (Gdigits d m) (m+2) hc.2.1 (Or.inr hc.2.2.1)).mp h
  have h0:=hq 0 (by omega)
  rw [show m+2-1-0=m+1 by omega] at h0
  simp [Gdigits,surround] at h0

theorem Fnotpal (d:Row)(m:Nat):¬Palindrome (Fnum d m):=by
  intro h
  have hc:=Fcanonical d m
  have hq:∀i,i<m+3→Fdigits d m i=Fdigits d m (m+3-1-i):=
    (palindrome_value_iff (Fdigits d m) (m+3) hc.2.1 (Or.inr hc.2.2.1)).mp h
  have h0:=hq 0 (by omega)
  rw [show m+3-1-0=(m+1)+1 by omega] at h0
  simp [Fdigits,surround] at h0

theorem Gvalue (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    Gnum d m+10*value d m+2=10^(m+2):=by
  unfold Gnum Gdigits
  rw [surround_value]
  have hc:=comp_value d m hd
  have e:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have e':10^(m+2)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

theorem first_step (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    step (Gnum d m)=Fnum d m:=by
  have hc:=Gcanonical d m
  unfold step
  rw [←hc.2.2.2,reverse10_value (Gdigits d m) (m+2) hc.2.1 (Or.inr hc.2.2.1)]
  unfold Gdigits Fnum Fdigits
  rw [surround_value,surround_reflect,surround_value,surround_value]
  rw [comp_reflect]
  have h0:=comp_value d m hd
  have h1:=comp_value (reflected d m) m (fun i hi=>hd (m-1-i) (by omega))
  have h2:=comp_value (Hdigits 1 d m) (m+1) (H_bound 1 d m (by decide) hd)
  have hH:=H_value 1 d m
  simp only [Nat.one_mul] at hH
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hPow':10^(m+2)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

theorem second_step (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (hzero:incCarry (Wraw 1 d m) (m+1)=0):
    step (Fnum d m)=Gnum (Jdigits 1 d m) (m+1):=by
  have hc:=Fcanonical d m
  unfold step
  rw [←hc.2.2.2,reverse10_value (Fdigits d m) (m+3) hc.2.1 (Or.inr hc.2.2.1)]
  unfold Fdigits Gnum Gdigits
  rw [surround_value,surround_reflect,surround_value,surround_value,comp_reflect]
  let H:=Hdigits 1 d m
  let J:=Jdigits 1 d m
  have h0:=comp_value H (m+1) (H_bound 1 d m (by decide) hd)
  have h1:=comp_value (reflected H (m+1)) (m+1)
    (fun i hi=>H_bound 1 d m (by decide) hd (m+1-1-i) (by omega))
  have h2:=comp_value J (m+1) (fun i _=>output_bounded _ _)
  have hJ:=J_value 1 d m
  rw [hzero] at hJ
  simp only [Nat.zero_mul,Nat.add_zero] at hJ
  change value J (m+1)=value H (m+1)+value (reflected H (m+1)) (m+1)+1 at hJ
  change
    1*10^(m+1+1)+10*value (comp H) (m+1)+7+
      (7*10^(m+1+1)+10*value (comp (reflected H (m+1))) (m+1)+1)=
        9*10^(m+1+1)+10*value (comp J) (m+1)+8
  have hPow:10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

def iter (d:Row)(m:Nat):Nat→Row
  |0=>d
  |t+1=>Jdigits 1 (iter d m t) (m+t)

theorem iter_bound (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    ∀t i,i<m+t→iter d m t i≤9:=by
  intro t
  cases t with
  |zero=>simpa [iter] using hd
  |succ t=>intro i _;exact output_bounded _ _

theorem even_orbit (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (hz:∀t,incCarry (Wraw 1 (iter d m t) (m+t)) (m+t+1)=0):
    ∀t,orbit (Gnum d m) (2*t)=Gnum (iter d m t) (m+t):=by
  intro t
  induction t with
  |zero=>rfl
  |succ t ih=>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    simp only [orbit]
    rw [ih,first_step _ _ (iter_bound d m hd t),second_step _ _ (iter_bound d m hd t) (hz t)]
    simp only [iter,Nat.add_assoc]

/-- A single finite padded deficit with genuine zero carry in every J
normalization gives one fixed positive decimal Lychrel seed.  There is no
separate infinite-ray or exterior/center matching assumption. -/
theorem existence (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (hz:∀t,incCarry (Wraw 1 (iter d m t) (m+t)) (m+t+1)=0):
    DecimalLychrelExistence:=by
  refine ⟨Gnum d m,?_⟩
  intro k
  by_cases he:k%2=0
  · rw [show k=2*(k/2) by omega,even_orbit d m hd hz]
    exact Gnotpal _ _
  · rw [show k=2*(k/2)+1 by omega]
    simp only [orbit]
    rw [even_orbit d m hd hz,first_step _ _ (iter_bound d m hd _)]
    exact Fnotpal _ _

#print axioms first_step
#print axioms second_step
#print axioms even_orbit
#print axioms existence
end Fusion196.StrictGFDeficit
