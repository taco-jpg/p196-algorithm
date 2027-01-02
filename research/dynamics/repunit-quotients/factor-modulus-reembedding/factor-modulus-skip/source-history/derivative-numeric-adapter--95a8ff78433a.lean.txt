import RunDerivativeOracle
import P196.Foundations.SafeComponent

namespace Fusion196.DerivativeNumericAdapter
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

def rank (j h g : Nat) (rs : List Run) := j+length ((h,g)::rs)
def bits9 (j h g : Nat) (rs : List Run) := 10^j*mask ((h,g)::rs)

def N (a A B C j h g : Nat) (rs : List Run) :=
  num (whole a A B C j h g rs)

/-- A numeric adapter with a scaled reflected mask. In particular no
negative exponent or unstated padded-width convention occurs when c>a. -/
theorem step_balanced (a A b B c C j h g W : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hb:0<B) (hB:B<10^b) (hba:b≤a) (hbj:b≤j)
    (hc:0<C) (hC:C<10^c) (hcU:C%10≠0) (hpos:0<h)
    (rs : List Run) (hr:Good c ((h,g)::rs))
    (hW:10^a*paddedReverse (rank j h g rs) (bits9 j h g rs)=10^c*W) :
    step (N a A B C j h g rs)+B+11*10^(a+length ((h,g)::rs)-1)=
      (A+10^(a-b)*Phi b B)*10^(rank j h g rs)+paddedReverse a A+
      C*bits9 j h g rs+Phi c C*W := by
  let M:=rank j h g rs
  let Z:=bits9 j h g rs
  let n:=N a A B C j h g rs
  let L:=11*10^(a+length ((h,g)::rs)-1)
  have hn:=whole_num a A b B c C j h g hb hB hbj hc hC rs hr
  change n+B=A*10^M+C*Z at hn
  have hR:=derivative_balance a A b B c C j h g ha hlo hA hb hB hba hbj hc hC hcU hpos rs hr
  change 10^c*(reverse10 n+L)=
    10^c*(paddedReverse a A+10^(M+a-b)*Phi b B)+
      10^a*Phi c C*paddedReverse M Z at hR
  have hprod:10^a*Phi c C*paddedReverse M Z=10^c*(Phi c C*W):=by
    rw [show 10^a*Phi c C*paddedReverse M Z=
      (10^a*paddedReverse M Z)*Phi c C by ac_rfl,hW]
    ac_rfl
  rw [hprod,←Nat.mul_add] at hR
  have hrev:=Nat.eq_of_mul_eq_mul_left (pow_pos c) hR
  have hpow:10^(M+a-b)=10^M*10^(a-b):=by
    rw [←Nat.pow_add,show M+(a-b)=M+a-b by omega]
  rw [hpow] at hrev
  have hmid:10^M*10^(a-b)*Phi b B=10^(a-b)*Phi b B*10^M:=by ac_rfl
  rw [hmid] at hrev
  change n+reverse10 n+B+L=
    (A+10^(a-b)*Phi b B)*10^M+paddedReverse a A+C*Z+Phi c C*W
  rw [Nat.add_mul]
  omega

/-- When b=a, B=A is palindromic and its complement cap satisfies
A+Phi=11*10^(a−1), the outer part becomes independent of A's digits. -/
theorem derivative_pal_cap (a A c C j h g W : Nat)
    (ha:0<a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hAj:a≤j) (hAp:paddedReverse a A=A)
    (hPhi:A+Phi a A=11*10^(a-1))
    (hc:0<C) (hC:C<10^c) (hcU:C%10≠0) (hpos:0<h)
    (rs : List Run) (hr:Good c ((h,g)::rs))
    (hW:10^a*paddedReverse (rank j h g rs) (bits9 j h g rs)=10^c*W) :
    step (N a A A C j h g rs)+11*10^(a+length ((h,g)::rs)-1)=
      11*10^(rank j h g rs+a-1)+C*bits9 j h g rs+Phi c C*W := by
  have hp:0<10^(a-1):=pow_pos _
  have he:=step_balanced a A a A c C j h g W ha hlo hA (by omega) hA (by omega) hAj
    hc hC hcU hpos rs hr hW
  rw [show a-a=0 by omega,Nat.pow_zero,Nat.one_mul,hAp,hPhi] at he
  have hpow:10^(a-1)*10^(rank j h g rs)=10^(rank j h g rs+a-1):=by
    rw [←Nat.pow_add,show a-1+rank j h g rs=rank j h g rs+a-1 by omega]
  rw [Nat.mul_assoc,hpow] at he
  omega

theorem pal_mask_reflect (M Z : Nat) (hM:0<M) (hZ:Z<10^(M-1))
    (hpal:paddedReverse (M-1) Z=Z) :
    paddedReverse M Z=10*Z := by
  have h:=reverse_high_zeros (M-1) 1 Z hZ
  rw [show M-1+1=M by omega,hpal] at h
  exact h

/-- The generalized N source (C=10^a-1) from the literal Q family.
The coefficient complement identity is supplied by actual digit grammar,
not by changing the reverse-add definition. -/
theorem generalized_N_step (a A j h g : Nat)
    (ha:2≤a) (hlo:10^(a-1)≤A) (hA:A<10^a)
    (hAj:a≤j) (hAp:paddedReverse a A=A)
    (hPhi:A+Phi a A=11*10^(a-1))
    (rs : List Run) (hr:Good a ((h,g)::rs))
    (hpos:0<h)
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs)
    (hCphi:Phi a (10^a-1)=10^(a-1)+1) :
    step (N a A A (10^a-1) j h g rs)+11*10^(a+length ((h,g)::rs)-1)=
      11*10^(rank j h g rs+a-1)+(2*10^a+9)*bits9 j h g rs := by
  have hP:10≤10^a:=by
    have he : (10:Nat)^1≤10^a := Nat.pow_le_pow_right (by decide :0<10) (by omega)
    simpa using he
  have hmod:10^a%10=0:=by
    have h:=show 10^a=10^(a-1)*10 by
      calc
        _ = 10^(a-1+1):=by congr 1; omega
        _ = _ := by simp [Nat.pow_succ]
    rw [h,Nat.mul_mod]
    simp
  have hu:(10^a-1)%10≠0:=by omega
  have hM:0<rank j h g rs:=by simp [rank,length]; omega
  have hW:10^a*paddedReverse (rank j h g rs) (bits9 j h g rs)=
      10^a*(10*bits9 j h g rs):=by rw [pal_mask_reflect _ _ hM hZ hpal]
  have he:=derivative_pal_cap a A a (10^a-1) j h g (10*bits9 j h g rs)
    (by omega) hlo hA hAj hAp hPhi (by omega) (by omega) hu hpos rs hr hW
  rw [hCphi] at he
  have hpow:10^(a-1)*10=10^a:=by
    calc
      _ = 10^(a-1+1):=by simp [Nat.pow_succ]
      _ = _ := by congr 1; omega
  have hmid:(10^a-1)*bits9 j h g rs+
      (10^(a-1)+1)*(10*bits9 j h g rs)=(2*10^a+9)*bits9 j h g rs:=by
    rw [←Nat.mul_assoc,Nat.add_mul,hpow,Nat.one_mul,←Nat.add_mul]
    have heq : 10^a-1+(10^a+10)=2*10^a+9 := by omega
    rw [heq]
  omega

/-- Exact cyclotomic mask exchange: two actual canonical derivative inputs
have an identical numeric first successor. S' = rho S and the actual
coefficient grammar equations are explicit hypotheses here. -/
theorem cyclotomic_common_next (u A A' C C' j h g h' g' rho : Nat)
    (hu:4≤u)
    (rs rs' : List Run)
    (hpos:0<h) (hpos':0<h')
    (hAlo:10^(3*u-1-1)≤A) (hAhi:A<10^(3*u-1))
    (hA'lo:10^(u-1-1)≤A') (hA'hi:A'<10^(u-1))
    (hj:3*u-1≤j)
    (hAp:paddedReverse (3*u-1) A=A)
    (hAp':paddedReverse (u-1) A'=A')
    (hPhiA:A+Phi (3*u-1) A=11*10^(3*u-1-1))
    (hPhiA':A'+Phi (u-1) A'=11*10^(u-1-1))
    (hc:0<C) (hChi:C<10^(3*u)) (hcU:C%10≠0)
    (hc':0<C') (hC'hi:C'<10^u) (hcU':C'%10≠0)
    (hGood:Good (3*u) ((h,g)::rs))
    (hGood':Good u ((h',g')::rs'))
    (hZ:bits9 j h g rs<10^(rank j h g rs-1))
    (hZ':bits9 j h' g' rs'<10^(rank j h' g' rs'-1))
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs)
    (hpal':paddedReverse (rank j h' g' rs'-1) (bits9 j h' g' rs')=bits9 j h' g' rs')
    (hRank:rank j h' g' rs'=rank j h g rs+2*u)
    (hMask:bits9 j h' g' rs'=rho*bits9 j h g rs)
    (hCoeff:C+Phi (3*u) C=11*10^(u-1)*rho)
    (hCoeff':C'+Phi u C'=11*10^(u-1)) :
    step (N (3*u-1) A A C j h g rs)=step (N (u-1) A' A' C' j h' g' rs') := by
  have hM:0<rank j h g rs:=by simp [rank,length]; omega
  have hM':0<rank j h' g' rs':=by omega
  have hW:10^(3*u-1)*paddedReverse (rank j h g rs) (bits9 j h g rs)=
      10^(3*u)*bits9 j h g rs:=by
    rw [pal_mask_reflect _ _ hM hZ hpal]
    have hp:10^(3*u) = 10^(3*u-1)*10 := by
      calc
        _ = 10^(3*u-1+1) := by congr 1; omega
        _ = _ := by rw [Nat.pow_succ]
    rw [hp, Nat.mul_assoc]
  have hW':10^(u-1)*paddedReverse (rank j h' g' rs') (bits9 j h' g' rs')=
      10^u*bits9 j h' g' rs':=by
    rw [pal_mask_reflect _ _ hM' hZ' hpal']
    have hp:10^u = 10^(u-1)*10 := by
      calc
        _ = 10^(u-1+1) := by congr 1; omega
        _ = _ := by rw [Nat.pow_succ]
    rw [hp, Nat.mul_assoc]
  have h1:=derivative_pal_cap (3*u-1) A (3*u) C j h g (bits9 j h g rs)
    (by omega) hAlo hAhi hj hAp hPhiA hc hChi hcU hpos rs hGood hW
  have h2:=derivative_pal_cap (u-1) A' u C' j h' g' (bits9 j h' g' rs')
    (by omega) hA'lo hA'hi (by omega) hAp' hPhiA' hc' hC'hi hcU' hpos' rs' hGood' hW'
  rw [Nat.add_assoc,←Nat.add_mul,hCoeff] at h1
  rw [Nat.add_assoc,←Nat.add_mul,hCoeff',hMask] at h2
  have hp:rank j h' g' rs'+(u-1)-1=rank j h g rs+(3*u-1)-1:=by omega
  rw [hp] at h2
  have hl:length ((h',g')::rs')=length ((h,g)::rs)+2*u:=by unfold rank at hRank; omega
  have hq:(u-1)+length ((h',g')::rs')-1=(3*u-1)+length ((h,g)::rs)-1:=by omega
  rw [hq] at h2
  have hm:11*10^(u-1)*(rho*bits9 j h g rs)=
      11*10^(u-1)*rho*bits9 j h g rs:=by ac_rfl
  rw [hm] at h2
  omega

theorem connected_of_same_next (n m : Nat) (h:step n=step m)
    (hn:¬Palindrome n) (hm:¬Palindrome m) :
    SafeComponent.Connected step Palindrome n m := by
  apply SafeComponent.Connected.backward
  · rw [←h]
    exact SafeComponent.Connected.forward SafeComponent.Connected.refl hn
  · exact hm

#print axioms step_balanced
#print axioms generalized_N_step
#print axioms cyclotomic_common_next
#print axioms connected_of_same_next
end Fusion196.DerivativeNumericAdapter
