import NegativeDerivativeRegulator

namespace Fusion196.DerivativeSignSwitch
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle (Phi)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact positive to negative complement reembedding. All coefficient
divisions are expressed as exact products; the low cap B is independent
of the upper A, and the literal signed value is preserved. -/
theorem positive_to_negative (M l e A B C Z A' B' C' n' : Nat)
    (hM:2*l+1≤M) (hZ:Z≤10^(M-1-l)-10^l)
    (hA:A'*10^(l+1+2*e)=A*10^(l+1)+C)
    (hB:B+B'=C*10^l) (hC:C'*10^e=C)
    (hn:n'+B'+C'*(10^e*((10^(M-1-l)-10^l)-Z))=A'*10^(M+2*e)) :
    n'=A*10^M+B+C*Z := by
  let T:=10^(M-1-l)-10^l
  have hT:10^l≤10^(M-1-l):=Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have h1:=congrArg (fun t=>C*t) (Nat.sub_add_cancel hZ)
  simp only [Nat.mul_add] at h1
  change C*(T-Z)+C*Z=C*T at h1
  have h2:=congrArg (fun t=>C*t) (Nat.sub_add_cancel hT)
  simp only [Nat.mul_add] at h2
  change C*T+C*10^l=C*10^(M-1-l) at h2
  have h3:=congrArg (fun t=>t*10^(M-1-l)) hA
  simp only [Nat.add_mul,Nat.mul_assoc] at h3
  rw [←Nat.pow_add,←Nat.pow_add,show l+1+2*e+(M-1-l)=M+2*e by omega,
    show l+1+(M-1-l)=M by omega] at h3
  change n'+B'+C'*(10^e*(T-Z))=A'*10^(M+2*e) at hn
  rw [←Nat.mul_assoc,hC] at hn
  omega

/-- Exact reciprocal sign flip. The same geometry can consume or
create a pair of outer runs depending on the chosen interval. -/
theorem negative_to_positive (M l e A B C Z A' B' C' n : Nat)
    (hM:2*l+1≤M) (hZ:Z≤10^(M-1-l)-10^l)
    (hA:A'*10^(l+1+2*e)+C=A*10^(l+1))
    (hB:B+B'=C*10^l) (hC:C'*10^e=C)
    (hn:n+B+C*Z=A*10^M) :
    n=A'*10^(M+2*e)+B'+C'*(10^e*((10^(M-1-l)-10^l)-Z)) := by
  let T:=10^(M-1-l)-10^l
  have hT:10^l≤10^(M-1-l):=Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have h1:=congrArg (fun t=>C*t) (Nat.sub_add_cancel hZ)
  simp only [Nat.mul_add] at h1
  change C*(T-Z)+C*Z=C*T at h1
  have h2:=congrArg (fun t=>C*t) (Nat.sub_add_cancel hT)
  simp only [Nat.mul_add] at h2
  change C*T+C*10^l=C*10^(M-1-l) at h2
  have h3:=congrArg (fun t=>t*10^(M-1-l)) hA
  simp only [Nat.add_mul,Nat.mul_assoc] at h3
  rw [←Nat.pow_add,←Nat.pow_add,show l+1+2*e+(M-1-l)=M+2*e by omega,
    show l+1+(M-1-l)=M by omega] at h3
  change n=A'*10^(M+2*e)+B'+C'*(10^e*(T-Z))
  rw [←Nat.mul_assoc,hC]
  omega

/-- If the complement interval lies strictly outside the old first
run, the new actual initial zero stock is l+e. A nondepleting such
switch forces the new amplitude to be exactly one. The theorem
states the precise low-cap bounds, not a claim about other switches. -/
theorem nondepleting_added_run_unit (j l e B B' C C' : Nat)
    (hB:B<10^j) (hB':B'<10^(l+e)) (hj:j≤l+e)
    (hC:C'*10^e=C) (hLow:B+B'=C*10^l) (hPos:0<C') :
    C'=1 := by
  have hpow:10^j≤10^(l+e):=Nat.pow_le_pow_right (by decide :0<10) hj
  rw [←hC,show C'*10^e*10^l=C'*10^(l+e) by rw [Nat.pow_add];ac_rfl] at hLow
  by_cases he:2≤C'
  · have hmul:=Nat.mul_le_mul_right (10^(l+e)) he
    omega
  · omega

/-- Every genuine separated coefficient update is in residue two;
reversal is the original padded decimal reversal. -/
theorem updated_coeff_mod9 (c C k : Nat) (hc:0<C) (hC:C<10^c) :
    (C+10^k*Phi c C)%9=2 := by
  have hR:=paddedReverse_mod9 c (C-1) (by omega)
  have hpow:=ten_pow_mod9 c
  have hphi:paddedReverse c (C-1)+Phi c C=10^c:=by
    unfold Phi
    have hp:=paddedReverse_lt c (C-1)
    omega
  have hm:=congrArg (fun t=>t%9) hphi
  change (paddedReverse c (C-1)+Phi c C)%9=10^c%9 at hm
  rw [Nat.add_mod,hR,hpow] at hm
  rw [Nat.add_mod,Nat.mul_mod,ten_pow_mod9,Nat.one_mul,Nat.mod_mod]
  omega

theorem no_nondepleting_after_coeff_step (j l e B B' C C' : Nat)
    (hB:B<10^j) (hB':B'<10^(l+e)) (hj:j≤l+e)
    (hC:C'*10^e=C) (hLow:B+B'=C*10^l) (hPos:0<C')
    (hRes:C%9=2) : False := by
  have he:=nondepleting_added_run_unit j l e B B' C C' hB hB' hj hC hLow hPos
  rw [he,Nat.one_mul] at hC
  rw [←hC,ten_pow_mod9] at hRes
  omega

#print axioms positive_to_negative
#print axioms negative_to_positive
#print axioms nondepleting_added_run_unit
#print axioms updated_coeff_mod9
#print axioms no_nondepleting_after_coeff_step
end Fusion196.DerivativeSignSwitch
