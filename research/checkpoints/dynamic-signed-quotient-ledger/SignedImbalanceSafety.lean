import DynamicSignedQuotientLedger

namespace Fusion196.DynamicSignedQuotientLedger
open Lychrel196 DecimalDigits ExactLengthResidues X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedVariables false
set_option maxHeartbeats 0

def hi (p : Nat→Nat)(i:Nat):Int := if 5≤p i then 1 else 0

def highMass (P : Nat):Int := sm (hi (paddedDigits P)) (axis P)

def signedImbalance (P : Nat):Int :=
  let d:=axis P
  let p:=paddedDigits P
  sm (fun i=>(mc p (i+1):Int)) d+sm (fun i=>bc (raw p d) (i+1)) d-highMass P

theorem double_bc (p : Nat→Nat)(h:∀i,p i≤9):
    ∀i, 0≤bc (fun j=>2*(p j:Int)) i ∧ bc (fun j=>2*(p j:Int)) i≤1 := by
  intro i
  induction i with
  | zero=>simp [bc]
  | succ i ih=>
    have hh:=h i
    simp only [bc]
    omega

theorem double_high (p : Nat→Nat)(h:∀i,p i≤9)(i:Nat):
    bc (fun j=>2*(p j:Int)) (i+1)=hi p i := by
  have hb:=double_bc p h i
  have hh:=h i
  unfold hi
  rw [bc]
  split <;> omega

theorem palindrome_quo_double (P : Nat)(h:Palindrome (11*P)):
    quoNext P=2*P:=by
  unfold quoNext step Palindrome at *
  rw [h]
  omega

/-- Exact digit-sum law for multiplying a padded quotient by two. No
assumption about the final carry or the change in the true width. -/
theorem double_sum (P d d' : Nat)(hp:P<10^d)(h1:d≤d')(h2:d'≤d+1)
    (hP':2*P<10^d'):
    sm (fun i=>(paddedDigits (2*P) i:Int)) d' =
      2*sm (fun i=>(paddedDigits P i:Int)) d-9*sm (hi (paddedDigits P)) d := by
  let p:=paddedDigits P
  let q:=fun i=>2*(p i:Int)
  have hV:=bc_value q d
  have hQ:iv q d=2*(P:Int):=by
    change iv (fun i=>2*(paddedDigits P i:Int)) d=_
    rw [iv_mul,iv_nat,paddedDigits_value _ _ hp]
  rw [hQ,iv_nat] at hV
  have hpow:(10:Int)^d=↑((10:Nat)^d):=(Int.natCast_pow 10 d).symm
  rw [hpow] at hV
  have hB:=double_bc p (fun j=>paddedDigits_bound _ _) d
  change 0≤bc q d ∧ bc q d≤1 at hB
  have hVlt:value (nd q) d<10^d:=value_lt_ten_pow _ _ (fun i _=>nd_bound _ _)
  have hFlat:d'=d→bc q d=0:=by
    intro hf
    by_cases hb:bc q d=0
    · exact hb
    · have hh:bc q d=1:=by omega
      rw [hh,Int.one_mul] at hV
      rw [hf] at hP'
      omega
  let f:=fun i:Nat=>if i<d then nd q i else (bc q d).toNat
  have hf0:∀i,i<d+1→f i≤9:=by
    intro i hi
    unfold f
    split
    · exact nd_bound _ _
    · omega
  have hfV:value f d=value (nd q) d:=by apply value_congr;intro i hi;simp [f,hi]
  have hfV2:value f (d+1)=2*P:=by
    rw [value,hfV]
    have hfd:f d=(bc q d).toNat:=by simp [f]
    rw [hfd]
    have hbc:(↑(bc q d).toNat:Int)=bc q d:=Int.toNat_of_nonneg (by omega)
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_mul,hbc]
    exact hV
  have hlf:2*P<10^(d+1):=Nat.lt_of_lt_of_le hP' (Nat.pow_le_pow_right (by decide) h2)
  have hh:=value_injective f (paddedDigits (2*P)) (d+1) hf0 (fun i _=>paddedDigits_bound _ i)
    (by rw [hfV2,paddedDigits_value _ _ hlf])
  have hh0:∀i,i<d→nd q i=paddedDigits (2*P) i:=by
    intro i hi
    have he:=hh i (by omega)
    simpa [f,hi] using he
  have hh1:(paddedDigits (2*P) d:Int)=bc q d:=by
    have h:=hh d (by omega)
    simp [f] at h
    omega
  have hS:sm (fun i=>(paddedDigits (2*P) i:Int)) d=sm (fun i=>(nd q i:Int)) d:=by
    apply sm_congr
    intro i hi
    rw [hh0 i hi]
  have hS':sm (fun i=>(paddedDigits (2*P) i:Int)) d'=sm (fun i=>(nd q i:Int)) d+bc q d:=by
    by_cases h:d'=d
    · rw [h,hS,hFlat h,Int.add_zero]
    · have hd:d'=d+1:=by omega
      rw [hd,sm,hS,hh1]
  have hm:sm (fun i=>bc q (i+1)) d=sm (hi p) d:=by
    apply sm_congr
    intro i hi
    exact double_high p (fun j=>paddedDigits_bound P j) i
  rw [hS']
  have h:=bc_sum q d
  change sm (fun i=>(nd q i:Int)) d+bc q d=sm (fun i=>2*(paddedDigits P i:Int)) d-9*sm (fun i=>bc q (i+1)) d at h
  rw [sm_mul,hm] at h
  exact h

theorem palindrome_carry_balance (P : Nat)(hp:0<P)(h:Palindrome (11*P)):
    signedImbalance P=0:=by
  have hQ:=palindrome_quo_double P h
  obtain ⟨hd,hP,hlo,hhi⟩:=source_width P hp
  obtain ⟨_,_,_,hQp⟩:=quo_step P hp
  obtain ⟨hd',hP',hlo',hhi'⟩:=source_width (quoNext P) hQp
  obtain ⟨h1,h2⟩:=axis_change P hp
  have hP2:2*P<10^axis (quoNext P):=by rw [←hQ];exact hP'
  have hdbl:=double_sum P (axis P) (axis (quoNext P)) hP h1 h2 hP2
  have hc:=charge_step P hp
  unfold charge carryBalance at hc
  unfold signedImbalance highMass
  change 2*sm (fun i=>(paddedDigits (quoNext P) i:Int)) (axis (quoNext P))-9*(axis (quoNext P):Int)=
     2*(2*sm (fun i=>(paddedDigits P i:Int)) (axis P)-9*(axis P:Int))+
     9*((axis P:Int)-2*(sm (fun i=>(mc (paddedDigits P) (i+1):Int)) (axis P)+
       sm (fun i=>bc (raw (paddedDigits P) (axis P)) (i+1)) (axis P))-
       (axis (quoNext P):Int)+(axis P:Int)) at hc
  have hsum:sm (fun i=>(paddedDigits (quoNext P) i:Int)) (axis (quoNext P))=
      sm (fun i=>(paddedDigits (2*P) i:Int)) (axis (quoNext P)):=by
    apply sm_congr
    intro i hi
    rw [hQ]
  rw [hsum,hdbl] at hc
  dsimp only
  omega

theorem signed_imbalance_safe (P : Nat)(hp:0<P)(h:signedImbalance P≠0):
    ¬Palindrome (11*P):=fun hpal=>h (palindrome_carry_balance P hp hpal)

#print axioms double_sum
#print axioms palindrome_carry_balance
#print axioms signed_imbalance_safe

end Fusion196.DynamicSignedQuotientLedger
