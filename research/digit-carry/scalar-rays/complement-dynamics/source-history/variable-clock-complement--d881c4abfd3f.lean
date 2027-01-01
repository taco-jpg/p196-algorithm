import GeneralGFReducedRay
namespace Fusion196.VariableClockComplement
open DecimalDigits Lychrel196 FoldedDecimal
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
open Fusion196.ScalarRenewalMacroNumeric Fusion196.StrictGFDeficit
open Fusion196.GeneralGFReducedRay
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def Fbody (d:Row)(m:Nat):Row:=output (plusOne (Sraw d m))
def FC (d:Row)(m:Nat):Nat:=incCarry (Sraw d m) m

theorem FC_bit (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):FC d m≤1:=
  inc_bit _ _ (columnSum_bounded d m hd) _ (by omega)

theorem Fbody_value (d:Row)(m:Nat)(hm:0<m):
    value (Fbody d m) m+FC d m*10^m=value d m+value (reflected d m) m+1:=by
  have hz:=value_output (plusOne (Sraw d m)) m
  have hS:value (Sraw d m) m=value d m+value (reflected d m) m:=by
    unfold Sraw columnSum
    exact value_add _ _ _
  have hP:value (plusOne (Sraw d m)) m=value (Sraw d m) m+1:=by
    unfold plusOne
    rw [value_add,oneUnit_value m hm]
  rw [hP,hS] at hz
  simpa [Fbody,FC,incCarry,show m≠0 by omega] using hz

theorem flat_step (a b:Nat)(d:Row)(m:Nat)
    (ha:0<a)(ha9:a≤9)(hb:b≤9)(hc:a+b≤9)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (hf:a+b+1-FC d m≤9):
    step (num a b d m)=num (a+b+1-FC d m) (a+b) (Fbody d m) m ∧
      Canonical (num (a+b+1-FC d m) (a+b) (Fbody d m) m)
        (surround (a+b+1-FC d m) (a+b) (comp (Fbody d m)) m) (m+2):=by
  let C:=FC d m
  have hC:C≤1:=FC_bit d m hd
  have hcan:=surround_canonical a b (comp d) m ha9 ha hb (comp_bound d m)
  refine ⟨?_,surround_canonical _ _ _ _ hf (by change 0<a+b+1-C;omega) hc (comp_bound _ _)⟩
  unfold step num
  rw [reverse10_value _ _ hcan.2.1 (Or.inr hcan.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value,comp_reflect]
  have h0:=comp_value d m hd
  have h1:=comp_value (reflected d m) m (fun i hi=>hd (m-1-i) (by omega))
  have h2:=comp_value (Fbody d m) m (fun i _=>output_bounded _ _)
  have hF:=Fbody_value d m hm
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hE:a+b+1=(a+b+1-C)+C:=by omega
  have hM:a*10^(m+1)+b*10^(m+1)+10^(m+1)=
      (a+b+1-C)*10^(m+1)+10*(C*10^m):=by
    calc
      _=(a+b+1)*10^(m+1):=by simp [Nat.add_mul,Nat.add_assoc]
      _=((a+b+1-C)+C)*10^(m+1):=by rw [←hE]
      _=_:=by rw [Nat.add_mul,hPow];simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  change a*10^(m+1)+10*value (comp d) m+b+
      (b*10^(m+1)+10*value (comp (reflected d m)) m+a)=
      (a+b+1-C)*10^(m+1)+10*value (comp (Fbody d m)) m+(a+b)
  change value (Fbody d m) m+C*10^m=value d m+value (reflected d m) m+1 at hF
  omega

def G9body (d:Row)(m:Nat):Row:=fun i=>if i<m then Fbody d m i else 9

theorem G9body_bound (d:Row)(m:Nat):∀i,i<m+1→G9body d m i≤9:=by
  intro i _
  unfold G9body
  split
  · exact output_bounded _ _
  · decide

theorem G9body_value (d:Row)(m:Nat):value (G9body d m) (m+1)=9*10^m+value (Fbody d m) m:=by
  have h:value (G9body d m) m=value (Fbody d m) m:=by
    apply value_congr
    intro i hi
    simp [G9body,hi]
  simp only [value,h,G9body,Nat.lt_irrefl,if_false]
  omega

theorem growth9_step (a b:Nat)(d:Row)(m:Nat)
    (ha:0<a)(ha9:a≤9)(hb:b≤9)(hc:a+b=9)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (hz:FC d m=0):
    step (num a b d m)=num 1 9 (G9body d m) (m+1):=by
  have hcan:=surround_canonical a b (comp d) m ha9 ha hb (comp_bound d m)
  unfold step num
  rw [reverse10_value _ _ hcan.2.1 (Or.inr hcan.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value,comp_reflect]
  have h0:=comp_value d m hd
  have h1:=comp_value (reflected d m) m (fun i hi=>hd (m-1-i) (by omega))
  have h2:=comp_value (G9body d m) (m+1) (G9body_bound d m)
  have hF:=Fbody_value d m hm
  rw [hz,Nat.zero_mul,Nat.add_zero] at hF
  have hG:=G9body_value d m
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hPow':10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  have hM:a*10^(m+1)+b*10^(m+1)=9*10^(m+1):=by rw [←Nat.add_mul,hc]
  omega

structure DefState where
  a:Nat
  b:Nat
  m:Nat
  d:Row

def Valid (x:DefState):Prop:=
  0<x.a∧x.a≤9∧x.b≤9∧0<x.m∧∀i,i<x.m→x.d i≤9

def numeral (x:DefState):Nat:=num x.a x.b x.d x.m

def next (x:DefState):DefState:=
  let c:=x.a+x.b
  if 10≤c then ⟨1,c-10,x.m+1,Hdigits (18-c) x.d x.m⟩
  else if c=9∧FC x.d x.m=0 then ⟨1,9,x.m+1,G9body x.d x.m⟩
  else ⟨c+1-FC x.d x.m,c,x.m,Fbody x.d x.m⟩

theorem next_valid (x:DefState)(h:Valid x):Valid (next x):=by
  obtain ⟨ha,ha9,hb,hm,hd⟩:=h
  simp only [next]
  split
  · rename_i hg
    change 0<1 ∧ 1≤9 ∧ x.a+x.b-10≤9 ∧ 0<x.m+1 ∧ _
    exact ⟨by decide,by decide,by omega,by omega,H_bound8 _ _ _ (by omega) hd⟩
  · rename_i hn
    split
    · change 0<1∧1≤9∧9≤9∧0<x.m+1∧_
      exact ⟨by decide,by decide,by decide,by omega,G9body_bound _ _⟩
    · rename_i hf
      have hC:=FC_bit x.d x.m hd
      have hA:x.a+x.b+1-FC x.d x.m≤9:=by
        by_cases hc:x.a+x.b=9
        · have hC1:FC x.d x.m=1:=by omega
          omega
        · omega
      change 0<x.a+x.b+1-FC x.d x.m∧_∧x.a+x.b≤9∧0<x.m∧_
      exact ⟨by omega,hA,by omega,hm,fun i _=>output_bounded _ i⟩

theorem next_numeric (x:DefState)(h:Valid x):step (numeral x)=numeral (next x):=by
  obtain ⟨ha,ha9,hb,hm,hd⟩:=h
  simp only [next,numeral]
  split
  · rename_i hg
    exact first_growth _ _ _ _ ha ha9 hb hg hd
  · rename_i hn
    split
    · rename_i hg
      exact growth9_step _ _ _ _ ha ha9 hb hg.1 hm hd hg.2
    · rename_i hf
      have hC:=FC_bit x.d x.m hd
      have hA:x.a+x.b+1-FC x.d x.m≤9:=by
        by_cases hc:x.a+x.b=9
        · have hC1:FC x.d x.m=1:=by omega
          omega
        · omega
      exact (flat_step _ _ _ _ ha ha9 hb (by omega) hm hd hA).1

def iter (x:DefState):Nat→DefState
  |0=>x
  |t+1=>next (iter x t)

theorem valid_iter (x:DefState)(h:Valid x):∀t,Valid (iter x t):=by
  intro t
  induction t with
  |zero=>exact h
  |succ t ih=>exact next_valid _ ih

theorem orbit_match (x:DefState)(h:Valid x):∀t,orbit (numeral x) t=numeral (iter x t):=by
  intro t
  induction t with
  |zero=>rfl
  |succ t ih=>
    simp only [orbit,iter]
    rw [ih,next_numeric _ (valid_iter x h t)]

/-- Every clock is selected by the actual normalized carry, including
the c9 growth boundary; no existential calendar has been introduced. -/
theorem variable_clock_existence (x:DefState)(h:Valid x)
    (hs:∀t,¬Palindrome (numeral (iter x t))):DecimalLychrelExistence:=by
  refine ⟨numeral x,?_⟩
  intro t
  rw [orbit_match x h t]
  exact hs t

#print axioms flat_step
#print axioms growth9_step
#print axioms next_valid
#print axioms next_numeric
#print axioms orbit_match
#print axioms variable_clock_existence
end Fusion196.VariableClockComplement
