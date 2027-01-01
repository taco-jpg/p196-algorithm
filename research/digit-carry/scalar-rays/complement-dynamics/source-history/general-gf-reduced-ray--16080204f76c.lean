import StrictGFReducedRay
namespace Fusion196.GeneralGFReducedRay
open DecimalDigits Lychrel196 FoldedDecimal
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
open Fusion196.ScalarRenewalMacroNumeric Fusion196.StrictGFDeficit
open Fusion196.StrictGFReducedRay
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def num (a b:Nat)(d:Row)(m:Nat):Nat:=value (surround a b (comp d) m) (m+2)

theorem H_bound8 (k:Nat)(d:Row)(m:Nat)(hk:k≤8)(hd:∀i,i<m→d i≤9):
    ∀i,i<m+1→Hdigits k d m i≤9:=by
  intro i hi
  unfold Hdigits
  by_cases h:i<m
  · simp [h,output_bounded]
  · rw [if_neg h]
    have hc:=carry_bounded (Sraw d m) m (columnSum_bounded d m hd) m (by omega)
    omega

/-- The entire affine identity holds for every allowed growing head sum,
not only the special strict-GF head9/8. -/
theorem Hsum (k:Nat)(d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    value (Hdigits k d m) (m+1)+value (reflected (Hdigits k d m) (m+1)) (m+1)=
      k*10^m+11*value (red d m) m+k:=by
  have hJ:=J_value 1 d m
  have hR:=reduced_identity d m hm hd
  have hV:=H_value k d m
  have h1:=H_value 1 d m
  have htail:value (fun i=>reflected (Hdigits k d m) (m+1) (i+1)) m=
      value (fun i=>reflected (Hdigits 1 d m) (m+1) (i+1)) m:=by
    apply value_congr
    intro i hi
    unfold reflected Hdigits
    have hj:m-(i+1)<m:=by omega
    simp [hj]
  have he:value (reflected (Hdigits k d m) (m+1)) (m+1)+1=
      value (reflected (Hdigits 1 d m) (m+1)) (m+1)+k:=by
    rw [value_shift,value_shift,htail]
    simp [reflected,Hdigits]
    omega
  simp only [Nat.one_mul] at h1
  omega

theorem affine_J (k:Nat)(d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    value (Jdigits k d m) (m+1)+incCarry (Wraw k d m) (m+1)*10^(m+1)=
      k*10^m+11*value (red d m) m+k+1:=by
  rw [J_value,Hsum k d m hm hd]

theorem first_growth (a b:Nat)(d:Row)(m:Nat)
    (ha:0<a)(ha9:a≤9)(hb:b≤9)(hc:10≤a+b)(hd:∀i,i<m→d i≤9):
    step (num a b d m)=num 1 (a+b-10) (Hdigits (18-(a+b)) d m) (m+1):=by
  let k:=18-(a+b)
  have hk:k≤8:=by dsimp [k];omega
  have hcan:=surround_canonical a b (comp d) m ha9 ha hb (comp_bound d m)
  unfold step num
  rw [reverse10_value (surround a b (comp d) m) (m+2) hcan.2.1 (Or.inr hcan.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value,comp_reflect]
  have h0:=comp_value d m hd
  have h1:=comp_value (reflected d m) m (fun i hi=>hd (m-1-i) (by omega))
  have h2:=comp_value (Hdigits k d m) (m+1) (H_bound8 k d m hk hd)
  have hH:=H_value k d m
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hPow':10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  have hK:a+b+k=18:=by dsimp [k];omega
  have hMul:a*10^(m+1)+b*10^(m+1)+10*(k*10^m)=18*10^(m+1):=by
    calc
      _=(a+b)*10^(m+1)+k*10^(m+1):=by
        rw [Nat.add_mul,hPow]
        simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _=(a+b+k)*10^(m+1):=by simp [Nat.add_mul,Nat.add_assoc]
      _=18*10^(m+1):=by rw [hK]
  change a*10^(m+1)+10*value (comp d) m+b+
      (b*10^(m+1)+10*value (comp (reflected d m)) m+a)=
      1*10^(m+1+1)+10*value (comp (Hdigits k d m)) (m+1)+(a+b-10)
  omega

theorem second_flat (c:Nat)(d:Row)(m:Nat)
    (hc:10≤c)(hc18:c≤18)(hd:∀i,i<m→d i≤9)
    (hf:c-8-incCarry (Wraw (18-c) d m) (m+1)≤9):
    step (num 1 (c-10) (Hdigits (18-c) d m) (m+1))=
      num (c-8-incCarry (Wraw (18-c) d m) (m+1)) (c-9)
        (Jdigits (18-c) d m) (m+1) ∧
      Canonical (num (c-8-incCarry (Wraw (18-c) d m) (m+1)) (c-9) (Jdigits (18-c) d m) (m+1))
        (surround (c-8-incCarry (Wraw (18-c) d m) (m+1)) (c-9) (comp (Jdigits (18-c) d m)) (m+1)) (m+3):=by
  let k:=18-c
  let H:=Hdigits k d m
  let C:=incCarry (Wraw k d m) (m+1)
  have hk:k≤8:=by dsimp [k];omega
  have hHB:=H_bound8 k d m hk hd
  have hC:C≤1:=inc_bit (Wraw k d m) (m+1)
    (columnSum_bounded H (m+1) hHB) _ (by omega)
  have hcan:=surround_canonical 1 (c-10) (comp H) (m+1) (by decide) (by decide)
    (by omega) (comp_bound H (m+1))
  refine ⟨?_,surround_canonical _ _ _ _ hf (by change 0<c-8-C;omega) (by omega) (comp_bound _ _)⟩
  unfold step num
  rw [reverse10_value _ _ hcan.2.1 (Or.inr hcan.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value,comp_reflect]
  have h0:=comp_value H (m+1) hHB
  have h1:=comp_value (reflected H (m+1)) (m+1) (fun i hi=>hHB (m+1-1-i) (by omega))
  have h2:=comp_value (Jdigits k d m) (m+1) (fun i _=>output_bounded _ _)
  have hJ:=J_value k d m
  change value (Jdigits k d m) (m+1)+C*10^(m+1)=
    value H (m+1)+value (reflected H (m+1)) (m+1)+1 at hJ
  have hPow:10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  have hA:1+(c-10)+1=(c-8-C)+C:=by omega
  have hMul:(1+(c-10)+1)*10^(m+1+1)=(c-8-C)*10^(m+1+1)+10*(C*10^(m+1)):=by
    rw [hA,Nat.add_mul,hPow]
    simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  change 1*10^(m+1+1)+10*value (comp H) (m+1)+(c-10)+
      ((c-10)*10^(m+1+1)+10*value (comp (reflected H (m+1))) (m+1)+1)=
      (c-8-C)*10^(m+1+1)+10*value (comp (Jdigits k d m)) (m+1)+(c-9)
  rw [Nat.add_mul,Nat.add_mul] at hMul
  omega

theorem value_lsd (q:Row)(m:Nat)(hm:0<m)(hq:q 0≤9):
    value q m%10=q 0:=by
  cases m with
  |zero=>omega
  |succ n=>
    rw [value_shift]
    omega

theorem value_split_last (q:Row)(m:Nat)(hm:0<m):
    value q m=value q (m-1)+q (m-1)*10^(m-1):=by
  have h: value q (m-1+1)=value q (m-1)+q (m-1)*10^(m-1):=rfl
  rw [show m-1+1=m by omega] at h
  exact h

/-- Equal endpoints9/9 cannot persist through two true GF macros.
After the first overflow the reduced ray necessarily has tiny top digit. -/
theorem c18_no_two (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (hC:incCarry (Wraw 0 d m) (m+1)=1):
    incCarry (Wraw 0 (Jdigits 0 d m) (m+1)) (m+2)≠1:=by
  let R:=red d m
  let J:=Jdigits 0 d m
  have hRB:∀i,i<m→R i≤9:=fun i hi=>(red_exact d m i hd hi).2
  have hR:=value_lt_pow R m hRB
  have hJB:∀i,i<m+1→J i≤9:=fun i _=>output_bounded _ i
  have hA:=affine_J 0 d m hm hd
  rw [hC] at hA
  simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.add_zero] at hA
  change value J (m+1)+10^(m+1)=11*value R m+1 at hA
  have hP:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hP0:10^m=10*10^(m-1):=by
    calc
      _=10^(m-1+1):=by rw [show m-1+1=m by omega]
      _=10*10^(m-1):=by simp [Nat.pow_succ,Nat.mul_comm]
  have hPos:0<10^(m-1):=Nat.pow_pos (by decide)
  have hTop:R (m-1)=9:=by
    have hdtop:=hRB (m-1) (by omega)
    by_cases hN:R (m-1)=9
    · exact hN
    · have h8:R (m-1)≤8:=by omega
      have hLo:=value_lt_pow R (m-1) (fun i hi=>hRB i (by omega))
      have hSplit:=value_split_last R m hm
      have hm8:=Nat.mul_le_mul_right (10^(m-1)) h8
      omega
  have hLow:R 0=0∨R 0=9:=by
    have hp:=red_pair d m 0 hd hm
    rw [show m-1-0=m-1 by omega] at hp
    change R 0=R (m-1)∨R 0=0∧R (m-1)=9∨R 0=9∧R (m-1)=0 at hp
    omega
  have hV:value J (m+1)<10^m:=by omega
  have hJtop:J m=0:=by
    have hS:value J (m+1)=value J m+J m*10^m:=rfl
    by_cases hn:J m=0
    · exact hn
    · have hMul:=Nat.mul_le_mul_right (10^m) (show 1≤J m by omega)
      rw [Nat.one_mul] at hMul
      omega
  have hJlow:J 0≤1:=by
    have hL:=value_lsd J (m+1) (by omega) (hJB 0 (by omega))
    have hRL:=value_lsd R m hm (hRB 0 hm)
    have hD:10^(m+1)%10=0:=by simp [Nat.pow_succ]
    have hM:=congrArg (fun x:Nat=>x%10) hA
    change (value J (m+1)+10^(m+1))%10=(11*value R m+1)%10 at hM
    rw [Nat.add_mod,hL,hD,Nat.add_zero,Nat.mod_eq_of_lt (show J 0<10 from by have hh:=hJB 0 (by omega);omega)] at hM
    omega
  let R2:=red J (m+1)
  have hR2B:∀i,i<m+1→R2 i≤9:=fun i hi=>(red_exact J (m+1) i hJB hi).2
  have hR2top:R2 m≤1:=by
    have h:= (red_exact J (m+1) m hJB (by omega)).1
    unfold Sraw columnSum reflected at h
    rw [show m+1-1-m=0 by omega,hJtop] at h
    change R2 m+9*carry (Sraw J (m+1)) (m+1-m)=0+J 0 at h
    omega
  have hR2lo:=value_lt_pow R2 m (fun i hi=>hR2B i (by omega))
  have hR2split:value R2 (m+1)=value R2 m+R2 m*10^m:=rfl
  have hR2mul:=Nat.mul_le_mul_right (10^m) hR2top
  rw [Nat.one_mul] at hR2mul
  intro hC2
  have hA2:=affine_J 0 J (m+1) (by omega) hJB
  change incCarry (Wraw 0 J (m+1)) (m+1+1)=1 at hC2
  rw [hC2] at hA2
  simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.one_mul,Nat.add_zero] at hA2
  change value (Jdigits 0 J (m+1)) (m+1+1)+10^(m+1+1)=11*value R2 (m+1)+1 at hA2
  have hP2:10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

def C (d:Row)(m c:Nat):Nat:=incCarry (Wraw (18-c) d m) (m+1)

theorem C_bit (d:Row)(m c:Nat)(hc:10≤c)(hd:∀i,i<m→d i≤9):C d m c≤1:=by
  exact inc_bit _ _ (columnSum_bounded _ _ (H_bound8 _ _ _ (by omega) hd)) _ (by omega)

structure GFSequence (m:Nat)(d:Nat→Row)(c:Nat→Nat):Prop where
  positive:0<m
  bound:∀t,10≤c t∧c t≤18
  digits:∀t i,i<m+t→d t i≤9
  flat:∀t,c t-8-C (d t) (m+t) (c t)≤9
  head:∀t,c (t+1)=(c t-8-C (d t) (m+t) (c t))+(c t-9)
  next:∀t,d (t+1)=Jdigits (18-c t) (d t) (m+t)

/-- Every infinite genuinely flat-after-growth sequence in this
complete head parametrization is the original c17 strict-GF ray;
there is no hidden c18 equal-endpoint alternative. -/
theorem only17 (m:Nat)(d:Nat→Row)(c:Nat→Nat)(h:GFSequence m d c):
    ∀t,c t=17∧C (d t) (m+t) (c t)=0:=by
  have hb:∀t,C (d t) (m+t) (c t)≤1:=fun t=>C_bit _ _ _ (h.bound t).1 (h.digits t)
  have hle:∀t,17≤c t:=by
    intro t
    by_cases hn:17≤c t
    · exact hn
    ·
      have h16:c t≤16:=by omega
      have hdesc:∀r,c (t+r)+r≤c t:=by
        intro r
        induction r with
        |zero=>simp
        |succ r ih=>
          have hB:=h.bound (t+r)
          have hH:=h.head (t+r)
          have hC:=hb (t+r)
          rw [show t+(r+1)=t+r+1 by omega]
          omega
      have hR:=hdesc 7
      have hB:=h.bound (t+7)
      omega
  have hne:∀t,c t≠18:=by
    intro t h18
    have hF:=h.flat t
    have hH:=h.head t
    have hC:=hb t
    have he:C (d t) (m+t) (c t)=1:=by omega
    have h18':c (t+1)=18:=by omega
    have hF':=h.flat (t+1)
    have hC':=hb (t+1)
    have he':C (d (t+1)) (m+(t+1)) (c (t+1))=1:=by omega
    have hN:=h.next t
    rw [h18] at hN he
    unfold C at he
    simp at he hN
    have hn:=c18_no_two (d t) (m+t) (by have hp:=h.positive;omega) (h.digits t) he
    unfold C at he'
    rw [h18',hN,show m+(t+1)=m+t+1 by omega] at he'
    simp at he'
    exact hn he'
  intro t
  have ht:c t=17:=by have hB:=h.bound t;have hp:=hle t;have hn:=hne t;omega
  have ht':c (t+1)=17:=by have hB:=h.bound (t+1);have hp:=hle (t+1);have hn:=hne (t+1);omega
  have hH:=h.head t
  have hC:=hb t
  exact ⟨ht,by omega⟩

#print axioms Hsum
#print axioms affine_J
#print axioms first_growth
#print axioms second_flat
#print axioms c18_no_two
#print axioms only17
end Fusion196.GeneralGFReducedRay
