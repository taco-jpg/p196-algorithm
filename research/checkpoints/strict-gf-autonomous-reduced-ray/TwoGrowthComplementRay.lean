import VariableClockBadDebt
namespace Fusion196.TwoGrowthComplementRay
open DecimalDigits FoldedDecimal Lychrel196
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
open Fusion196.ScalarRenewalMacroNumeric Fusion196.StrictGFDeficit
open Fusion196.StrictGFReducedRay Fusion196.GeneralGFReducedRay
open Fusion196.VariableClockComplement Fusion196.VariableClockBadDebt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def direct (a b:Nat)(d:Row)(m:Nat):Nat:=value (surround a b d m) (m+2)
def norm (d:Row)(m:Nat):Row:=output (Sraw d m)
def ov (d:Row)(m:Nat):Nat:=carry (Sraw d m) m
def sumBody (d:Row)(m:Nat):Nat:=value d m+value (reflected d m) m

theorem direct_flat (a b:Nat)(d:Row)(m:Nat)
    (ha:0<a)(ha9:a≤9)(hb:b≤9)(hd:∀i,i<m→d i≤9)
    (_hf:a+b+ov d m≤9):
    step (direct a b d m)=direct (a+b+ov d m) (a+b) (norm d m) m:=by
  have hc:=surround_canonical a b d m ha9 ha hb hd
  unfold step direct
  rw [reverse10_value _ _ hc.2.1 (Or.inr hc.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value]
  have hv:=reverse_add_value d m
  change value (norm d m) m+ov d m*10^m=value d m+value (reflected d m) m at hv
  have hM:(a+b+ov d m)*10^(m+1)=a*10^(m+1)+b*10^(m+1)+10*(ov d m*10^m):=by
    simp only [Nat.add_mul,Nat.pow_succ]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

theorem pad_value0 (d:Row)(m:Nat):value (pad d m) m=value d m:=by
  apply value_congr
  intro i hi
  simp [pad,hi]

theorem direct_growth9 (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)(hg:ov d m=1):
    step (direct 5 4 d m)=direct 1 9 (pad (norm d m) m) (m+1):=by
  have hc:=surround_canonical 5 4 d m (by decide) (by decide) (by decide) hd
  unfold step direct
  rw [reverse10_value _ _ hc.2.1 (Or.inr hc.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value,padded_value]
  have hv:=reverse_add_value d m
  change value (norm d m) m+ov d m*10^m=value d m+value (reflected d m) m at hv
  rw [hg,Nat.one_mul] at hv
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hPow':10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

def add1Wide (d:Row)(m:Nat):Row:=output (plusOne (pad (Sraw d m) m))

theorem add1Wide_value (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    value (add1Wide d m) (m+1)=sumBody d m+1:=by
  have hv:=value_output (plusOne (pad (Sraw d m) m)) (m+1)
  have hV:value (plusOne (pad (Sraw d m) m)) (m+1)=sumBody d m+1:=by
    unfold plusOne sumBody
    rw [value_add,oneUnit_value _ (by omega),padded_value]
    unfold Sraw columnSum
    rw [value_add]
  rw [hV] at hv
  have h0:=value_lt_pow d m hd
  have h1:=value_lt_pow (reflected d m) m (fun i hi=>hd (m-1-i) (by omega))
  have hP:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  change value (add1Wide d m) (m+1)+carry (plusOne (pad (Sraw d m) m)) (m+1)*10^(m+1)=sumBody d m+1 at hv
  have hc:carry (plusOne (pad (Sraw d m) m)) (m+1)=0:=by
    by_cases hC:carry (plusOne (pad (Sraw d m) m)) (m+1)=0
    · exact hC
    · have hmul:=Nat.mul_le_mul_right (10^(m+1)) (show 1≤carry (plusOne (pad (Sraw d m) m)) (m+1) by omega)
      rw [Nat.one_mul] at hmul
      unfold sumBody at hv
      omega
  rw [hc,Nat.zero_mul,Nat.add_zero] at hv
  exact hv

theorem direct_growth10 (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    step (direct 1 9 d m)=direct 1 0 (add1Wide d m) (m+1):=by
  have hc:=surround_canonical 1 9 d m (by decide) (by decide) (by decide) hd
  unfold step direct
  rw [reverse10_value _ _ hc.2.1 (Or.inr hc.2.2.1)]
  rw [surround_value,surround_reflect,surround_value,surround_value]
  have hv:=add1Wide_value d m hd
  unfold sumBody at hv
  have hPow:10^(m+1+1)=10*10^(m+1):=by simp [Nat.pow_succ,Nat.mul_comm]
  omega

def A (d:Row)(m:Nat):Row:=add1Wide (pad (norm d m) m) (m+1)
def B (d:Row)(m:Nat):Row:=norm (A d m) (m+2)
def C (d:Row)(m:Nat):Row:=norm (B d m) (m+2)
def D (d:Row)(m:Nat):Row:=norm (C d m) (m+2)

theorem A_bound (d:Row)(m:Nat):∀i,i<m+2→A d m i≤9:=fun _ _=>output_bounded _ _
theorem B_bound (d:Row)(m:Nat):∀i,i<m+2→B d m i≤9:=fun _ _=>output_bounded _ _
theorem C_bound (d:Row)(m:Nat):∀i,i<m+2→C d m i≤9:=fun _ _=>output_bounded _ _
theorem D_bound (d:Row)(m:Nat):∀i,i<m+2→D d m i≤9:=fun _ _=>output_bounded _ _

theorem A_affine (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)(hg:ov d m=1):
    value (A d m) (m+2)+10^m=11*value (red d m) m:=by
  have hv:=add1Wide_value (pad (norm d m) m) (m+1)
    (fun i hi=>by unfold pad;split;exact output_bounded _ _;decide)
  have hP:=padded_value (norm d m) m
  have hRef:value (reflected (Hdigits 1 d m) (m+1)) (m+1)=
      2+value (reflected (pad (norm d m) m) (m+1)) (m+1):=by
    rw [value_shift,value_shift]
    have h0:reflected (Hdigits 1 d m) (m+1) 0=2:=by
      change Hdigits 1 d m (m+1-1-0)=2
      simp [Hdigits]
      change carry (Sraw d m) m=1 at hg
      omega
    have h1:reflected (pad (norm d m) m) (m+1) 0=0:=by simp [reflected,pad]
    have ht:value (fun i=>reflected (Hdigits 1 d m) (m+1) (i+1)) m=
      value (fun i=>reflected (pad (norm d m) m) (m+1) (i+1)) m:=by
      apply value_congr
      intro i hi
      unfold reflected Hdigits pad
      have hh:m-(i+1)<m:=by omega
      simp [hh,norm]
    rw [h0,h1,ht]
    omega
  have hH:=H_value 1 d m
  have hS:=reverse_add_value d m
  change value (norm d m) m+ov d m*10^m=value d m+value (reflected d m) m at hS
  rw [hg,Nat.one_mul] at hS
  have hF:=Hsum 1 d m hm hd
  simp only [Nat.one_mul] at hH hF
  unfold sumBody at hv
  change value (A d m) (m+1+1)=value (pad (norm d m) m) (m+1)+
    value (reflected (pad (norm d m) m) (m+1)) (m+1)+1 at hv
  rw [hP,show m+1+1=m+2 by omega] at hv
  omega

structure Gate (d:Row)(m:Nat):Prop where
  first:ov d m=1
  flat1:ov (A d m) (m+2)=0
  flat2:ov (B d m) (m+2)=0
  flat3:ov (C d m) (m+2)=1
  safe1:¬Sym (B d m) (m+2)
  safe2:¬Sym (C d m) (m+2)

theorem macro_step (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)(h:Gate d m):
    orbit (direct 5 4 d m) 5=direct 5 4 (D d m) (m+2):=by
  simp only [orbit]
  rw [direct_growth9 d m hd h.first,direct_growth10 (pad (norm d m) m) (m+1)
    (fun i hi=>by unfold pad;split;exact output_bounded _ _;decide)]
  change step (step (step (direct 1 0 (A d m) (m+2)))) = direct 5 4 (D d m) (m+2)
  rw [direct_flat 1 0 (A d m) (m+2) (by decide) (by decide) (by decide) (A_bound d m)
    (by rw [h.flat1];decide),h.flat1]
  change step (step (direct 1 1 (B d m) (m+2)))=direct 5 4 (D d m) (m+2)
  rw [direct_flat 1 1 (B d m) (m+2) (by decide) (by decide) (by decide) (B_bound d m)
    (by rw [h.flat2];decide),h.flat2]
  change step (direct 2 2 (C d m) (m+2))=direct 5 4 (D d m) (m+2)
  rw [direct_flat 2 2 (C d m) (m+2) (by decide) (by decide) (by decide) (C_bound d m)
    (by rw [h.flat3];decide),h.flat3]
  rfl

theorem direct_pal (a b:Nat)(d:Row)(m:Nat)(ha:0<a)(ha9:a≤9)(hb:b≤9)
    (hd:∀i,i<m→d i≤9):Palindrome (direct a b d m)↔a=b∧Sym d m:=by
  have he:direct a b d m=num a b (comp d) m:=by
    unfold direct num
    apply value_congr
    intro i hi
    unfold surround
    by_cases h0:i=0
    · simp [h0]
    · by_cases h1:i=m+1
      · simp [h0,h1]
      · simp [h0,h1,comp]
        have hD:=hd (i-1) (by omega)
        omega
  rw [he,num_pal a b (comp d) m ha ha9 hb (comp_bound d m)]
  constructor
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro i hi
    have hh:=H i hi
    unfold comp at hh
    have h1:=hd i hi
    have h2:=hd (m-1-i) (by omega)
    omega
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro i hi
    unfold comp
    rw [H i hi]

theorem phase_safe (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)(h:Gate d m):
    ∀r,r<5→¬Palindrome (orbit (direct 5 4 d m) r):=by
  have h0:¬Palindrome (direct 5 4 d m):=by
    rw [direct_pal _ _ _ _ (by decide) (by decide) (by decide) hd]
    omega
  have h1:orbit (direct 5 4 d m) 1=direct 1 9 (pad (norm d m) m) (m+1):=
    direct_growth9 d m hd h.first
  have hPB:∀i,i<m+1→pad (norm d m) m i≤9:=by
    intro i _
    unfold pad
    split
    · exact output_bounded _ _
    · decide
  have h2:orbit (direct 5 4 d m) 2=direct 1 0 (A d m) (m+2):=by
    change step (orbit (direct 5 4 d m) 1)=_
    rw [h1,direct_growth10 _ _ hPB]
    rfl
  have h3:orbit (direct 5 4 d m) 3=direct 1 1 (B d m) (m+2):=by
    change step (orbit (direct 5 4 d m) 2)=_
    rw [h2,direct_flat _ _ _ _ (by decide) (by decide) (by decide) (A_bound d m)
      (by rw [h.flat1];decide),h.flat1]
    rfl
  have h4:orbit (direct 5 4 d m) 4=direct 2 2 (C d m) (m+2):=by
    change step (orbit (direct 5 4 d m) 3)=_
    rw [h3,direct_flat _ _ _ _ (by decide) (by decide) (by decide) (B_bound d m)
      (by rw [h.flat2];decide),h.flat2]
    rfl
  intro r hr
  have hh:r=0∨r=1∨r=2∨r=3∨r=4:=by omega
  rcases hh with hR|hR|hR|hR|hR
  · simpa [hR,orbit] using h0
  · rw [hR,h1,direct_pal _ _ _ _ (by decide) (by decide) (by decide) hPB]
    omega
  · rw [hR,h2,direct_pal _ _ _ _ (by decide) (by decide) (by decide) (A_bound d m)]
    omega
  · rw [hR,h3,direct_pal _ _ _ _ (by decide) (by decide) (by decide) (B_bound d m)]
    exact fun hp=>h.safe1 hp.2
  · rw [hR,h4,direct_pal _ _ _ _ (by decide) (by decide) (by decide) (C_bound d m)]
    exact fun hp=>h.safe2 hp.2

def orbitBody (d:Row)(m:Nat):Nat→Row
  |0=>d
  |t+1=>D (orbitBody d m t) (m+2*t)

theorem orbitBody_bound (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    ∀t i,i<m+2*t→orbitBody d m t i≤9:=by
  intro t
  cases t with
  |zero=>simpa [orbitBody] using hd
  |succ t=>intro i hi;exact output_bounded _ _

theorem macro_orbit (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (h:∀t,Gate (orbitBody d m t) (m+2*t)):
    ∀t,orbit (direct 5 4 d m) (5*t)=direct 5 4 (orbitBody d m t) (m+2*t):=by
  intro t
  induction t with
  |zero=>rfl
  |succ t ih=>
    rw [show 5*(t+1)=5*t+5 by omega,LychrelCertificates.orbit_add,ih,
      macro_step (orbitBody d m t) (m+2*t) (orbitBody_bound d m hd t) (h t)]
    simp only [orbitBody]
    rw [show m+2*(t+1)=m+2*t+2 by omega]

/-- Complete autonomous two-growth calendar criterion. The Gauss
clock starts at the 5/4 phase; cyclically this is GFFFG. -/
theorem existence (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (h:∀t,Gate (orbitBody d m t) (m+2*t)):DecimalLychrelExistence:=by
  refine ⟨direct 5 4 d m,?_⟩
  intro n
  rw [show n=5*(n/5)+n%5 by omega,LychrelCertificates.orbit_add,
    macro_orbit d m hd h]
  exact phase_safe _ _ (orbitBody_bound d m hd _) (h _) _ (by omega)

def Q (d:Row)(m:Nat):Nat:=d 0+d (m-1)
def lastCarry (d:Row)(m:Nat):Nat:=carry (Sraw d m) (m-1)

theorem lastCarry_bit (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):lastCarry d m≤1:=
  carry_bounded _ _ (columnSum_bounded d m hd) _ (by omega)

theorem ov_exact (d:Row)(m:Nat)(hm:0<m):
    ov d m=(Q d m+lastCarry d m)/10:=by
  have he:carry (Sraw d m) (m-1+1)=(Sraw d m (m-1)+carry (Sraw d m) (m-1))/10:=rfl
  rw [show m-1+1=m by omega] at he
  unfold ov Q lastCarry
  unfold Sraw columnSum reflected at he
  rw [show m-1-(m-1)=0 by omega,Nat.add_comm (d (m-1)) (d 0)] at he
  exact he

theorem norm_edges (d:Row)(m:Nat):
    Q (norm d m) m=Q d m%10+(Q d m+lastCarry d m)%10:=by
  have h0:Sraw d m 0=Q d m:=by simp [Sraw,columnSum,reflected,Q]
  have h1:Sraw d m (m-1)=Q d m:=by
    simp [Sraw,columnSum,reflected,Q,Nat.add_comm]
  unfold Q at h0 h1
  unfold Q norm output lastCarry
  rw [h0,h1,show carry (Sraw d m) 0=0 by rfl,Nat.add_zero]

theorem A_edges (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)(h:Gate d m):
    A d m 0=red d m 0∧A d m (m+1)=0:=by
  let R:=red d m
  let Z:=A d m
  have hB:∀i,i<m→R i≤9:=fun i hi=>(red_exact d m i hd hi).2
  have hR:=value_lt_pow R m hB
  have hv:=A_affine d m hm hd h.first
  change value Z (m+2)+10^m=11*value R m at hv
  have hPow:10^(m+1)=10*10^m:=by simp [Nat.pow_succ,Nat.mul_comm]
  have hV:value Z (m+2)<10^(m+1):=by omega
  have hS:value Z (m+2)=value Z (m+1)+Z (m+1)*10^(m+1):=rfl
  have htop:Z (m+1)=0:=by
    by_cases h0:Z (m+1)=0
    · exact h0
    · have hM:=Nat.mul_le_mul_right (10^(m+1)) (show 1≤Z (m+1) by omega)
      rw [Nat.one_mul] at hM
      omega
  have hL:=value_lsd Z (m+2) (by omega) (A_bound d m 0 (by omega))
  have hRL:=value_lsd R m hm (hB 0 hm)
  have hP:10^m%10=0:=by
    rw [show m=m-1+1 by omega,Nat.pow_succ]
    simp
  change Z 0=R 0∧Z (m+1)=0
  exact ⟨by omega,htop⟩

theorem gate_unit_bound (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)(h:Gate d m):
    red d m 0≤4:=by
  let n:=m+2
  let x:=red d m 0
  have hx:x≤9:=(red_exact d m 0 hd hm).2
  have he:=A_edges d m hm hd h
  have hQ:Q (A d m) n=x:=by
    unfold Q n x
    rw [show m+2-1=m+1 by omega,he.1,he.2,Nat.add_zero]
  have hA:=ov_exact (A d m) n (by dsimp [n];omega)
  have hB:=ov_exact (B d m) n (by dsimp [n];omega)
  have hS:=norm_edges (A d m) n
  change Q (B d m) n=Q (A d m) n%10+(Q (A d m) n+lastCarry (A d m) n)%10 at hS
  have h0:ov (A d m) n=0:=h.flat1
  have h1:ov (B d m) n=0:=h.flat2
  rw [h0,hQ] at hA
  rw [h1] at hB
  rw [hQ] at hS
  have hE:=lastCarry_bit (A d m) n (A_bound d m)
  have hF:=lastCarry_bit (B d m) n (B_bound d m)
  change x≤4
  omega

theorem small_unit_arithmetic (x y e f g:Nat)
    (hx:x≤4)(hy:y≤4)(he:e≤1)(hf:f≤1)(hg:g≤1)
    (h1:2*x+e+f≤9)(h2:4*x+2*e+f+g≥10)
    (h3:y+9=(4*x+2*e+f)%10+(4*x+2*e+f+g)%10):
    y≤x∧(x<4→y<x)∧(x=4∧y=4→e=0∧f=0∧g=1):=by
  have hX:x=0∨x=1∨x=2∨x=3∨x=4:=by omega
  have hE:e=0∨e=1:=by omega
  have hF:f=0∨f=1:=by omega
  have hG:g=0∨g=1:=by omega
  rcases hX with rfl|rfl|rfl|rfl|rfl <;>
    rcases hE with rfl|rfl <;> rcases hF with rfl|rfl <;> rcases hG with rfl|rfl <;> simp at h1 h2 h3 <;> omega

/-- Exact one-macro necessary outer reduced digit transition.
An indefinitely gated mixed GFFFG orbit must lock the unit to4. -/
theorem gate_unit_transition (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (h:Gate d m)(hnext:Gate (D d m) (m+2)):
    red (D d m) (m+2) 0≤red d m 0 ∧
      (red d m 0<4→red (D d m) (m+2) 0<red d m 0)∧
      (red d m 0=4∧red (D d m) (m+2) 0=4→
        lastCarry (A d m) (m+2)=0∧lastCarry (B d m) (m+2)=0∧
        lastCarry (C d m) (m+2)=1):=by
  let n:=m+2
  let x:=red d m 0
  let y:=red (D d m) n 0
  have hx:x≤4:=gate_unit_bound d m hm hd h
  have hy:y≤4:=gate_unit_bound (D d m) (m+2) (by omega) (D_bound d m) hnext
  have he:=A_edges d m hm hd h
  have hQ:Q (A d m) n=x:=by
    unfold Q n x
    rw [show m+2-1=m+1 by omega,he.1,he.2,Nat.add_zero]
  have hA:=ov_exact (A d m) n (by dsimp [n];omega)
  have hB:=ov_exact (B d m) n (by dsimp [n];omega)
  have hC:=ov_exact (C d m) n (by dsimp [n];omega)
  have hD:=ov_exact (D d m) n (by dsimp [n];omega)
  have h0:ov (A d m) n=0:=h.flat1
  have h1:ov (B d m) n=0:=h.flat2
  have h2:ov (C d m) n=1:=h.flat3
  have h3:ov (D d m) n=1:=hnext.first
  rw [h0,hQ] at hA
  rw [h1] at hB
  rw [h2] at hC
  rw [h3] at hD
  have hS1:=norm_edges (A d m) n
  change Q (B d m) n=Q (A d m) n%10+(Q (A d m) n+lastCarry (A d m) n)%10 at hS1
  rw [hQ] at hS1
  have hS2:=norm_edges (B d m) n
  change Q (C d m) n=Q (B d m) n%10+(Q (B d m) n+lastCarry (B d m) n)%10 at hS2
  have hS3:=norm_edges (C d m) n
  change Q (D d m) n=Q (C d m) n%10+(Q (C d m) n+lastCarry (C d m) n)%10 at hS3
  have hb0:=lastCarry_bit (A d m) n (A_bound d m)
  have hb1:=lastCarry_bit (B d m) n (B_bound d m)
  have hb2:=lastCarry_bit (C d m) n (C_bound d m)
  have hb3:=lastCarry_bit (D d m) n (D_bound d m)
  have hR:=(red_exact (D d m) n 0 (D_bound d m) (by dsimp [n];omega)).1
  change y+9*ov (D d m) n=Sraw (D d m) n 0 at hR
  rw [h3] at hR
  unfold Sraw columnSum reflected at hR
  change y+9*1=Q (D d m) n at hR
  let e:=lastCarry (A d m) n
  let f:=lastCarry (B d m) n
  let g:=lastCarry (C d m) n
  change 0=(x+e)/10 at hA
  change Q (B d m) n=x%10+(x+e)%10 at hS1
  have hsumB:Q (B d m) n=2*x+e:=by
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hS1
    omega
  rw [hsumB] at hB hS2
  change 0=(2*x+e+f)/10 at hB
  change Q (C d m) n=(2*x+e)%10+(2*x+e+f)%10 at hS2
  have hsumC:Q (C d m) n=4*x+2*e+f:=by
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hS2
    omega
  rw [hsumC] at hC hS3
  change 1=(4*x+2*e+f+g)/10 at hC
  change Q (D d m) n=(4*x+2*e+f)%10+(4*x+2*e+f+g)%10 at hS3
  rw [hS3] at hR
  change y≤x∧(x<4→y<x)∧(x=4∧y=4→e=0∧f=0∧g=1)
  exact small_unit_arithmetic x y e f g hx hy hb0 hb1 hb2 (by omega) (by omega) (by omega)

theorem forced_unit (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)
    (h:∀t,Gate (orbitBody d m t) (m+2*t)):
    ∀t,red (orbitBody d m t) (m+2*t) 0=4:=by
  let x:=fun t:Nat=>red (orbitBody d m t) (m+2*t) 0
  have hB:∀t,x t≤4:=fun t=>gate_unit_bound _ _ (by omega) (orbitBody_bound d m hd t) (h t)
  have tr:∀t,x (t+1)≤x t∧(x t<4→x (t+1)<x t):=by
    intro t
    have hN:Gate (D (orbitBody d m t) (m+2*t)) (m+2*t+2):=by
      have hh:=h (t+1)
      simp only [orbitBody] at hh
      rw [show m+2*(t+1)=m+2*t+2 by omega] at hh
      exact hh
    have hr:=gate_unit_transition (orbitBody d m t) (m+2*t) (by omega)
      (orbitBody_bound d m hd t) (h t) hN
    unfold x
    simp only [orbitBody]
    rw [show m+2*(t+1)=m+2*t+2 by omega]
    exact ⟨hr.1,hr.2.1⟩
  intro t
  change x t=4
  by_cases ht:x t=4
  · exact ht
  · have hlt:x t<4:=by have hp:=hB t;omega
    have hdec:∀r,x (t+r)+r≤x t:=by
      intro r
      induction r with
      |zero=>simp
      |succ r ih=>
        have hh:=tr (t+r)
        have hlt':x (t+r)<4:=by omega
        have hlt'':=hh.2 hlt'
        rw [show t+(r+1)=t+r+1 by omega]
        omega
    have hp:=hdec 5
    omega

theorem value_two (d:Row)(m:Nat)(hm:2≤m)(h0:d 0≤9)(h1:d 1≤9):
    value d m%100=d 0+10*d 1:=by
  cases m with
  |zero=>omega
  |succ n=>
    cases n with
    |zero=>omega
    |succ n=>
      rw [value_shift,value_shift]
      change (d 0+10*(d 1+10*value (fun i=>d (i+1+1)) n))%100=d 0+10*d 1
      omega

theorem A_second_pair (d:Row)(m:Nat)(hm:2≤m)(hd:∀i,i<m→d i≤9)
    (h:Gate d m)(hU:red d m 0=4)
    (he:lastCarry (A d m) (m+2)=0)(hf:lastCarry (B d m) (m+2)=0):
    red d m 1=6∧red d m (m-2)=6:=by
  let R:=red d m
  let Z:=A d m
  let V:=B d m
  let n:=m+2
  have hRB:∀i,i<m→R i≤9:=fun i hi=>(red_exact d m i hd hi).2
  have hZB:∀i,i<n→Z i≤9:=A_bound d m
  have hVb:∀i,i<n→V i≤9:=B_bound d m
  have hEdges:=A_edges d m (by omega) hd h
  have hR0:R 0=4:=hU
  have hZ0:Z 0=4:=hEdges.1.trans hU
  have hZtop:Z (m+1)=0:=hEdges.2
  have hRtop:R (m-1)=4:=by
    have hh:=red_pair d m 0 hd (by omega)
    rw [show m-1-0=m-1 by omega] at hh
    change R 0=R (m-1)∨R 0=0∧R (m-1)=9∨R 0=9∧R (m-1)=0 at hh
    omega
  have hv:=A_affine d m (by omega) hd h.first
  change value Z n+10^m=11*value R m at hv
  have h100:10^m%100=0:=by
    calc
      _=10^(m-2+2)%100:=by rw [show m-2+2=m by omega]
      _=0:=by simp [Nat.pow_add]
  have hVL:=value_two Z n (by dsimp [n];omega) (hZB 0 (by dsimp [n];omega)) (hZB 1 (by dsimp [n];omega))
  have hRL:=value_two R m hm (hRB 0 (by omega)) (hRB 1 (by omega))
  have hZ1:Z 1=(4+R 1)%10:=by omega
  have hZSplit:value Z n=value Z m+Z m*10^m:=by
    unfold n
    simp only [show m+2=m+1+1 by omega,value,hZtop,Nat.zero_mul,Nat.add_zero]
  have hZLo:=value_lt_pow Z m (fun i hi=>hZB i (by dsimp [n];omega))
  have hRsplit:=value_split_last R m (by omega)
  have hPow:10^m=10*10^(m-1):=by
    calc
      _=10^(m-1+1):=by rw [show m-1+1=m by omega]
      _=10*10^(m-1):=by simp [Nat.pow_succ,Nat.mul_comm]
  have hAm3:3≤Z m:=by
    by_cases h3:3≤Z m
    · exact h3
    · have hM:=Nat.mul_le_mul_right (10^m) (show Z m≤2 by omega)
      rw [hRtop] at hRsplit
      omega
  -- Carry into the top digit is zero after each of the first two flats,
  -- so second pair raw magnitude in A is at most four.
  let q:=Sraw Z n
  let r:=Sraw V n
  let j:=n-2
  have hJ:j+1=n-1:=by dsimp [j,n];omega
  have hSym:q 1=q j:=by have hh:=columnSum_symmetric Z n 1 (by dsimp [n];omega);exact hh
  have hq0:q 0=4:=by
    unfold q Sraw columnSum reflected n
    rw [show m+2-1-0=m+1 by omega,hZ0,hZtop,Nat.add_zero]
  have hq1:q 1=Z 1+Z m:=by unfold q Sraw columnSum reflected n;rw [show m+2-1-1=m by omega]
  have hE:carry q (j+1)=0:=by rw [hJ];exact he
  have hqj:carry q (j+1)=(q j+carry q j)/10:=rfl
  have hqB:q 1≤9:=by omega
  have hqcarry:carry q 1=0:=by
    change (q 0+carry q 0)/10=0
    rw [hq0,show carry q 0=0 by rfl]
  have hv1:V 1=q 1:=by
    change (q 1+carry q 1)%10=q 1
    rw [hqcarry,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  have hvj:q 1≤V j:=by
    change q 1≤(q j+carry q j)%10
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hRs:r j=V 1+V j:=by
    unfold r Sraw columnSum reflected
    rw [show n-1-j=1 by dsimp [j];omega,Nat.add_comm]
  have hF:carry r (j+1)=0:=by rw [hJ];exact hf
  have hrj:carry r (j+1)=(r j+carry r j)/10:=rfl
  have hQsmall:Z 1+Z m≤4:=by omega
  have hR1:R 1=6∨R 1=7:=by
    have hB:=hRB 1 (by omega)
    omega
  have hRmirror:R (m-2)=R 1:=by
    have hh:=red_pair d m 1 hd (by omega)
    rw [show m-1-1=m-2 by omega] at hh
    change R 1=R (m-2)∨R 1=0∧R (m-2)=9∨R 1=9∧R (m-2)=0 at hh
    omega
  have hAm4:4≤Z m:=by
    by_cases h4:4≤Z m
    · exact h4
    · have hM:=Nat.mul_le_mul_right (10^m) (show Z m≤3 by omega)
      have hRsplit2:=value_split_last R (m-1) (by omega)
      rw [show m-1-1=m-2 by omega] at hRsplit2
      rw [hRtop,hRsplit2,hRmirror] at hRsplit
      have hM2:=Nat.mul_le_mul_right (10^(m-2)) (show 6≤R 1 by omega)
      have hPow2:10^(m-1)=10*10^(m-2):=by
        calc
          _=10^(m-2+1):=by rw [show m-2+1=m-1 by omega]
          _=10*10^(m-2):=by simp [Nat.pow_succ,Nat.mul_comm]
      omega
  change R 1=6∧R (m-2)=6
  omega

theorem forced_second (d:Row)(m:Nat)(hm:2≤m)(hd:∀i,i<m→d i≤9)
    (h:∀t,Gate (orbitBody d m t) (m+2*t)):
    ∀t,red (orbitBody d m t) (m+2*t) 1=6∧
      red (orbitBody d m t) (m+2*t) (m+2*t-2)=6:=by
  intro t
  have hu:=forced_unit d m (by omega) hd h t
  have hv:=forced_unit d m (by omega) hd h (t+1)
  have hN:Gate (D (orbitBody d m t) (m+2*t)) (m+2*t+2):=by
    have hh:=h (t+1)
    simp only [orbitBody] at hh
    rw [show m+2*(t+1)=m+2*t+2 by omega] at hh
    exact hh
  have ht:=gate_unit_transition (orbitBody d m t) (m+2*t) (by omega)
    (orbitBody_bound d m hd t) (h t) hN
  simp only [orbitBody] at hv
  rw [show m+2*(t+1)=m+2*t+2 by omega] at hv
  have hF:=ht.2.2 ⟨hu,hv⟩
  exact A_second_pair _ _ (by omega) (orbitBody_bound d m hd t) (h t) hu hF.1 hF.2.1
#print axioms direct_flat
#print axioms direct_growth9
#print axioms direct_growth10
#print axioms A_affine
#print axioms macro_step
#print axioms phase_safe
#print axioms macro_orbit
#print axioms existence
#print axioms A_edges
#print axioms gate_unit_transition
#print axioms forced_unit
#print axioms A_second_pair
#print axioms forced_second
end Fusion196.TwoGrowthComplementRay
