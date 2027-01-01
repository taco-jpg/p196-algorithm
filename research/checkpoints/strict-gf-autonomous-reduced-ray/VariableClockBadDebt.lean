import VariableClockComplement
namespace Fusion196.VariableClockBadDebt
open DecimalDigits Lychrel196 FoldedDecimal
open Fusion196.ScalarRenewalProfile Fusion196.ScalarRenewalFiniteCore
open Fusion196.ScalarRenewalMacroNumeric Fusion196.StrictGFDeficit
open Fusion196.StrictGFReducedRay Fusion196.GeneralGFReducedRay
open Fusion196.VariableClockComplement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

def Sym (d:Row)(m:Nat):Prop:=∀i,i<m→d i=d (m-1-i)

theorem num_pal (a b:Nat)(d:Row)(m:Nat)(ha:0<a)(ha9:a≤9)(hb:b≤9)
    (hd:∀i,i<m→d i≤9):
    Palindrome (num a b d m) ↔ a=b∧Sym d m:=by
  have hc:=surround_canonical a b (comp d) m ha9 ha hb (comp_bound d m)
  have hp:=palindrome_value_iff (surround a b (comp d) m) (m+2)
    hc.2.1 (Or.inr hc.2.2.1)
  unfold num
  rw [hp]
  constructor
  · intro h
    have h0:=h 0 (by omega)
    rw [show m+2-1-0=m+1 by omega] at h0
    have he:a=b:=by
      simp only [surround,if_pos rfl,show m+1≠0 by omega,if_false,if_true] at h0
      exact h0.symm
    refine ⟨he,?_⟩
    intro i hi
    have hx:=h (i+1) (by omega)
    rw [show m+2-1-(i+1)=m-1-i+1 by omega] at hx
    unfold surround comp at hx
    simp only [show i+1≠0 by omega,show i+1≠m+1 by omega,
      show m-1-i+1≠0 by omega,show m-1-i+1≠m+1 by omega,
      if_false,Nat.add_sub_cancel] at hx
    have h1:=hd i hi
    have h2:=hd (m-1-i) (by omega)
    omega
  · rintro ⟨he,hs⟩ i hi
    by_cases h0:i=0
    · subst i
      simp [surround,show m+2-1=m+1 by omega,he]
    · by_cases h1:i=m+1
      · subst i
        simp [surround,he]
      · have hj:m+2-1-i≠0:=by omega
        have hj':m+2-1-i≠m+1:=by omega
        unfold surround comp
        rw [if_neg h0,if_neg h1,if_neg hj,if_neg hj']
        have hh:=hs (i-1) (by omega)
        rw [hh,show m-1-(i-1)=m+2-1-i-1 by omega]

theorem value_sym (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9):
    Sym d m↔value d m=value (reflected d m) m:=by
  constructor
  · intro h
    apply value_congr
    exact h
  · intro h i hi
    exact value_injective d (reflected d m) m hd
      (fun j hj=>hd (m-1-j) (by omega)) h i hi

/-- A palindromic normalized row of a symmetric coefficient word has
a carry sequence of spatial period two, even with the effective +1
initial carry. -/
theorem carry_sym (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)
    (h:Sym (Fbody d m) m)(i:Nat)(hi:i<m):
    incCarry (Sraw d m) i=incCarry (Sraw d m) (m-1-i) ∧
      incCarry (Sraw d m) (i+1)=incCarry (Sraw d m) (m-i):=by
  let q:=Sraw d m
  let C:=incCarry q
  let j:=m-1-i
  have hj:j<m:=by dsimp [j];omega
  have hq:∀u,u<m→q u≤18:=columnSum_bounded d m hd
  have hCi:=inc_bit q m hq i (by omega)
  have hCj:=inc_bit q m hq j (by omega)
  change C i≤1 at hCi
  change C j≤1 at hCj
  have hs:q i=q j:=columnSum_symmetric d m i hi
  have eqi:Fbody d m i+10*C (i+1)=q i+C i:=by
    unfold Fbody
    rw [plus_digit,show C (i+1)=(q i+C i)/10 from inc_eq q i]
    exact Nat.mod_add_div _ _
  have eqj:Fbody d m j+10*C (j+1)=q j+C j:=by
    unfold Fbody
    rw [plus_digit,show C (j+1)=(q j+C j)/10 from inc_eq q j]
    exact Nat.mod_add_div _ _
  have huv:Fbody d m i=Fbody d m j:=h i hi
  change C i=C j∧C (i+1)=C (m-i)
  rw [show m-i=j+1 by dsimp [j];omega]
  omega

theorem carry_period (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)(h:Sym (Fbody d m) m)
    (i:Nat)(hi:i+2≤m):
    incCarry (Sraw d m) i=incCarry (Sraw d m) (i+2):=by
  have h0:=(carry_sym d m hd h i (by omega)).1
  have h1:=(carry_sym d m hd h (m-2-i) (by omega)).2
  rw [show m-2-i+1=m-1-i by omega,show m-(m-2-i)=i+2 by omega] at h1
  exact h0.trans h1

theorem carry_parity (d:Row)(m:Nat)(hd:∀i,i<m→d i≤9)(h:Sym (Fbody d m) m):
    ∀i,i≤m→incCarry (Sraw d m) i=incCarry (Sraw d m) (i%2):=by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih=>
    intro hi
    by_cases h0:i<2
    · rw [Nat.mod_eq_of_lt h0]
    · have hp:=carry_period d m hd h (i-2) (by omega)
      rw [show i-2+2=i by omega] at hp
      rw [←hp,ih (i-2) (by omega) (by omega),show (i-2)%2=i%2 by omega]

/-- At a flat equal-endpoint return, the only way normalization can
be palindromic is for every effective plus-one carry to equal one. -/
theorem Fbody_pal_iff (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9)(hC:FC d m=1):
    Sym (Fbody d m) m↔∀i,i<m→9≤Sraw d m i:=by
  let q:=Sraw d m
  let C:=incCarry q
  have h0:C 0=1:=rfl
  have hM:C m=1:=hC
  constructor
  · intro h
    have hp:=carry_parity d m hd h
    have hlast: C (m-1)=1:=(carry_sym d m hd h 0 hm).1.symm.trans h0
    have h1:C 1=1:=by
      by_cases he:m%2=1
      · have hc:=hp m (by omega)
        rw [he] at hc
        exact hc.symm.trans hM
      · have hc:=hp (m-1) (by omega)
        rw [show (m-1)%2=1 by omega] at hc
        exact hc.symm.trans hlast
    have hall:∀i,i≤m→C i=1:=by
      intro i hi
      have hh:=hp i hi
      change C i=C (i%2) at hh
      rw [hh]
      have hr:i%2=0∨i%2=1:=by omega
      cases hr with
      |inl hR=>rw [hR,h0]
      |inr hR=>rw [hR,h1]
    intro i hi
    have he:=(inc_eq q i)
    change C (i+1)=(q i+C i)/10 at he
    rw [hall (i+1) (by omega),hall i (by omega)] at he
    change 9≤q i
    omega
  · intro h
    have hq:∀i,i<m→q i≤18:=columnSum_bounded d m hd
    have hc:∀i,i≤m→C i=1:=by
      intro i
      induction i with
      |zero=>intro _;exact h0
      |succ i ih=>
        intro hi
        have he:=inc_eq q i
        change C (i+1)=(q i+C i)/10 at he
        rw [ih (by omega)] at he
        have hL:=h i (by omega)
        have hU:=hq i (by omega)
        change 9≤q i at hL
        omega
    intro i hi
    have hj:m-1-i<m:=by omega
    unfold Fbody
    rw [plus_digit,plus_digit]
    change (q i+C i)%10=(q (m-1-i)+C (m-1-i))%10
    have hS:q i=q (m-1-i):=columnSum_symmetric d m i hi
    rw [hc i (by omega),hc (m-1-i) (by omega),hS]

/-- G at c=11 is the only ordinary growing equal-endpoint return.
Its exact ordered debt is zero precisely at palindrome. -/
theorem G11_pal_iff (d:Row)(m:Nat)(hm:0<m)(hd:∀i,i<m→d i≤9):
    Sym (Hdigits 7 d m) (m+1)↔
      11*value (red d m) m+7=7*10^m+2*(value d m+value (reflected d m) m):=by
  rw [value_sym _ _ (H_bound8 7 d m (by decide) hd)]
  have hH:=H_value 7 d m
  have hs:=Hsum 7 d m hm hd
  omega

def BadState (x:DefState):Prop:=
  let c:=x.a+x.b
  if 10≤c then c=11∧
    11*value (red x.d x.m) x.m+7=7*10^x.m+2*(value x.d x.m+value (reflected x.d x.m) x.m)
  else FC x.d x.m=1∧∀i,i<x.m→9≤Sraw x.d x.m i

/-- Exact one-clock original palindrome criterion for the complete
variable-clock complement state. No calendar or positivity added. -/
theorem bad_exact (x:DefState)(h:Valid x):Palindrome (numeral (next x))↔BadState x:=by
  obtain ⟨ha,ha9,hb,hm,hd⟩:=h
  simp only [next,numeral,BadState]
  split
  · rename_i hg
    change Palindrome (num 1 (x.a+x.b-10) (Hdigits (18-(x.a+x.b)) x.d x.m) (x.m+1)) ↔ _
    rw [num_pal _ _ _ _ (by decide) (by decide) (by omega) (H_bound8 _ _ _ (by omega) hd)]
    constructor
    · rintro ⟨hhead,hbody⟩
      have hc:x.a+x.b=11:=by omega
      refine ⟨hc,?_⟩
      rw [hc] at hbody
      exact (G11_pal_iff x.d x.m hm hd).mp hbody
    · rintro ⟨hc,hbody⟩
      refine ⟨by omega,?_⟩
      rw [hc]
      exact (G11_pal_iff x.d x.m hm hd).mpr hbody
  · rename_i hg
    split
    · rename_i h9
      change Palindrome (num 1 9 (G9body x.d x.m) (x.m+1)) ↔ _
      rw [num_pal _ _ _ _ (by decide) (by decide) (by decide) (G9body_bound _ _)]
      simp [h9.2]
    · rename_i hf
      have hC:=FC_bit x.d x.m hd
      have ha':0<x.a+x.b+1-FC x.d x.m:=by omega
      have hA:x.a+x.b+1-FC x.d x.m≤9:=by
        by_cases hc:x.a+x.b=9
        · have hC1:FC x.d x.m=1:=by omega
          omega
        · omega
      change Palindrome (num (x.a+x.b+1-FC x.d x.m) (x.a+x.b) (Fbody x.d x.m) x.m) ↔ _
      rw [num_pal (x.a+x.b+1-FC x.d x.m) (x.a+x.b) (Fbody x.d x.m) x.m ha' hA (by omega) (fun i _=>output_bounded _ _)]
      constructor
      · rintro ⟨he,hs⟩
        have h1:FC x.d x.m=1:=by omega
        exact ⟨h1,(Fbody_pal_iff x.d x.m hm hd h1).mp hs⟩
      · rintro ⟨h1,hs⟩
        exact ⟨by omega,(Fbody_pal_iff x.d x.m hm hd h1).mpr hs⟩

/-- A nonempty actual complement-state class avoiding the two debts
at every step is sufficient for one fixed finite Lychrel seed. -/
theorem existence_of_avoid (x:DefState)(h:Valid x)
    (hs:∀t,¬BadState (iter x t)):DecimalLychrelExistence:=by
  refine ⟨numeral (next x),?_⟩
  intro t
  have he:orbit (numeral (next x)) t=orbit (numeral x) (t+1):=by
    induction t with
    |zero=>exact (next_numeric x h).symm
    |succ t ih=>simp only [orbit];rw [ih];rfl
  rw [he,orbit_match x h (t+1)]
  change ¬Palindrome (numeral (next (iter x t)))
  exact fun hp=>hs t ((bad_exact _ (valid_iter x h t)).mp hp)

#print axioms num_pal
#print axioms Fbody_pal_iff
#print axioms G11_pal_iff
#print axioms bad_exact
#print axioms existence_of_avoid
end Fusion196.VariableClockBadDebt
