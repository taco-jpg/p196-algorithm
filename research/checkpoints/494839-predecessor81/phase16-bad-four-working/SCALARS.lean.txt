import Std

/-!
Scalar support for two original16 four-cell exclusions.
The original-cap adapters are authored separately by root.
The complete phase14_seventeen_to_eleven helper is copied exactly from
Terminal16TwoFiveCut source e6a2d707f91d6f8c89bf0ae325f480b6b531fc31.
All four remaining declarations are new scalar lemmas.
SOURCE ONLY: no compilation, replay, census or solver execution.
-/
namespace W20ScalarT240.Terminal16BadFourCells

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase14_seventeen_to_eleven (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (he : (p+1)%10+(17+(p+k)/10)%10=11) : p=3 ∨ p=12 := by
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at he
    change (p+1)%10+7=11 at he
    exact Or.inl (by omega)
  · rw [bit] at he
    change (p+1)%10+8=11 at he
    exact Or.inr (by omega)

private theorem phase15_two_fourteen_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=2)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=11 ∧ q=6 ∧ r=15 ∧ c=0 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=11 := by omega
  subst p
  have hzero : (q+(r+c)/10)/10=0 := by omega
  have hsmall : q+(r+c)/10<10 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=14 at hthird
  have hlow : q+1<10 := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hthird
  have qvalue : q=6 := by omega
  have hrc_one : (r+c)/10=1 := by omega
  subst q
  change r%10+(r+c)%10=10 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrmod : r%10=r-10 := by omega
  have hrcmod : (r+c)%10=r+c-10 := by omega
  rw [hrmod,hrcmod] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_eleven_five_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=15 ∧ q=12 ∧ r=0 ∧ c=0 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=15 := by omega
  subst p
  have hqc_one : (q+(r+c)/10)/10=1 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=5 at hthird
  have hqlarge : 10≤q := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  have hqlow : (q+1)%10=q-9 := by omega
  have hqhigh : (q+(r+c)/10)%10=q+(r+c)/10-10 := by omega
  rw [hqlow,hqhigh] at hthird
  have qvalue : q=12 := by omega
  have hrc_zero : (r+c)/10=0 := by omega
  subst q
  change (r+1)%10+(r+c)%10=1 at hfourth
  have hsmall : r+c<10 := by omega
  have hlow : r+1<10 := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase14_eleven_six_fifteen_impossible (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+(r+c)/10)/10)/10)%10=11)
    (hthird : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=6)
    (hfourth : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=15) :
    False := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have pdom := phase14_seventeen_to_eleven p ((q+(r+c)/10)/10) hp hqc hsecond
  have qdom : q=3 ∨ q=12 := by
    clear hfourth
    rcases pdom with rfl | rfl
    · change q%10+(3+(q+(r+c)/10)/10)%10=6 at hthird
      have hmod : (3+(q+(r+c)/10)/10)%10=3+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      omega
    · change (q+1)%10+(12+(q+(r+c)/10)/10)%10=6 at hthird
      have hmod : (12+(q+(r+c)/10)/10)%10=2+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      omega
  have high_le : (q+(r+c)/10)%10≤4 := by
    rcases qdom with rfl | rfl <;> omega
  have low_lt : (r+(q+(p+1)/10)/10)%10<10 :=
    Nat.mod_lt _ (by decide)
  omega

private theorem phase14_fifteen_twelve_zero_impossible (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hsecond : (p+1)%10+(17+(p+(q+(r+c)/10)/10)/10)%10=15)
    (hthird : (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=12)
    (hfourth : (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=0) :
    False := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have pdom : p=7 ∨ p=16 := by
    clear hthird hfourth
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
        (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at hsecond
      change (p+1)%10+7=15 at hsecond
      exact Or.inl (by omega)
    · rw [bit] at hsecond
      change (p+1)%10+8=15 at hsecond
      exact Or.inr (by omega)
  have qdom : q=5 ∨ q=14 := by
    clear hfourth
    rcases pdom with rfl | rfl
    · change q%10+(7+(q+(r+c)/10)/10)%10=12 at hthird
      have hmod : (7+(q+(r+c)/10)/10)%10=7+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      omega
    · change (q+1)%10+(16+(q+(r+c)/10)/10)%10=12 at hthird
      have hmod : (16+(q+(r+c)/10)/10)%10=6+(q+(r+c)/10)/10 := by omega
      rw [hmod] at hthird
      omega
  have high_ge : 4≤(q+(r+c)/10)%10 := by
    rcases qdom with rfl | rfl <;> omega
  omega

end W20ScalarT240.Terminal16BadFourCells
