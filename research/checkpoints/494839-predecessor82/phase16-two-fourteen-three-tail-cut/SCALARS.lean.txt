import Std

namespace W20ScalarT240.Terminal16TwoFourteenThreeTailCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase15_two_fourteen_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=2)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=11 ∧ q=6 ∧ r=10 ∧ c=1 := by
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
  change r%10+(r+c)%10=1 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrmod : r%10=r-10 := by omega
  have hrcmod : (r+c)%10=r+c-10 := by omega
  rw [hrmod,hrcmod] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_one_one_three (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : (s+1)%10+(s+c)%10=3) : s=11 ∧ c=0 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : (s+1)%10=s-9 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    omega

private theorem phase15_one_zero_three_twelve (s c z : Nat)
    (hs : s≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+(s+c)%10=z) :
    (z=3 ∧ s=1 ∧ c=0) ∨ (z=12 ∧ s=5 ∧ c=1) := by
  have hsmall : s+c<10 := by omega
  by_cases h9 : s=9
  · subst s
    rcases hz with rfl | rfl <;> omega
  · have hlow : s+1<10 := by omega
    rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hout
    rcases hz with rfl | rfl <;> omega

private theorem phase15_zero_one_three_twelve (s c z : Nat)
    (hs : s≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (s+c)/10=1)
    (hout : s%10+(s+c)%10=z) :
    (s=11 ∧ c=1) ∨ (s=16 ∧ c=0) := by
  by_cases h9 : s=9
  · subst s
    rcases hz with rfl | rfl <;> omega
  · have hlarge : 10≤s := by omega
    have hlow : s%10=s-10 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    rcases hz with rfl | rfl <;> omega

private theorem phase14_eleven_six_domain (p q c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hc : c≤1)
    (hout : (q+(p+1)/10)%10+(p+(q+c)/10)%10=6) :
    q=3 ∨ q=12 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(3+(q+c)/10)%10=6 at hout
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hmod] at hout
    omega
  · change (q+1)%10+(12+(q+c)/10)%10=6 at hout
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hmod] at hout
    omega

private theorem phase14_ten_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=10) :
    q=7 ∨ q=16 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (3+l)/10=0 := by omega
    have hmod : (3+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (12+l)/10=1 := by omega
    have hmod : (12+(q+c)/10)%10=2+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega

private theorem phase14_eleven_domain (p q l c : Nat)
    (hp : p=7 ∨ p=16) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=11) :
    q=4 ∨ q=13 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (7+l)/10=0 := by omega
    have hmod : (7+(q+c)/10)%10=7+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (16+l)/10=1 := by omega
    have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega

private theorem phase14_small_target_domain (p q l c z : Nat)
    (hp : p=4 ∨ p=13) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=1 ∨ z=5)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    z=5 ∧ (q=1 ∨ q=10) := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    rcases hz with rfl | rfl <;> omega
  · have hlow : (13+l)/10=1 := by omega
    have hmod : (13+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    rcases hz with rfl | rfl <;> omega

private theorem phase14_last_nine (p q l c z : Nat)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=11 ∨ z=16)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    p=1 ∧ q=9 ∧ c=1 ∧ z=11 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (1+l)/10=0 := by omega
    have hmod : (1+(q+c)/10)%10=1+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    rcases hz with rfl | rfl <;> omega
  · have hlow : (10+l)/10=1 := by omega
    have hmod : (10+(q+c)/10)%10=(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases hz with rfl | rfl <;> omega

end W20ScalarT240.Terminal16TwoFourteenThreeTailCut
