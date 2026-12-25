import Std
namespace W20ScalarT240.Terminal16ElevenFiveThreeCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase15_eleven_five_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=15 ∧ q=12 ∧ r=4 ∧ c=1 := by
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
  change (r+1)%10+(r+c)%10=10 at hfourth
  have hsmall : r+c<10 := by omega
  have hlow : r+1<10 := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlow,Nat.mod_eq_of_lt hsmall] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_zero_one_three (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : s%10+(s+c)%10=3) : s=11 ∧ c=1 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : s%10=s-10 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    omega

private theorem phase15_eleven_five_three_inverse (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+(s+c)/10)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+(s+c)/10)/10)%10=5)
    (hfourth : (r+(q+p/10)/10)%10+(r+(s+c)/10)%10=10)
    (hfifth : (s+(r+(q+p/10)/10)/10)%10+(s+c)%10=3) :
    p=15 ∧ q=12 ∧ r=4 ∧ s=11 ∧ c=1 := by
  have hsc : (s+c)/10≤1 := by omega
  have v := phase15_eleven_five_ten_inverse p q r ((s+c)/10)
    hp hq hr hsc hhead hsecond hthird hfourth
  rcases v with ⟨rfl,rfl,rfl,hcarry⟩
  change s%10+(s+c)%10=3 at hfifth
  have v := phase15_zero_one_three s c hs hc hcarry hfifth
  exact ⟨rfl,rfl,rfl,v.1,v.2⟩

private theorem phase14_twelve_domain (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(16+(q+c)/10)%10=12) : q=5 ∨ q=14 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
  rw [hmod] at hout
  omega

private theorem phase14_four_inverse (q r c : Nat)
    (hq : q=5 ∨ q=14) (hr : r≤18) (hc : c≤1)
    (hout : (r+(q+1)/10)%10+(q+(r+c)/10)%10=4) :
    q=14 ∧ r=9 ∧ c=0 := by
  have hbit : (r+c)/10≤1 := by omega
  rcases hq with rfl | rfl
  · change r%10+(5+(r+c)/10)%10=4 at hout
    have hmod : (5+(r+c)/10)%10=5+(r+c)/10 := by omega
    rw [hmod] at hout
    omega
  · change (r+1)%10+(14+(r+c)/10)%10=4 at hout
    have hmod : (14+(r+c)/10)%10=4+(r+c)/10 := by omega
    rw [hmod] at hout
    have hzero : (r+c)/10=0 := by omega
    omega

private theorem phase14_eleven_after_nine (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=0)
    (hout : (s+1)%10+9=11) : s=1 := by
  omega

private theorem phase13_sixteen_fourteen_nine_one_inverse (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (hhead : 9+(8+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+(s+c)/10)/10)/10)%10=16)
    (hthird : (q+p/10)%10+(q+(r+(s+c)/10)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+(s+c)/10)%10=9)
    (hfifth : (s+(r+(q+p/10)/10)/10)%10+(s+c)%10=1) :
    p=8 ∧ q=7 ∧ r=4 ∧ s=10 ∧ c=1 := by
  have b4 : (s+c)/10≤1 := by omega
  have b3 : (r+(s+c)/10)/10≤1 := by omega
  have b2 : (q+(r+(s+c)/10)/10)/10≤1 := by omega
  have b1 : (p+(q+(r+(s+c)/10)/10)/10)/10≤1 := by omega
  have h1 : (p+(q+(r+(s+c)/10)/10)/10)/10=0 := by omega
  have psmall : p<10 := by omega
  have phigh : p+(q+(r+(s+c)/10)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt psmall,Nat.mod_eq_of_lt phigh] at hsecond
  have vp : p=8 := by omega
  have h2 : (q+(r+(s+c)/10)/10)/10=0 := by omega
  subst p
  change q%10+(q+(r+(s+c)/10)/10)%10=14 at hthird
  have qsmall : q<10 := by omega
  have qhigh : q+(r+(s+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt qhigh] at hthird
  have vq : q=7 := by omega
  have h3 : (r+(s+c)/10)/10=0 := by omega
  subst q
  change r%10+(r+(s+c)/10)%10=9 at hfourth
  have rsmall : r<10 := by omega
  have rhigh : r+(s+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt rhigh] at hfourth
  have vr : r=4 := by omega
  have h4 : (s+c)/10=1 := by omega
  subst r
  change s%10+(s+c)%10=1 at hfifth
  have slarge : 10≤s := by
    by_cases h9 : s=9
    · subst s
      omega
    · omega
  have slow : s%10=s-10 := by omega
  have shigh : (s+c)%10=s+c-10 := by omega
  rw [slow,shigh] at hfifth
  exact ⟨rfl,rfl,rfl,by omega,by omega⟩

private theorem phase12_eight_domain (p q c : Nat)
    (hp : p=5 ∨ p=14) (hq : q≤18) (hc : c≤1)
    (hout : (q+p/10)%10+(p+(q+c)/10)%10=8) : q=3 ∨ q=12 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(5+(q+c)/10)%10=8 at hout
    have hmod : (5+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hmod] at hout
    omega
  · change (q+1)%10+(14+(q+c)/10)%10=8 at hout
    have hmod : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hmod] at hout
    omega

private theorem phase12_seven_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=7) : q=4 ∨ q=13 := by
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

private theorem phase12_four_domain (p q l c : Nat)
    (hp : p=4 ∨ p=13) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=4) :
    q=0 ∨ (q=9 ∧ c=1) := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (13+l)/10=1 := by omega
    have hmod : (13+(q+c)/10)%10=3+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega

private theorem phase12_ten_corner (p q l c : Nat)
    (hp : p=0 ∨ (p=9 ∧ (q+c)/10=1))
    (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=10) :
    p=0 ∧ q=9 ∧ c=1 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with hzero | ⟨hnine,hcarry⟩
  · subst p
    have hlow : (0+l)/10=0 := by omega
    have hmod : (0+(q+c)/10)%10=(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · subst p
    rw [hcarry] at hout
    have hsmall : (q+(9+l)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

end W20ScalarT240.Terminal16ElevenFiveThreeCut
