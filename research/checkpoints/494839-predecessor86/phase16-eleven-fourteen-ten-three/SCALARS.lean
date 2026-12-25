import Std

namespace W20ScalarT240.Terminal16ElevenFourteenTenThreeEarlier
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem phase15_eleven_fourteen_ten_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=10) :
    p=15 ∧ q=16 ∧ r=14 ∧ c=1 := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hone : (p+(q+(r+c)/10)/10)/10=1 := by omega
  have pvalue : p=15 := by omega
  subst p
  have hqc_one : (q+(r+c)/10)/10=1 := by omega
  change (q+1)%10+(q+(r+c)/10)%10=14 at hthird
  have hqlarge : 10≤q := by
    by_cases hq9 : q=9
    · subst q
      omega
    · omega
  have hqlow : (q+1)%10=q-9 := by omega
  have hqhigh : (q+(r+c)/10)%10=q+(r+c)/10-10 := by omega
  rw [hqlow,hqhigh] at hthird
  have qvalue : q=16 := by omega
  have hrc_one : (r+c)/10=1 := by omega
  subst q
  change (r+1)%10+(r+c)%10=10 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrlow : (r+1)%10=r-9 := by omega
  have hrhigh : (r+c)%10=r+c-10 := by omega
  rw [hrlow,hrhigh] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase15_one_three (q c : Nat)
    (hq : q≤18) (hc : c≤1) (hcarry : (q+c)/10=1)
    (hout : (q+1)%10+(q+c)%10=3) : q=11 ∧ c=0 := by
  omega

private theorem phase15_zero_three_twelve (q c z : Nat)
    (hq : q≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (q+c)/10=0)
    (hout : (q+1)%10+(q+c)%10=z) :
    (z=3 ∧ q=1 ∧ c=0) ∨ (z=12 ∧ q=5 ∧ c=1) := by
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega,by omega⟩
  · exact Or.inr ⟨hz,by omega,by omega⟩

private theorem phase15_one_three_twelve (q c z : Nat)
    (hq : q≤18) (hc : c≤1) (hz : z=3 ∨ z=12)
    (hcarry : (q+c)/10=1)
    (hout : q%10+(q+c)%10=z) :
    (z=3 ∧ q=11 ∧ c=1) ∨ (z=12 ∧ q=16 ∧ c=0) := by
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega,by omega⟩
  · exact Or.inr ⟨hz,by omega,by omega⟩

private theorem phase14_fourteen_domain (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(18+(q+c)/10)%10=14) : q=5 ∨ q=14 := by
  have hb : (q+c)/10≤1 := by omega
  have hm : (18+(q+c)/10)%10=8+(q+c)/10 := by omega
  rw [hm] at hout
  omega

private theorem phase14_eleven_domain (p q l c : Nat)
    (hp : p=5 ∨ p=14) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=11) : q=6 ∨ q=15 := by
  have hb : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (5+l)/10=0 := by omega
    have hm : (5+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hm] at hout
    omega
  · have hlow : (14+l)/10=1 := by omega
    have hm : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hm] at hout
    omega

private theorem phase14_one_five_inverse (p q l c z : Nat)
    (hp : p=6 ∨ p=15) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=1 ∨ z=5)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    z=5 ∧ p=15 ∧ q=9 ∧ c=0 := by
  have hb : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (6+l)/10=0 := by omega
    have hm : (6+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hlow,hm] at hout
    omega
  · have hlow : (15+l)/10=1 := by omega
    have hm : (15+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hm] at hout
    have hz5 : z=5 := by omega
    exact ⟨hz5,rfl,by omega,by omega⟩

private theorem phase14_nine_eleven_sixteen (q c z : Nat)
    (hq : q≤18) (hc : c≤1) (hz : z=11 ∨ z=16)
    (hcarry : (q+c)/10=0)
    (hout : (q+1)%10+(9+(q+c)/10)%10=z) :
    (z=11 ∧ q=1) ∨ (z=16 ∧ q=6) := by
  rw [hcarry] at hout
  change (q+1)%10+9=z at hout
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega⟩
  · exact Or.inr ⟨hz,by omega⟩

private theorem phase13_sixteen_eighteen_five_fourteen (p q r c z : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hz : z=5 ∨ z=14)
    (hhead : 9+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=16)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=18)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=z) :
    p=8 ∧ q=9 ∧ ((z=5 ∧ r=2 ∧ c=1) ∨ (z=14 ∧ r=7 ∧ c=0)) := by
  have hrc : (r+c)/10≤1 := by omega
  have hqc : (q+(r+c)/10)/10≤1 := by omega
  have hpc : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have hzero : (p+(q+(r+c)/10)/10)/10=0 := by omega
  have psmall : p<10 := by omega
  have pcsmall : p+(q+(r+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt psmall,Nat.mod_eq_of_lt pcsmall] at hsecond
  have pvalue : p=8 := by omega
  have hqc_zero : (q+(r+c)/10)/10=0 := by omega
  subst p
  change q%10+(q+(r+c)/10)%10=18 at hthird
  have qsmall : q<10 := by omega
  have qcsmall : q+(r+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt qsmall,Nat.mod_eq_of_lt qcsmall] at hthird
  have qvalue : q=9 := by omega
  have hrc_zero : (r+c)/10=0 := by omega
  subst q
  change r%10+(r+c)%10=z at hfourth
  have rsmall : r<10 := by omega
  have rcsmall : r+c<10 := by omega
  rw [Nat.mod_eq_of_lt rsmall,Nat.mod_eq_of_lt rcsmall] at hfourth
  refine ⟨rfl,rfl,?_⟩
  rcases hz with hz | hz
  · exact Or.inl ⟨hz,by omega,by omega⟩
  · exact Or.inr ⟨hz,by omega,by omega⟩

private theorem phase12_six_fifteen_following_lower (p q l c : Nat)
    (hp : p=6 ∨ p=15) (hq : q≤18) (hl : l≤1) (hc : c≤1) :
    5≤(q+(p+l)/10)%10+(p+(q+c)/10)%10 := by
  have hb : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hm : (6+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hm]
    omega
  · have hm : (15+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hm]
    omega

private theorem phase13_zero_fifteen (q c : Nat)
    (hq : q≤18) (hc : c≤1) (hcarry : (q+c)/10=0)
    (hout : q%10+(q+c)%10=15) : q=7 ∧ c=1 := by
  omega

private theorem phase13_one_nine (q c : Nat)
    (hq : q≤18) (hc : c≤1) (hcarry : (q+c)/10=1)
    (hout : q%10+(q+c)%10=9) : (q=14 ∨ q=9) ∧ c=1 := by
  omega

private theorem phase13_four_final (f g c z : Nat)
    (hf : f=14 ∨ f=9) (hg : g≤18) (hc : c≤1)
    (hz : z=1 ∨ z=6) (hcarry : (g+c)/10=1)
    (hout : (g+f/10)%10+(g+c)%10=z) :
    (f=14 ∧ g=10 ∧ c=0 ∧ z=1) ∨
    (f=14 ∧ g=12 ∧ c=1 ∧ z=6) ∨
    (f=9 ∧ g=10 ∧ c=1 ∧ z=1) ∨
    (f=9 ∧ g=13 ∧ c=0 ∧ z=6) := by
  rcases hf with rfl | rfl
  · change (g+1)%10+(g+c)%10=z at hout
    rcases hz with hz | hz
    · exact Or.inl ⟨rfl,by omega,by omega,hz⟩
    · exact Or.inr (Or.inl ⟨rfl,by omega,by omega,hz⟩)
  · change g%10+(g+c)%10=z at hout
    rcases hz with hz | hz
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,hz⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega,hz⟩))

end W20ScalarT240.Terminal16ElevenFourteenTenThreeEarlier
