import Std
namespace W20ScalarT240.Terminal16ElevenFourteenOneCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem phase15_eleven_fourteen_one_inverse (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hhead : 8+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=11)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=14)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=1) :
    p=15 ∧ q=16 ∧ r=10 ∧ c=0 := by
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
  change (r+1)%10+(r+c)%10=1 at hfourth
  have hrlarge : 10≤r := by
    by_cases hr9 : r=9
    · subst r
      omega
    · omega
  have hrlow : (r+1)%10=r-9 := by omega
  have hrhigh : (r+c)%10=r+c-10 := by omega
  rw [hrlow,hrhigh] at hfourth
  exact ⟨rfl,rfl,by omega,by omega⟩

private theorem phase14_sixteen_forces_eighteen (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(16+(q+c)/10)%10=16) : q=18 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
  rw [hmod] at hout
  omega

private theorem phase14_ten_domain (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (hout : (q+1)%10+(18+(q+c)/10)%10=10) : q=1 ∨ q=10 := by
  have hbit : (q+c)/10≤1 := by omega
  have hmod : (18+(q+c)/10)%10=8+(q+c)/10 := by omega
  rw [hmod] at hout
  omega

private theorem phase13_sixteen_eighteen_pair (p q r c z : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hz : z=1 ∨ z=10)
    (hhead : 9+(8+(p+(q+(r+c)/10)/10)/10)%10=17)
    (hsecond : p%10+(p+(q+(r+c)/10)/10)%10=16)
    (hthird : (q+p/10)%10+(q+(r+c)/10)%10=18)
    (hfourth : (r+(q+p/10)/10)%10+(r+c)%10=z) :
    p=8 ∧ q=9 ∧ ((z=1 ∧ r=0 ∧ c=1) ∨ (z=10 ∧ r=5 ∧ c=0)) := by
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

private theorem phase12_nine_domain (p q l c : Nat)
    (hp : p=3 ∨ p=12) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=9) : q=6 ∨ q=15 := by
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

private theorem phase12_zero_five_corner (p q l c z : Nat)
    (hp : p=6 ∨ p=15) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hz : z=0 ∨ z=5)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=z) :
    z=5 ∧ p=15 ∧ q=9 ∧ c=0 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hlow : (6+l)/10=0 := by omega
    have hmod : (6+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (15+l)/10=1 := by omega
    have hmod : (15+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have zvalue : z=5 := by omega
    have hzero : (q+c)/10=0 := by omega
    exact ⟨zvalue,rfl,by omega,by omega⟩

end W20ScalarT240.Terminal16ElevenFourteenOneCut

