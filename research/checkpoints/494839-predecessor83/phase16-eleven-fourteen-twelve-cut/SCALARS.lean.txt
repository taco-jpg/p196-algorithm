import Std
namespace W20ScalarT240.Terminal16ElevenFourteenTwelveCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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

private theorem phase15_one_one_twelve (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hcarry : (s+c)/10=1)
    (hout : (s+1)%10+(s+c)%10=12) : s=15 ∧ c=1 := by
  by_cases h9 : s=9
  · subst s
    omega
  · have hlarge : 10≤s := by omega
    have hlow : (s+1)%10=s-9 := by omega
    have hhigh : (s+c)%10=s+c-10 := by omega
    rw [hlow,hhigh] at hout
    omega

private theorem phase14_seventeen_to_fifteen (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (hout : (p+1)%10+(17+(p+c)/10)%10=15) : p=7 ∨ p=16 := by
  have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases bits with bit | bit
  · rw [bit] at hout
    change (p+1)%10+7=15 at hout
    exact Or.inl (by omega)
  · rw [bit] at hout
    change (p+1)%10+8=15 at hout
    exact Or.inr (by omega)
 
private theorem phase14_sixteen_domain (p q c : Nat)
    (hp : p=7 ∨ p=16) (hq : q≤18) (hc : c≤1)
    (hout : (q+(p+1)/10)%10+(p+(q+c)/10)%10=16) :
    q=9 ∨ q=18 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · change q%10+(7+(q+c)/10)%10=16 at hout
    have hmod : (7+(q+c)/10)%10=7+(q+c)/10 := by omega
    rw [hmod] at hout
    omega
  · change (q+1)%10+(16+(q+c)/10)%10=16 at hout
    have hmod : (16+(q+c)/10)%10=6+(q+c)/10 := by omega
    rw [hmod] at hout
    omega

private theorem phase14_fourteen_domain (p q l c : Nat)
    (hp : p=9 ∨ p=18) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=14) :
    q=4 ∨ q=5 ∨ q=14 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl
  · have hsmall : (q+(9+l)/10)%10<10 := Nat.mod_lt _ (by decide)
    have hzero : (q+c)/10=0 := by omega
    rw [hzero] at hout
    have hlow : (9+l)/10≤1 := by omega
    omega
  · have hlow : (18+l)/10=1 := by omega
    have hmod : (18+(q+c)/10)%10=8+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega

private theorem phase14_fifteen_last_nine (p q l c : Nat)
    (hp : p=4 ∨ p=5 ∨ p=14) (hq : q≤18) (hl : l≤1) (hc : c≤1)
    (hout : (q+(p+l)/10)%10+(p+(q+c)/10)%10=15) :
    p=5 ∧ q=9 ∧ c=1 := by
  have hbit : (q+c)/10≤1 := by omega
  rcases hp with rfl | rfl | rfl
  · have hlow : (4+l)/10=0 := by omega
    have hmod : (4+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : q%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have hlow : (5+l)/10=0 := by omega
    have hmod : (5+(q+c)/10)%10=5+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    omega
  · have hlow : (14+l)/10=1 := by omega
    have hmod : (14+(q+c)/10)%10=4+(q+c)/10 := by omega
    rw [hlow,hmod] at hout
    have hsmall : (q+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

end W20ScalarT240.Terminal16ElevenFourteenTwelveCut
