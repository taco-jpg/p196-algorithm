import P196.UniformSixRelaxationProbe.EvenEightEightSeventeenTurn

/-! A finite shared-field exclusion for the original Query15 return.
The twelve observed coefficients are [17,12,5,9,0,0,0,7,15,5,11,2],
with source inlets [1,0,1,1,0,0,0,1,0,1,0]. Target11 may equal T
and its inlet is free. No hidden period or chosen support witness is used.
Depth7 occurs only inside an arbitrary remainder of a depth6 update. -/
namespace UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- One shared twelve-row stencil. All bounds are source-only. -/
structure Rules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤10 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤10 → ∀ d, 1≤d → d≤5 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤10 → ∀ d, 1≤d → d≤6 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤10 → i%2=0 → ∀ d, 1≤d → d≤6 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤9 → i%2=1 → ∀ d, 1≤d → d≤6 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

def Values (A : Nat → Nat → Nat) : Prop :=
  A 0 1=17 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
  A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧
  A 8 1=15 ∧ A 9 1=5 ∧ A 10 1=11 ∧ A 11 1=2

def Inlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=1 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
  L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧
  L 8 1=0 ∧ L 9 1=1 ∧ L 10 1=0

private theorem even_lower (a l n h out : Nat)
    (he : out=(a+l)%10+(n+h)%10) : (a+l)%10≤out := by
  rw [he]
  omega

private theorem even_upper (a l n h out : Nat)
    (he : out=(a+l)%10+(n+h)%10) : out≤(a+l)%10+9 := by
  have hm := Nat.mod_lt (n+h) (show 0<10 by decide)
  omega

private theorem high_zero (a b q : Nat) (ha : a≤8) (hb : b≤1)
    (he : q=(a+b)/10) : q=0 := by omega

private theorem high_one (a b q : Nat)
    (ha : 10≤a) (hau : a≤18) (hb : b≤1)
    (he : q=(a+b)/10) : q=1 := by omega

private theorem nine_right_one (b : Nat) (hb : b≤1)
    (he : 0=(9+1)%10+(9+b)%10) : b=1 := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with hc | hc
  · rw [hc] at he
    omega
  · exact hc

private theorem low_zero_value (v k out : Nat)
    (hl : (v+k)/10=0) (he : out=v%10) : v=out := by
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hv] at he
  exact he.symm

private theorem low_zero_shift (v k out : Nat)
    (hl : (v+k)/10=0) (hout : 1≤out)
    (he : out=(v+1)%10) : v+1=out := by
  have hv : v≤9 := by omega
  by_cases hs : v+1<10
  · rw [Nat.mod_eq_of_lt hs] at he
    exact he.symm
  · have hv9 : v=9 := by omega
    rw [hv9] at he
    omega

private theorem odd00 (v k out : Nat)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+v%10) : out=2*v+k := by
  have hs : v+k<10 := by omega
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv] at he
  omega

private theorem odd11 (v k out : Nat)
    (hv : v≤18) (hk : k≤1) (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) :
    (v=9 ∧ k=1 ∧ out=0) ∨ (10≤v ∧ out+19=2*v+k) := by
  have hvlo : 9≤v := by omega
  by_cases h9 : v=9
  · have hk1 : k=1 := by omega
    rw [h9,hk1] at he
    exact Or.inl ⟨h9,hk1,by omega⟩
  · have hv10 : 10≤v := by omega
    have hq : (v+1)/10=1 := by omega
    have hm := Nat.mod_add_div (v+k) 10
    have hn := Nat.mod_add_div (v+1) 10
    rw [hl] at hm
    rw [hq] at hn
    exact Or.inr ⟨hv10,by omega⟩

private theorem port_mod (k : Nat) (hk : k≤1) : k%10=k :=
  Nat.mod_eq_of_lt (by omega)

private theorem small_port_mod (a k : Nat) (ha : a≤8) (hk : k≤1) :
    (a+k)%10=a+k := Nat.mod_eq_of_lt (by omega)

/-- The quotient is the actual inlet of the SAME preceding coefficient. -/

private theorem residue_pair (v k j d : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (_hd : 1≤d) (hdu : d≤8)
    (hl : k=(v+j)/10) (he : d=k+v%10) :
    (v=d ∧ k=0) ∨ (v=d+9 ∧ k=1) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc
  · have hv10 : v<10 := by omega
    rw [hc,Nat.mod_eq_of_lt hv10] at he
    exact Or.inl ⟨by omega,hc⟩
  · have hv9 : 9≤v := by omega
    have hv10 : 10≤v := by
      by_cases hn : v=9
      · rw [hn,hc] at he
        omega
      · omega
    have hq : v/10=1 := by omega
    have hm := Nat.mod_add_div v 10
    rw [hq] at hm
    exact Or.inr ⟨by omega,hc⟩

private theorem odd01 (a k out : Nat) (hk : k≤1)
    (hl : (a+k)/10=0)
    (he : out=(a+k)%10+(a+1)%10) :
    (a=9 ∧ k=0 ∧ out=9) ∨ (a≤8 ∧ out=2*a+k+1) := by
  have ha : a≤9 := by omega
  by_cases h9 : a=9
  · have hk0 : k=0 := by omega
    rw [h9,hk0] at he
    exact Or.inl ⟨h9,hk0,by omega⟩
  · have ha8 : a≤8 := by omega
    have hs : a+k<10 := by omega
    have hn : a+1<10 := by omega
    rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hn] at he
    exact Or.inr ⟨ha8,by omega⟩

private theorem odd10 (a k out : Nat) (ha : a≤18) (hk : k≤1)
    (hl : (a+k)/10=1)
    (he : out=(a+k)%10+a%10) :
    (a=9 ∧ k=1 ∧ out=9) ∨ (10≤a ∧ out+20=2*a+k) := by
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · have hk1 : k=1 := by omega
    rw [h9,hk1] at he
    exact Or.inl ⟨h9,hk1,by omega⟩
  · have ha10 : 10≤a := by omega
    have hq : a/10=1 := by omega
    have hm := Nat.mod_add_div (a+k) 10
    have hn := Nat.mod_add_div a 10
    rw [hl] at hm
    rw [hq] at hn
    exact Or.inr ⟨ha10,by omega⟩

private theorem n_zero (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 6=(13+k)%10+(v+1)%10) : v=2 ∨ v=11 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem n_two (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 9=(13+k)%10+(v+1)%10) : v=5 ∨ v=14 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem n_four (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 3=(0+k)%10+(v+0)%10) : v=3 ∨ v=12 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem p_two_small (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 11=(5+k)%10+(v+0)%10) : v=6 ∨ v=15 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem p_two_large (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 11=(14+k)%10+(v+1)%10) : v=6 ∨ v=15 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem p_six_b (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 9=(7+k)%10+(v+0)%10) : v=2 ∨ v=11 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem p_six_a (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 10=(2+k)%10+(v+0)%10) : v=8 ∨ v=17 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem q_four_a (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 8=(17+k)%10+(v+1)%10) : v=0 ∨ v=9 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem t_two_a (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 4=(2+k)%10+(v+0)%10) : v=2 ∨ v=11 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem v_one (v k : Nat) (_hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 13=(v+k)%10+(v+1)%10) : v=6 ∧ k=0 := by
  have hs := odd01 v k 13 hk hl he
  rcases hs with hs | hs <;> omega

private theorem v_three (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 0=(v+k)%10+(v+1)%10) : v=9 ∧ k=1 := by
  have hs := odd11 v k 0 hv hk hl he
  rcases hs with hs | hs <;> omega

private theorem v_five (v k : Nat) (_hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 7=(v+k)%10+v%10) : v=3 ∧ k=1 := by
  have hs := odd00 v k 7 hl he
  omega

private theorem v_seven (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 9=(v+k)%10+v%10) : (v=9 ∨ v=14) ∧ k=1 := by
  have hs := odd10 v k 9 hv hk hl he
  rcases hs with hs | hs <;> omega

private theorem v_nine (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 0=(v+k)%10+v%10) : v=10 ∧ k=0 := by
  have hs := odd10 v k 0 hv hk hl he
  rcases hs with hs | hs <;> omega

private theorem n_one (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=5 ∨ out=14)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+v%10) : (v=2 ∧ k=1 ∧ out=5) ∨ (v=7 ∧ k=0 ∧ out=14) := by
  have hs := odd00 v k out hl he
  rcases hout with hout | hout
  all_goals omega

private theorem n_three (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hout : out=3 ∨ out=12)
    (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) : (v=11 ∧ k=0 ∧ out=3) ∨ (v=15 ∧ k=1 ∧ out=12) := by
  have hs := odd11 v k out hv hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem p_one_high (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hout : out=6 ∨ out=15)
    (hl : (v+k)/10=1)
    (he : out=(v+k)%10+v%10) : 13≤v := by
  have hs := odd10 v k out hv hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem p_one_low (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=6 ∨ out=15)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+v%10) : (v=3 ∧ k=0 ∧ out=6) ∨ (v=7 ∧ k=1 ∧ out=15) := by
  have hs := odd00 v k out hl he
  rcases hout with hout | hout
  all_goals omega

private theorem p_five_b (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hout : out=2 ∨ out=11)
    (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) : v=10 ∨ v=15 := by
  have hs := odd11 v k out hv hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem p_five_a (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=8 ∨ out=17)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+(v+1)%10) : (v=3 ∧ k=1 ∧ out=8) ∨ (v=8 ∧ k=0 ∧ out=17) := by
  have hs := odd01 v k out hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem q_three_a (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=0 ∨ out=9)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+v%10) : (v=0 ∧ k=0 ∧ out=0) ∨ (v=4 ∧ k=1 ∧ out=9) := by
  have hs := odd00 v k out hl he
  rcases hout with hout | hout
  all_goals omega

private theorem t_one_a (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=2 ∨ out=11)
    (hl : (v+k)/10=0)
    (he : out=(v+k)%10+(v+1)%10) : (v=0 ∧ k=1 ∧ out=2) ∨ (v=5 ∧ k=0 ∧ out=11) := by
  have hs := odd01 v k out hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem n_five (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hout : out=2 ∨ out=7)
    (hl : (v+k)/10=1)
    (he : out=(v+k)%10+v%10) : (v=11 ∧ k=0 ∧ out=2) ∨ (v=13 ∧ k=1 ∧ out=7) := by
  have hs := odd10 v k out hv hk hl he
  rcases hout with hout | hout
  all_goals rcases hs with hs | hs <;> omega

private theorem q_one_a (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 2=(v+k)%10+v%10) : v=11 ∧ k=0 := by
  have hs := odd10 v k 2 hv hk hl he
  rcases hs with hs | hs <;> omega

private theorem v_start (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 12=(17+1)%10+(v+1)%10) : v=13 := by omega

private theorem v_two (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 9=(5+1)%10+v%10) : v=13 := by omega

private theorem low0_shift_zero (v k : Nat)
    (hl : (v+k)/10=0) (he : 0=(v+1)%10) : v=9 := by omega

private theorem low_nine_zero (k : Nat) (hl : (9+k)/10=0) : k=0 := by omega

private theorem n_eight (n j : Nat)
    (hl : (n+j)/10=0)
    (he : 10=(9+0)%10+(n+1)%10) : n=0 := by
  have hs : 1=(n+1)%10 := by omega
  have hh := low_zero_shift n j 1 hl (by decide) hs
  omega

private theorem five_to_fifteen (p r j : Nat)
    (hp : p≤18) (hr : r≤1) (hj : j≤1)
    (hl : j=(p+r)/10)
    (he : 15=(5+j)%10+p%10) : j=1 ∧ p=9 ∧ r=1 := by
  rw [small_port_mod 5 j (by decide) hj] at he
  have hc : j=0 ∨ j=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega

private theorem low_one_ceiling (p r : Nat) (hp : p≤9) (hr : r≤1)
    (hl : (p+r)/10=1) : p=9 ∧ r=1 := by omega

private theorem low_one_not_three (j : Nat) (hj : j≤1)
    (hl : (3+j)/10=1) : False := by omega

private theorem n_zero_to_two (n j p r : Nat)
    (hn : n=2 ∨ n=11) (hj : j≤1) (hp : p≤18) (hr : r≤1)
    (hl : j=(p+r)/10)
    (he : 2=(n+j)%10+(p+(n+1)/10)%10) :
    p=0 ∨ (p=9 ∧ r=1) := by
  have hjc : j=0 ∨ j=1 := by omega
  rcases hn with hn | hn <;> rcases hjc with hjc | hjc <;>
    rw [hn,hjc] at he <;> rw [hjc] at hl <;> omega

private theorem n_zero_to_seven (n j p r : Nat)
    (hn : n=2 ∨ n=11) (hj : j≤1) (hp : p≤18) (hr : r≤1)
    (hl : j=(p+r)/10)
    (he : 7=(n+j)%10+(p+(n+1)/10)%10) :
    p=5 ∨ p=14 := by
  have hjc : j=0 ∨ j=1 := by omega
  rcases hn with hn | hn <;> rcases hjc with hjc | hjc <;>
    rw [hn,hjc] at he <;> rw [hjc] at hl <;> omega

private theorem p_zero_upper (p r n h out : Nat)
    (hp : p=0 ∨ (p=9 ∧ r=1)) (hr : r≤1)
    (he : out=(p+r)%10+(n+h)%10) : out≤10 := by
  have hu := even_upper p r n h out he
  rcases hp with hp | ⟨hp,hr1⟩
  · rw [hp,small_port_mod 0 r (by decide) hr] at hu
    omega
  · rw [hp,hr1] at hu
    omega

private theorem p_zero_lower (p r n h out : Nat)
    (hp : p=5 ∨ p=14) (hr : r≤1)
    (he : out=(p+r)%10+(n+h)%10) : 4≤out := by
  have hu := even_lower p r n h out he
  have hc : r=0 ∨ r=1 := by omega
  rcases hp with hp | hp <;> rcases hc with hc | hc <;>
    rw [hp,hc] at hu <;> omega

private theorem q_zero_cases (p r h q s : Nat)
    (hp : p=5 ∨ p=14) (hr : r≤1) (hh : h≤1)
    (hq : q≤18) (hs : s≤1)
    (hl : r=(q+s)/10)
    (he : 7=(p+r)%10+(q+(p+h)/10)%10) :
    q=2 ∨ q=11 := by
  have hrc : r=0 ∨ r=1 := by omega
  have hhc : h=0 ∨ h=1 := by omega
  rcases hp with hp | hp <;> rcases hrc with hrc | hrc <;>
    rcases hhc with hhc | hhc <;> rw [hp,hrc,hhc] at he <;>
    rw [hrc] at hl <;> omega

private theorem q_zero_upper (q s n h out : Nat)
    (hq : q=2 ∨ q=11) (hs : s≤1)
    (he : out=(q+s)%10+(n+h)%10) : out≤12 := by
  have hu := even_upper q s n h out he
  have hc : s=0 ∨ s=1 := by omega
  rcases hq with hq | hq <;> rcases hc with hc | hc <;>
    rw [hq,hc] at hu <;> omega

private theorem fourteen_upper (k n h out : Nat) (hk : k≤1)
    (he : out=(14+k)%10+(n+h)%10) : out≤14 := by
  have hu := even_upper 14 k n h out he
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hu <;> omega

private theorem seventeen_lower (k n h out : Nat) (hk : k≤1)
    (he : out=(17+k)%10+(n+h)%10) : 7≤out := by
  have hu := even_lower 17 k n h out he
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hu <;> omega

private theorem two_lower (k n h out : Nat) (hk : k≤1)
    (he : out=(2+k)%10+(n+h)%10) : 2≤out := by
  have hu := even_lower 2 k n h out he
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hu <;> omega

private theorem fifteen_lower (k n h out : Nat) (hk : k≤1)
    (he : out=(15+k)%10+(n+h)%10) : 5≤out := by
  have hu := even_lower 15 k n h out he
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hu <;> omega

private theorem nine_one_upper (n h out : Nat)
    (he : out=(9+1)%10+(n+h)%10) : out≤9 := by
  have hu := even_upper 9 1 n h out he
  omega

private theorem p_three_lower (p r target k n j x : Nat)
    (hp0 : 5≤p) (hp1 : p≤9) (hr : r≤1)
    (_hk : k≤1) (hj : j≤1) (hx : x≤1)
    (hl : (p+r)/10=0)
    (ho : target=(p+r)%10+(p+1)%10)
    (hkq : k=(target+j)/10)
    (he : n=(3+k)%10+target%10)
    (hn : (n+x)/10=1) : 7≤p := by
  by_cases hgood : 7≤p
  · exact hgood
  · have hp : p=5 ∨ p=6 := by omega
    rcases hp with hp | hp <;> rw [hp] at hl ho <;> omega

private theorem middle_q (q s out r p target : Nat)
    (hq : q≤12) (hs : s≤1) (hr : r≤1)
    (hp : p≤1) (hnext0 : 7≤target) (hnext1 : target≤9)
    (hl : (q+s)/10=1)
    (ho : out=(q+s)%10+q%10)
    (hrq : r=(out+p)/10)
    (he : target=(15+r)%10+(out+1)%10) :
    r=0 ∧ 1≤out ∧ out≤3 ∧ target=6+out := by
  have hq18 : q≤18 := by omega
  have hh := odd10 q s out hq18 hs hl ho
  have hout : out≤9 := by
    rcases hh with hh | hh <;> omega
  by_cases h9 : out=9
  · rw [h9] at he
    have hc : r=0 ∨ r=1 := by omega
    rcases hc with hc | hc <;> rw [hc] at he <;> omega
  · have hout8 : out≤8 := by omega
    have hr0 : r=0 := by omega
    have hm : (out+1)%10=out+1 := Nat.mod_eq_of_lt (by omega)
    rw [hr0,hm] at he
    exact ⟨hr0,by omega,by omega,by omega⟩

private theorem n_five_upper (p r target k n j : Nat)
    (hp0 : 7≤p) (hp1 : p≤9) (hr : r≤1)
    (hk : k≤1) (hj : j≤1)
    (hl : (p+r)/10=0)
    (ho : target=(p+r)%10+(p+1)%10)
    (hkq : k=(target+j)/10)
    (he : n=(3+k)%10+target%10) : n≤13 := by
  have hc : p=7 ∨ p=8 ∨ p=9 := by omega
  rcases hc with hc | hc | hc <;> rw [hc] at hl ho <;> omega

private theorem n_six_upper (n j out : Nat)
    (hn : n≤13) (hj : j≤1)
    (hl : (n+j)/10=1)
    (he : out=(n+j)%10+n%10) : out≤9 := by
  have hn18 : n≤18 := by omega
  have hs := odd10 n j out hn18 hj hl he
  rcases hs with hs | hs <;> omega

private theorem n_six_selected (n j k out : Nat)
    (hn : n≤9) (hj : j≤1) (hk : k≤1)
    (hout : out=9 ∨ out=14)
    (hl : k=(n+j)/10)
    (he : out=(7+k)%10+n%10) :
    (n=2 ∧ k=0 ∧ out=9) ∨ (n=7 ∧ k=0 ∧ out=14) := by
  rw [small_port_mod 7 k (by decide) hk,
    Nat.mod_eq_of_lt (show n<10 by omega)] at he
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rcases hout with hout | hout <;> omega

private theorem tail_eleven (p r target k j : Nat)
    (hp0 : 7≤p) (hp1 : p≤9) (hr : r≤1)
    (hk : k≤1) (hj : j≤1)
    (hl : (p+r)/10=0)
    (ho : target=(p+r)%10+(p+1)%10)
    (hkq : k=(target+j)/10)
    (he : 11=(3+k)%10+target%10) :
    p=8 ∧ r=0 ∧ target=17 ∧ k=1 := by
  have hc : p=7 ∨ p=8 ∨ p=9 := by omega
  have hkc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc | hc <;> rcases hkc with hkc | hkc <;>
    rw [hc] at hl ho <;> rw [hkc] at hkq he <;> omega

private theorem tail_thirteen (p r target k j : Nat)
    (hp0 : 7≤p) (hp1 : p≤9) (hr : r≤1)
    (hk : k≤1) (hj : j≤1)
    (hl : (p+r)/10=0)
    (ho : target=(p+r)%10+(p+1)%10)
    (hkq : k=(target+j)/10)
    (he : 13=(3+k)%10+target%10) :
    p=9 ∧ r=0 ∧ target=9 ∧ k=1 ∧ j=1 := by
  have hc : p=7 ∨ p=8 ∨ p=9 := by omega
  have hkc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc | hc <;> rcases hkc with hkc | hkc <;>
    rw [hc] at hl ho <;> rw [hkc] at hkq he <;> omega

private theorem depth_zero (q s n u : Nat)
    (hq : q=2 ∨ q=11) (hs : s≤1) (hn : n≤18) (hu : u≤1)
    (hl : s=(n+u)/10)
    (he : 11=(q+s)%10+(n+q/10)%10) :
    (n=9 ∧ u=0) ∨ n=18 := by
  have hsc : s=0 ∨ s=1 := by omega
  rcases hq with hq | hq <;> rcases hsc with hsc | hsc <;>
    rw [hq,hsc] at he <;> rw [hsc] at hl <;> omega

private theorem depth_one_lower (n u z h out : Nat)
    (hn : (n=9 ∧ u=0) ∨ n=18) (hu : u≤1)
    (he : out=(n+u)%10+(z+h)%10) : 8≤out := by
  have hs := even_lower n u z h out he
  rcases hn with ⟨hn,hu0⟩ | hn
  · rw [hn,hu0] at hs
    omega
  · have hc : u=0 ∨ u=1 := by omega
    rcases hc with hc | hc <;> rw [hn,hc] at hs <;> omega

private theorem observed_nine (v k : Nat)
    (hl : (v+k)/10=0)
    (he : 5=(15+0)%10+(v+1)%10) : v=9 := by
  have hs : 0=(v+1)%10 := by omega
  exact low0_shift_zero v k hl hs

private theorem observed_zero (v k : Nat)
    (hl : (v+k)/10=0)
    (he : 2=(11+0)%10+(v+1)%10) : v=0 := by
  have hs : 1=(v+1)%10 := by omega
  have hh := low_zero_shift v k 1 hl (by decide) hs
  omega

private theorem pair_high (a h : Nat) (ha : a=2 ∨ a=11)
    (hh : h≤1) : (a+h)/10=a/10 := by
  rcases ha with ha | ha <;> rw [ha] <;> omega

private theorem low_zero_upper (p k : Nat) (hl : (p+k)/10=0) : p≤9 := by omega

private theorem fifteen_low (k r : Nat) (hr : r≤1)
    (hl : k=(15+r)/10) : k=1 := by omega

private theorem six_plus_eight (q : Nat) (h : 8=6+q) : q=2 := by omega

private theorem match_tail (n j target k out : Nat)
    (hn : (n=11 ∧ j=0 ∧ target=2) ∨ (n=13 ∧ j=1 ∧ target=7))
    (he : (target=2 ∧ k=0 ∧ out=9) ∨ (target=7 ∧ k=0 ∧ out=14)) :
    (n=11 ∧ j=0 ∧ target=2 ∧ out=9) ∨
    (n=13 ∧ j=1 ∧ target=7 ∧ out=14) := by
  rcases hn with hn | hn <;> rcases he with he | he <;> omega

private theorem first_layer (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) (inlets : Inlets L) :
    (H 0 1=1 ∧ H 1 1=1 ∧ H 2 1=0 ∧ H 3 1=1 ∧ H 4 1=0 ∧ H 5 1=0 ∧ H 6 1=0 ∧ H 7 1=0 ∧ H 8 1=1 ∧ H 9 1=0 ∧ H 10 1=1) ∧
    (A 0 2=13 ∧ A 1 2=6 ∧ A 2 2=13 ∧ A 3 2=9 ∧ A 4 2=0 ∧ A 5 2=3 ∧ A 6 2=7 ∧ (A 7 2=9 ∨ A 7 2=14) ∧ A 8 2=9 ∧ A 9 2=10 ∧ A 10 2=0) ∧
    L 1 2=0 ∧ L 3 2=1 ∧ L 5 2=1 ∧ L 7 2=1 ∧
    L 8 2=0 ∧ L 9 2=0 ∧ A 8 3=0 := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩
  rcases inlets with ⟨l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩
  have h0 : H 0 1=1 :=
    high_one 17 (H 0 0) (H 0 1) (by decide) (by decide) (r.bounds 0 (by decide) 0).2.2
      (by simpa only [w0] using (show H 0 1=(A 0 1+H 0 0)/10 from r.high 0 (by decide) 1 (by decide) (by decide)))
  have h1 : H 1 1=1 :=
    high_one 12 (H 1 0) (H 1 1) (by decide) (by decide) (r.bounds 1 (by decide) 0).2.2
      (by simpa only [w1] using (show H 1 1=(A 1 1+H 1 0)/10 from r.high 1 (by decide) 1 (by decide) (by decide)))
  have h2 : H 2 1=0 :=
    high_zero 5 (H 2 0) (H 2 1) (by decide) (r.bounds 2 (by decide) 0).2.2
      (by simpa only [w2] using (show H 2 1=(A 2 1+H 2 0)/10 from r.high 2 (by decide) 1 (by decide) (by decide)))
  have h4 : H 4 1=0 :=
    high_zero 0 (H 4 0) (H 4 1) (by decide) (r.bounds 4 (by decide) 0).2.2
      (by simpa only [w4] using (show H 4 1=(A 4 1+H 4 0)/10 from r.high 4 (by decide) 1 (by decide) (by decide)))
  have h5 : H 5 1=0 :=
    high_zero 0 (H 5 0) (H 5 1) (by decide) (r.bounds 5 (by decide) 0).2.2
      (by simpa only [w5] using (show H 5 1=(A 5 1+H 5 0)/10 from r.high 5 (by decide) 1 (by decide) (by decide)))
  have h6 : H 6 1=0 :=
    high_zero 0 (H 6 0) (H 6 1) (by decide) (r.bounds 6 (by decide) 0).2.2
      (by simpa only [w6] using (show H 6 1=(A 6 1+H 6 0)/10 from r.high 6 (by decide) 1 (by decide) (by decide)))
  have h7 : H 7 1=0 :=
    high_zero 7 (H 7 0) (H 7 1) (by decide) (r.bounds 7 (by decide) 0).2.2
      (by simpa only [w7] using (show H 7 1=(A 7 1+H 7 0)/10 from r.high 7 (by decide) 1 (by decide) (by decide)))
  have h8 : H 8 1=1 :=
    high_one 15 (H 8 0) (H 8 1) (by decide) (by decide) (r.bounds 8 (by decide) 0).2.2
      (by simpa only [w8] using (show H 8 1=(A 8 1+H 8 0)/10 from r.high 8 (by decide) 1 (by decide) (by decide)))
  have h9 : H 9 1=0 :=
    high_zero 5 (H 9 0) (H 9 1) (by decide) (r.bounds 9 (by decide) 0).2.2
      (by simpa only [w9] using (show H 9 1=(A 9 1+H 9 0)/10 from r.high 9 (by decide) 1 (by decide) (by decide)))
  have h10 : H 10 1=1 :=
    high_one 11 (H 10 0) (H 10 1) (by decide) (by decide) (r.bounds 10 (by decide) 0).2.2
      (by simpa only [w10] using (show H 10 1=(A 10 1+H 10 0)/10 from r.high 10 (by decide) 1 (by decide) (by decide)))
  have hr3 : H 3 0=1 := nine_right_one (H 3 0) (r.bounds 3 (by decide) 0).2.2
    (by simpa only [w3,w4,l3] using (show A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 from r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)))
  have h3 : H 3 1=1 := by simpa only [w3,hr3] using (show H 3 1=(A 3 1+H 3 0)/10 from r.high 3 (by decide) 1 (by decide) (by decide))
  have v0 : A 0 2=13 := v_start (A 0 2) (L 0 2) (r.bounds 0 (by decide) 2).1 (r.bounds 0 (by decide) 2).2.1
    (by simpa only [l0] using (show L 0 1=(A 0 2+L 0 2)/10 from r.low 0 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w0,w1,l0,h0] using (show A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 from r.even 0 (by decide) (by decide) 1 (by decide) (by decide)))
  have v2 : A 2 2=13 := v_two (A 2 2) (L 2 2) (r.bounds 2 (by decide) 2).1 (r.bounds 2 (by decide) 2).2.1
    (by simpa only [l2] using (show L 2 1=(A 2 2+L 2 2)/10 from r.low 2 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w2,w3,l2,h2,Nat.add_zero] using (show A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 from r.even 2 (by decide) (by decide) 1 (by decide) (by decide)))
  have v4 : A 4 2=0 := low_zero_value (A 4 2) (L 4 2) 0
    (by simpa only [l4] using (show L 4 1=(A 4 2+L 4 2)/10 from r.low 4 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w4,w5,l4,h4,Nat.zero_add,Nat.add_zero,Nat.zero_mod] using (show A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 from r.even 4 (by decide) (by decide) 1 (by decide) (by decide)))
  have v6 : A 6 2=7 := low_zero_value (A 6 2) (L 6 2) 7
    (by simpa only [l6] using (show L 6 1=(A 6 2+L 6 2)/10 from r.low 6 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w6,w7,l6,h6,Nat.zero_add,Nat.add_zero,Nat.zero_mod] using (show A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 from r.even 6 (by decide) (by decide) 1 (by decide) (by decide)))
  have v8 : A 8 2=9 := observed_nine (A 8 2) (L 8 2)
    (by simpa only [l8] using (show L 8 1=(A 8 2+L 8 2)/10 from r.low 8 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w8,w9,l8,h8] using (show A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 from r.even 8 (by decide) (by decide) 1 (by decide) (by decide)))
  have v10 : A 10 2=0 := observed_zero (A 10 2) (L 10 2)
    (by simpa only [l10] using (show L 10 1=(A 10 2+L 10 2)/10 from r.low 10 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [w10,w11,l10,h10] using (show A 11 1=(A 10 1+L 10 1)%10+(A 10 2+H 10 1)%10 from r.even 10 (by decide) (by decide) 1 (by decide) (by decide)))
  have vv1 : A 1 2=6 ∧ L 1 2=0 :=
    v_one (A 1 2) (L 1 2) (r.bounds 1 (by decide) 2).1 (r.bounds 1 (by decide) 2).2.1
      (by simpa only [l1] using (show L 1 1=(A 1 2+L 1 2)/10 from r.low 1 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v2,h1,Nat.add_zero] using (show A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 from r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)))
  have v1 := vv1.1
  have k1 := vv1.2
  have vv3 : A 3 2=9 ∧ L 3 2=1 :=
    v_three (A 3 2) (L 3 2) (r.bounds 3 (by decide) 2).1 (r.bounds 3 (by decide) 2).2.1
      (by simpa only [l3] using (show L 3 1=(A 3 2+L 3 2)/10 from r.low 3 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v4,h3,Nat.add_zero] using (show A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 from r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)))
  have v3 := vv3.1
  have k3 := vv3.2
  have vv5 : A 5 2=3 ∧ L 5 2=1 :=
    v_five (A 5 2) (L 5 2) (r.bounds 5 (by decide) 2).1 (r.bounds 5 (by decide) 2).2.1
      (by simpa only [l5] using (show L 5 1=(A 5 2+L 5 2)/10 from r.low 5 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v6,h5,Nat.add_zero] using (show A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 from r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)))
  have v5 := vv5.1
  have k5 := vv5.2
  have vv7 : (A 7 2=9 ∨ A 7 2=14) ∧ L 7 2=1 :=
    v_seven (A 7 2) (L 7 2) (r.bounds 7 (by decide) 2).1 (r.bounds 7 (by decide) 2).2.1
      (by simpa only [l7] using (show L 7 1=(A 7 2+L 7 2)/10 from r.low 7 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v8,h7,Nat.add_zero] using (show A 8 2=(A 7 2+L 7 2)%10+(A 7 2+H 7 1)%10 from r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)))
  have v7 := vv7.1
  have k7 := vv7.2
  have vv9 : A 9 2=10 ∧ L 9 2=0 :=
    v_nine (A 9 2) (L 9 2) (r.bounds 9 (by decide) 2).1 (r.bounds 9 (by decide) 2).2.1
      (by simpa only [l9] using (show L 9 1=(A 9 2+L 9 2)/10 from r.low 9 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v10,h9,Nat.add_zero] using (show A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 1)%10 from r.odd 9 (by decide) (by decide) 2 (by decide) (by decide)))
  have v9 := vv9.1
  have k9 := vv9.2
  have k8 : L 8 2=0 := low_nine_zero (L 8 2)
    (by simpa only [l8,v8] using (show L 8 1=(A 8 2+L 8 2)/10 from r.low 8 (by decide) 1 (by decide) (by decide)).symm)
  have hv8 : H 8 2=1 := by simpa only [v8,h8] using (show H 8 2=(A 8 2+H 8 1)/10 from r.high 8 (by decide) 2 (by decide) (by decide))
  have n8 : A 8 3=0 := n_eight (A 8 3) (L 8 3)
    (by simpa only [k8] using (show L 8 2=(A 8 3+L 8 3)/10 from r.low 8 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [v8,v9,k8,hv8] using (show A 9 2=(A 8 2+L 8 2)%10+(A 8 3+H 8 2)%10 from r.even 8 (by decide) (by decide) 2 (by decide) (by decide)))
  exact ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10⟩,k1,k3,k5,k7,k8,k9,n8⟩

private theorem head_depths (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) (inlets : Inlets L) :
    A 1 3=7 ∧ A 2 3=14 ∧ A 3 3=11 ∧ A 4 3=3 ∧
    L 1 3=0 ∧ L 2 3=1 ∧ L 3 3=0 ∧
    (A 0 4=5 ∨ A 0 4=14) ∧ A 1 4=7 ∧ L 1 4=1 ∧
    A 2 4=15 ∧ (A 0 5=2 ∨ A 0 5=11) := by
  rcases first_layer A L H r values inlets with
    ⟨⟨_,_,_,h3,_,_,_,_,_,_,_⟩,
      ⟨v0,v1,v2,v3,v4,v5,_,_,_,_,_⟩,k1,k3,k5,_,_,_,_⟩
  have hv0 : H 0 2=1 :=
    high_one 13 (H 0 1) (H 0 2) (by decide) (by decide) (r.bounds 0 (by decide) 1).2.2
      (by simpa only [v0] using (show H 0 2=(A 0 2+H 0 1)/10 from r.high 0 (by decide) 2 (by decide) (by decide)))
  have hv1 : H 1 2=0 :=
    high_zero 6 (H 1 1) (H 1 2) (by decide) (r.bounds 1 (by decide) 1).2.2
      (by simpa only [v1] using (show H 1 2=(A 1 2+H 1 1)/10 from r.high 1 (by decide) 2 (by decide) (by decide)))
  have hv2 : H 2 2=1 :=
    high_one 13 (H 2 1) (H 2 2) (by decide) (by decide) (r.bounds 2 (by decide) 1).2.2
      (by simpa only [v2] using (show H 2 2=(A 2 2+H 2 1)/10 from r.high 2 (by decide) 2 (by decide) (by decide)))
  have hv4 : H 4 2=0 :=
    high_zero 0 (H 4 1) (H 4 2) (by decide) (r.bounds 4 (by decide) 1).2.2
      (by simpa only [v4] using (show H 4 2=(A 4 2+H 4 1)/10 from r.high 4 (by decide) 2 (by decide) (by decide)))
  have hv3 : H 3 2=1 := by simpa only [v3,h3] using (show H 3 2=(A 3 2+H 3 1)/10 from r.high 3 (by decide) 2 (by decide) (by decide))
  have nc0 : A 0 3=2 ∨ A 0 3=11 := n_zero (A 0 3) (L 0 2) (L 0 3)
    (r.bounds 0 (by decide) 3).1 (r.bounds 0 (by decide) 2).2.1 (r.bounds 0 (by decide) 3).2.1
    (show L 0 2=(A 0 3+L 0 3)/10 from r.low 0 (by decide) 2 (by decide) (by decide)) (by simpa only [v0,v1,hv0] using (show A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 from r.even 0 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc2 : A 2 3=5 ∨ A 2 3=14 := n_two (A 2 3) (L 2 2) (L 2 3)
    (r.bounds 2 (by decide) 3).1 (r.bounds 2 (by decide) 2).2.1 (r.bounds 2 (by decide) 3).2.1
    (show L 2 2=(A 2 3+L 2 3)/10 from r.low 2 (by decide) 2 (by decide) (by decide)) (by simpa only [v2,v3,hv2] using (show A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 from r.even 2 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc4 : A 4 3=3 ∨ A 4 3=12 := n_four (A 4 3) (L 4 2) (L 4 3)
    (r.bounds 4 (by decide) 3).1 (r.bounds 4 (by decide) 2).2.1 (r.bounds 4 (by decide) 3).2.1
    (show L 4 2=(A 4 3+L 4 3)/10 from r.low 4 (by decide) 2 (by decide) (by decide)) (by simpa only [v4,v5,hv4] using (show A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 from r.even 4 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc1 := n_one (A 1 3) (L 1 3) (A 2 3)
    (r.bounds 1 (by decide) 3).1 (r.bounds 1 (by decide) 3).2.1 nc2
    (by simpa only [k1] using (show L 1 2=(A 1 3+L 1 3)/10 from r.low 1 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [hv1,Nat.add_zero] using (show A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 from r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)))
  have nc3 := n_three (A 3 3) (L 3 3) (A 4 3)
    (r.bounds 3 (by decide) 3).1 (r.bounds 3 (by decide) 3).2.1 nc4
    (by simpa only [k3] using (show L 3 2=(A 3 3+L 3 3)/10 from r.low 3 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [hv3] using (show A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 from r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)))
  have nmid : A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3 := by
    rcases nc3 with hn | ⟨n3,j3,n4⟩
    · exact hn
    · rcases nc2 with n2 | n2
      · have hn2 : H 2 3=0 := high_zero 5 (H 2 2) (H 2 3) (by decide) (r.bounds 2 (by decide) 2).2.2
          (by simpa only [n2] using (show H 2 3=(A 2 3+H 2 2)/10 from r.high 2 (by decide) 3 (by decide) (by decide)))
        obtain ⟨j2,p2,r2⟩ := five_to_fifteen (A 2 4) (L 2 4) (L 2 3)
          (r.bounds 2 (by decide) 4).1 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 3).2.1
          (show L 2 3=(A 2 4+L 2 4)/10 from r.low 2 (by decide) 3 (by decide) (by decide)) (by simpa only [n2,n3,hn2,Nat.add_zero] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
        have pu : A 3 4≤9 := nine_one_upper (A 2 5) (H 2 4) (A 3 4)
          (by simpa only [p2,r2] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
        obtain ⟨p3,r3⟩ := low_one_ceiling (A 3 4) (L 3 4) pu (r.bounds 3 (by decide) 4).2.1
          (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm)
        have hn3 : H 3 3=1 := high_one 15 (H 3 2) (H 3 3) (by decide) (by decide) (r.bounds 3 (by decide) 2).2.2
          (by simpa only [n3] using (show H 3 3=(A 3 3+H 3 2)/10 from r.high 3 (by decide) 3 (by decide) (by decide)))
        have p4 : A 4 4=0 := by simpa only [p3,r3,hn3] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
        have j4 : L 4 3=0 := high_zero 0 (L 4 4) (L 4 3) (by decide) (r.bounds 4 (by decide) 4).2.1
          (by simpa only [p4] using (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide)))
        have hn4 : H 4 3=1 := high_one 12 (H 4 2) (H 4 3) (by decide) (by decide) (r.bounds 4 (by decide) 2).2.2
          (by simpa only [n4] using (show H 4 3=(A 4 3+H 4 2)/10 from r.high 4 (by decide) 3 (by decide) (by decide)))
        have n5 : A 5 3=3 := by simpa only [n4,j4,p4,hn4] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
        exact False.elim (low_one_not_three (L 5 3) (r.bounds 5 (by decide) 3).2.1
          (by simpa only [k5,n5] using (show L 5 2=(A 5 3+L 5 3)/10 from r.low 5 (by decide) 2 (by decide) (by decide)).symm))
      · have hu : 15≤14 := fourteen_upper (L 2 3) (A 2 4) (H 2 3) 15 (r.bounds 2 (by decide) 3).2.1
          (by simpa only [n2,n3] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
        exact False.elim ((by decide : ¬15≤14) hu)
  rcases nmid with ⟨n3,j3,n4⟩
  have hn0 : H 0 3=(A 0 3+1)/10 := by simpa only [hv0] using (show H 0 3=(A 0 3+H 0 2)/10 from r.high 0 (by decide) 3 (by decide) (by decide))
  have nhead : A 1 3=7 ∧ L 1 3=0 ∧ A 2 3=14 := by
    rcases nc1 with ⟨n1,j1,n2⟩ | hn
    · have hn2 : H 2 3=0 :=
        high_zero 5 (H 2 2) (H 2 3) (by decide) (r.bounds 2 (by decide) 2).2.2
          (by simpa only [n2] using (show H 2 3=(A 2 3+H 2 2)/10 from r.high 2 (by decide) 3 (by decide) (by decide)))
      have pc2 := p_two_small (A 2 4) (L 2 3) (L 2 4)
        (r.bounds 2 (by decide) 4).1 (r.bounds 2 (by decide) 3).2.1 (r.bounds 2 (by decide) 4).2.1
        (show L 2 3=(A 2 4+L 2 4)/10 from r.low 2 (by decide) 3 (by decide) (by decide)) (by simpa only [n2,n3,hn2] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
      have hn1 : H 1 3=0 := high_zero 2 (H 1 2) (H 1 3) (by decide) (r.bounds 1 (by decide) 2).2.2
        (by simpa only [n1] using (show H 1 3=(A 1 3+H 1 2)/10 from r.high 1 (by decide) 3 (by decide) (by decide)))
      have pl : 13≤A 1 4 := p_one_high (A 1 4) (L 1 4) (A 2 4)
        (r.bounds 1 (by decide) 4).1 (r.bounds 1 (by decide) 4).2.1 pc2
        (by simpa only [j1] using (show L 1 3=(A 1 4+L 1 4)/10 from r.low 1 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn1,Nat.add_zero] using (show A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 from r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)))
      have pc0 := n_zero_to_two (A 0 3) (L 0 3) (A 0 4) (L 0 4)
        nc0 (r.bounds 0 (by decide) 3).2.1 (r.bounds 0 (by decide) 4).1 (r.bounds 0 (by decide) 4).2.1
        (show L 0 3=(A 0 4+L 0 4)/10 from r.low 0 (by decide) 3 (by decide) (by decide)) (by simpa only [n1,hn0] using (show A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 from r.even 0 (by decide) (by decide) 3 (by decide) (by decide)))
      have pu := p_zero_upper (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4)
        pc0 (r.bounds 0 (by decide) 4).2.1 (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
      exact False.elim ((by decide : ¬13≤10) (Nat.le_trans pl pu))
    · exact hn
  rcases nhead with ⟨n1,j1,n2⟩
  have pc0 := n_zero_to_seven (A 0 3) (L 0 3) (A 0 4) (L 0 4)
    nc0 (r.bounds 0 (by decide) 3).2.1 (r.bounds 0 (by decide) 4).1 (r.bounds 0 (by decide) 4).2.1
    (show L 0 3=(A 0 4+L 0 4)/10 from r.low 0 (by decide) 3 (by decide) (by decide)) (by simpa only [n1,hn0] using (show A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 from r.even 0 (by decide) (by decide) 3 (by decide) (by decide)))
  have hn1 : H 1 3=0 :=
    high_zero 7 (H 1 2) (H 1 3) (by decide) (r.bounds 1 (by decide) 2).2.2
      (by simpa only [n1] using (show H 1 3=(A 1 3+H 1 2)/10 from r.high 1 (by decide) 3 (by decide) (by decide)))
  have hn2 : H 2 3=1 :=
    high_one 14 (H 2 2) (H 2 3) (by decide) (by decide) (r.bounds 2 (by decide) 2).2.2
      (by simpa only [n2] using (show H 2 3=(A 2 3+H 2 2)/10 from r.high 2 (by decide) 3 (by decide) (by decide)))
  have pc2 := p_two_large (A 2 4) (L 2 3) (L 2 4)
    (r.bounds 2 (by decide) 4).1 (r.bounds 2 (by decide) 3).2.1 (r.bounds 2 (by decide) 4).2.1
    (show L 2 3=(A 2 4+L 2 4)/10 from r.low 2 (by decide) 3 (by decide) (by decide)) (by simpa only [n2,n3,hn2] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
  have pc1 := p_one_low (A 1 4) (L 1 4) (A 2 4)
    (r.bounds 1 (by decide) 4).1 (r.bounds 1 (by decide) 4).2.1 pc2
    (by simpa only [j1] using (show L 1 3=(A 1 4+L 1 4)/10 from r.low 1 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn1,Nat.add_zero] using (show A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 from r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)))
  have pl := p_zero_lower (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4)
    pc0 (r.bounds 0 (by decide) 4).2.1 (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have pmid : A 1 4=7 ∧ L 1 4=1 ∧ A 2 4=15 := by
    rcases pc1 with ⟨hp,_,_⟩ | hp
    · rw [hp] at pl
      exact False.elim ((by decide : ¬4≤3) pl)
    · exact hp
  rcases pmid with ⟨p1,r1,p2⟩
  have j2 : L 2 3=1 := fifteen_low (L 2 3) (L 2 4)
    (r.bounds 2 (by decide) 4).2.1
    (by simpa only [p2] using (show L 2 3=(A 2 4+L 2 4)/10 from r.low 2 (by decide) 3 (by decide) (by decide)))
  have qc0 := q_zero_cases (A 0 4) (L 0 4) (H 0 3) (A 0 5) (L 0 5)
    pc0 (r.bounds 0 (by decide) 4).2.1 (r.bounds 0 (by decide) 3).2.2 (r.bounds 0 (by decide) 5).1 (r.bounds 0 (by decide) 5).2.1
    (show L 0 4=(A 0 5+L 0 5)/10 from r.low 0 (by decide) 4 (by decide) (by decide)) (by simpa only [p1,(show H 0 4=(A 0 4+H 0 3)/10 from r.high 0 (by decide) 4 (by decide) (by decide))] using (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide)))
  exact ⟨n1,n2,n3,n4,j1,j2,j3,pc0,p1,r1,p2,qc0⟩

/-- The twelve observed values and source inlets are incompatible with
one shared inward stencil. Every depth is the same physical coordinate
through the window; no hidden periodicity or chosen witness is assumed. -/
theorem stencil_excluded (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) (inlets : Inlets L) : False := by
  rcases first_layer A L H r values inlets with
    ⟨⟨_,_,_,_,_,_,_,h7,_,_,_⟩,
      ⟨_,_,_,_,_,v5,v6,v7,_,_,_⟩,_,_,k5,k7,_,_,n8⟩
  rcases head_depths A L H r values inlets with
    ⟨_,_,n3,n4,_,_,j3,_,p1,r1,p2,qc0⟩
  have hn3 : H 3 3=1 :=
    high_one 11 (H 3 2) (H 3 3) (by decide) (by decide) (r.bounds 3 (by decide) 2).2.2
      (by simpa only [n3] using (show H 3 3=(A 3 3+H 3 2)/10 from r.high 3 (by decide) 3 (by decide) (by decide)))
  have hn4 : H 4 3=0 :=
    high_zero 3 (H 4 2) (H 4 3) (by decide) (r.bounds 4 (by decide) 2).2.2
      (by simpa only [n4] using (show H 4 3=(A 4 3+H 4 2)/10 from r.high 4 (by decide) 3 (by decide) (by decide)))
  have hv5 : H 5 2=0 :=
    high_zero 3 (H 5 1) (H 5 2) (by decide) (r.bounds 5 (by decide) 1).2.2
      (by simpa only [v5] using (show H 5 2=(A 5 2+H 5 1)/10 from r.high 5 (by decide) 2 (by decide) (by decide)))
  have hv6 : H 6 2=0 :=
    high_zero 7 (H 6 1) (H 6 2) (by decide) (r.bounds 6 (by decide) 1).2.2
      (by simpa only [v6] using (show H 6 2=(A 6 2+H 6 1)/10 from r.high 6 (by decide) 2 (by decide) (by decide)))
  have hp1 : H 1 4=0 :=
    high_zero 7 (H 1 3) (H 1 4) (by decide) (r.bounds 1 (by decide) 3).2.2
      (by simpa only [p1] using (show H 1 4=(A 1 4+H 1 3)/10 from r.high 1 (by decide) 4 (by decide) (by decide)))
  have hp2 : H 2 4=1 :=
    high_one 15 (H 2 3) (H 2 4) (by decide) (by decide) (r.bounds 2 (by decide) 3).2.2
      (by simpa only [p2] using (show H 2 4=(A 2 4+H 2 3)/10 from r.high 2 (by decide) 4 (by decide) (by decide)))
  have p3u : A 3 4≤9 := low_zero_upper (A 3 4) (L 3 4)
    (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm)
  have p3l : 5≤A 3 4 := fifteen_lower (L 2 4) (A 2 5) (H 2 4) (A 3 4)
    (r.bounds 2 (by decide) 4).2.1 (by simpa only [p2] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
  have p3low : 7≤A 3 4 := p_three_lower (A 3 4) (L 3 4) (A 4 4)
    (L 4 3) (A 5 3) (L 4 4) (L 5 3)
    p3l p3u (r.bounds 3 (by decide) 4).2.1 (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1 (r.bounds 5 (by decide) 3).2.1
    (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn3] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
    (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide)) (by simpa only [n4,hn4,Nat.add_zero] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
    (by simpa only [k5] using (show L 5 2=(A 5 3+L 5 3)/10 from r.low 5 (by decide) 2 (by decide) (by decide)).symm)
  have q1u := q_zero_upper (A 0 5) (L 0 5) (A 0 6) (H 0 5) (A 1 5)
    qc0 (r.bounds 0 (by decide) 5).2.1 (show A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 from r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
  have qm := middle_q (A 1 5) (L 1 5) (A 2 5) (L 2 4) (L 2 5) (A 3 4)
    q1u (r.bounds 1 (by decide) 5).2.1 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 5).2.1 p3low p3u
    (by simpa only [r1] using (show L 1 4=(A 1 5+L 1 5)/10 from r.low 1 (by decide) 4 (by decide) (by decide)).symm) (by simpa only [hp1,Nat.add_zero] using (show A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 from r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)))
    (show L 2 4=(A 2 5+L 2 5)/10 from r.low 2 (by decide) 4 (by decide) (by decide)) (by simpa only [p2,hp2] using (show A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 from r.even 2 (by decide) (by decide) 4 (by decide) (by decide)))
  have n5u := n_five_upper (A 3 4) (L 3 4) (A 4 4) (L 4 3) (A 5 3) (L 4 4)
    p3low p3u (r.bounds 3 (by decide) 4).2.1 (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1
    (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn3] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
    (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide)) (by simpa only [n4,hn4,Nat.add_zero] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
  have n6u := n_six_upper (A 5 3) (L 5 3) (A 6 3)
    n5u (r.bounds 5 (by decide) 3).2.1 (by simpa only [k5] using (show L 5 2=(A 5 3+L 5 3)/10 from r.low 5 (by decide) 2 (by decide) (by decide)).symm)
    (by simpa only [hv5,Nat.add_zero] using (show A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 from r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)))
  have nc6 := n_six_selected (A 6 3) (L 6 3) (L 6 2) (A 7 2)
    n6u (r.bounds 6 (by decide) 3).2.1 (r.bounds 6 (by decide) 2).2.1 v7 (show L 6 2=(A 6 3+L 6 3)/10 from r.low 6 (by decide) 2 (by decide) (by decide))
    (by simpa only [v6,hv6,Nat.add_zero] using (show A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 from r.even 6 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc6values : A 6 3=2 ∨ A 6 3=7 := by
    rcases nc6 with hs | hs
    · exact Or.inl hs.1
    · exact Or.inr hs.1
  have nc5 := n_five (A 5 3) (L 5 3) (A 6 3)
    (r.bounds 5 (by decide) 3).1 (r.bounds 5 (by decide) 3).2.1 nc6values
    (by simpa only [k5] using (show L 5 2=(A 5 3+L 5 3)/10 from r.low 5 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [hv5,Nat.add_zero] using (show A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 from r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)))
  have branch := match_tail (A 5 3) (L 5 3) (A 6 3) (L 6 2) (A 7 2) nc5 nc6
  rcases branch with ⟨n5,j5,n6,v7a⟩ | ⟨n5,j5,n6,v7b⟩
  · obtain ⟨p3,r3,p4,j4⟩ := tail_eleven (A 3 4) (L 3 4) (A 4 4) (L 4 3) (L 4 4)
      p3low p3u (r.bounds 3 (by decide) 4).2.1 (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1
      (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn3] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
      (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide)) (by simpa only [n4,n5,hn4,Nat.add_zero] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
    have hv7 : H 7 2=0 := by simpa only [v7a,h7] using (show H 7 2=(A 7 2+H 7 1)/10 from r.high 7 (by decide) 2 (by decide) (by decide))
    obtain ⟨n7,j7⟩ := v_nine (A 7 3) (L 7 3) (r.bounds 7 (by decide) 3).1 (r.bounds 7 (by decide) 3).2.1
      (by simpa only [k7] using (show L 7 2=(A 7 3+L 7 3)/10 from r.low 7 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [n8,hv7,Nat.add_zero] using (show A 8 3=(A 7 3+L 7 3)%10+(A 7 3+H 7 2)%10 from r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)))
    have hn5 : H 5 3=1 :=
      high_one 11 (H 5 2) (H 5 3) (by decide) (by decide) (r.bounds 5 (by decide) 2).2.2
        (by simpa only [n5] using (show H 5 3=(A 5 3+H 5 2)/10 from r.high 5 (by decide) 3 (by decide) (by decide)))
    have hn6 : H 6 3=0 :=
      high_zero 2 (H 6 2) (H 6 3) (by decide) (r.bounds 6 (by decide) 2).2.2
        (by simpa only [n6] using (show H 6 3=(A 6 3+H 6 2)/10 from r.high 6 (by decide) 3 (by decide) (by decide)))
    have pc6 := p_six_a (A 6 4) (L 6 3) (L 6 4)
      (r.bounds 6 (by decide) 4).1 (r.bounds 6 (by decide) 3).2.1 (r.bounds 6 (by decide) 4).2.1
      (show L 6 3=(A 6 4+L 6 4)/10 from r.low 6 (by decide) 3 (by decide) (by decide)) (by simpa only [n6,n7,hn6] using (show A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 from r.even 6 (by decide) (by decide) 3 (by decide) (by decide)))
    have pc5 := p_five_a (A 5 4) (L 5 4) (A 6 4)
      (r.bounds 5 (by decide) 4).1 (r.bounds 5 (by decide) 4).2.1 pc6
      (by simpa only [j5] using (show L 5 3=(A 5 4+L 5 4)/10 from r.low 5 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn5] using (show A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 from r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)))
    have p5l := seventeen_lower (L 4 4) (A 4 5) (H 4 4) (A 5 4)
      (r.bounds 4 (by decide) 4).2.1 (by simpa only [p4] using (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)))
    have pnext : A 5 4=8 ∧ L 5 4=0 ∧ A 6 4=17 := by
      rcases pc5 with ⟨hp,_,_⟩ | hp
      · rw [hp] at p5l
        exact False.elim ((by decide : ¬7≤3) p5l)
      · exact hp
    rcases pnext with ⟨p5,r5,p6⟩
    have hp4 : H 4 4=1 :=
      high_one 17 (H 4 3) (H 4 4) (by decide) (by decide) (r.bounds 4 (by decide) 3).2.2
        (by simpa only [p4] using (show H 4 4=(A 4 4+H 4 3)/10 from r.high 4 (by decide) 4 (by decide) (by decide)))
    have hp3 : H 3 4=0 :=
      high_zero 8 (H 3 3) (H 3 4) (by decide) (r.bounds 3 (by decide) 3).2.2
        (by simpa only [p3] using (show H 3 4=(A 3 4+H 3 3)/10 from r.high 3 (by decide) 4 (by decide) (by decide)))
    have qc4 := q_four_a (A 4 5) (L 4 4) (L 4 5)
      (r.bounds 4 (by decide) 5).1 (r.bounds 4 (by decide) 4).2.1 (r.bounds 4 (by decide) 5).2.1
      (show L 4 4=(A 4 5+L 4 5)/10 from r.low 4 (by decide) 4 (by decide) (by decide)) (by simpa only [p4,p5,hp4] using (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)))
    have qc3 := q_three_a (A 3 5) (L 3 5) (A 4 5)
      (r.bounds 3 (by decide) 5).1 (r.bounds 3 (by decide) 5).2.1 qc4
      (by simpa only [r3] using (show L 3 4=(A 3 5+L 3 5)/10 from r.low 3 (by decide) 4 (by decide) (by decide)).symm) (by simpa only [hp3,Nat.add_zero] using (show A 4 5=(A 3 5+L 3 5)%10+(A 3 5+H 3 4)%10 from r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)))
    have q2 : A 2 5=2 := six_plus_eight (A 2 5)
      (by simpa only [p3] using qm.2.2.2)
    have q3l := two_lower (L 2 5) (A 2 6) (H 2 5) (A 3 5)
      (r.bounds 2 (by decide) 5).2.1 (by simpa only [q2] using (show A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 from r.even 2 (by decide) (by decide) 5 (by decide) (by decide)))
    have qnext : A 3 5=4 ∧ L 3 5=1 ∧ A 4 5=9 := by
      rcases qc3 with ⟨hq,_,_⟩ | hq
      · rw [hq] at q3l
        exact False.elim ((by decide : ¬2≤0) q3l)
      · exact hq
    rcases qnext with ⟨q3,s3,q4⟩
    have hq2 : H 2 5=0 :=
      high_zero 2 (H 2 4) (H 2 5) (by decide) (r.bounds 2 (by decide) 4).2.2
        (by simpa only [q2] using (show H 2 5=(A 2 5+H 2 4)/10 from r.high 2 (by decide) 5 (by decide) (by decide)))
    have tc2 := t_two_a (A 2 6) (L 2 5) (L 2 6)
      (r.bounds 2 (by decide) 6).1 (r.bounds 2 (by decide) 5).2.1 (r.bounds 2 (by decide) 6).2.1
      (show L 2 5=(A 2 6+L 2 6)/10 from r.low 2 (by decide) 5 (by decide) (by decide)) (by simpa only [q2,q3,hq2] using (show A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 from r.even 2 (by decide) (by decide) 5 (by decide) (by decide)))
    obtain ⟨q1,s1⟩ := q_one_a (A 1 5) (L 1 5) (r.bounds 1 (by decide) 5).1 (r.bounds 1 (by decide) 5).2.1
      (by simpa only [r1] using (show L 1 4=(A 1 5+L 1 5)/10 from r.low 1 (by decide) 4 (by decide) (by decide)).symm) (by simpa only [q2,hp1,Nat.add_zero] using (show A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 from r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)))
    have hq1 : H 1 5=1 :=
      high_one 11 (H 1 4) (H 1 5) (by decide) (by decide) (r.bounds 1 (by decide) 4).2.2
        (by simpa only [q1] using (show H 1 5=(A 1 5+H 1 4)/10 from r.high 1 (by decide) 5 (by decide) (by decide)))
    have tc1 := t_one_a (A 1 6) (L 1 6) (A 2 6)
      (r.bounds 1 (by decide) 6).1 (r.bounds 1 (by decide) 6).2.1 tc2
      (by simpa only [s1] using (show L 1 5=(A 1 6+L 1 6)/10 from r.low 1 (by decide) 5 (by decide) (by decide)).symm) (by simpa only [hq1] using (show A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10 from r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)))
    have hq0 : H 0 5=A 0 5/10 := (show H 0 5=(A 0 5+H 0 4)/10 from r.high 0 (by decide) 5 (by decide) (by decide)).trans
      (pair_high (A 0 5) (H 0 4) qc0 (r.bounds 0 (by decide) 4).2.2)
    have tc0 := depth_zero (A 0 5) (L 0 5) (A 0 6) (L 0 6)
      qc0 (r.bounds 0 (by decide) 5).2.1 (r.bounds 0 (by decide) 6).1 (r.bounds 0 (by decide) 6).2.1
      (show L 0 5=(A 0 6+L 0 6)/10 from r.low 0 (by decide) 5 (by decide) (by decide)) (by simpa only [q1,hq0] using (show A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 from r.even 0 (by decide) (by decide) 5 (by decide) (by decide)))
    have tl := depth_one_lower (A 0 6) (L 0 6) (A 0 7) (H 0 6) (A 1 6)
      tc0 (r.bounds 0 (by decide) 6).2.1 (show A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10 from r.even 0 (by decide) (by decide) 6 (by decide) (by decide))
    rcases tc1 with ⟨ht,_,_⟩ | ⟨ht,_,_⟩
    · rw [ht] at tl
      exact (by decide : ¬8≤0) tl
    · rw [ht] at tl
      exact (by decide : ¬8≤5) tl
  · obtain ⟨p3,r3,p4,j4,r4⟩ := tail_thirteen (A 3 4) (L 3 4) (A 4 4) (L 4 3) (L 4 4)
      p3low p3u (r.bounds 3 (by decide) 4).2.1 (r.bounds 4 (by decide) 3).2.1 (r.bounds 4 (by decide) 4).2.1
      (by simpa only [j3] using (show L 3 3=(A 3 4+L 3 4)/10 from r.low 3 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn3] using (show A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 from r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)))
      (show L 4 3=(A 4 4+L 4 4)/10 from r.low 4 (by decide) 3 (by decide) (by decide)) (by simpa only [n4,n5,hn4,Nat.add_zero] using (show A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 from r.even 4 (by decide) (by decide) 3 (by decide) (by decide)))
    have hv7 : H 7 2=1 :=
      high_one 14 (H 7 1) (H 7 2) (by decide) (by decide) (r.bounds 7 (by decide) 1).2.2
        (by simpa only [v7b] using (show H 7 2=(A 7 2+H 7 1)/10 from r.high 7 (by decide) 2 (by decide) (by decide)))
    obtain ⟨n7,j7⟩ := v_three (A 7 3) (L 7 3) (r.bounds 7 (by decide) 3).1 (r.bounds 7 (by decide) 3).2.1
      (by simpa only [k7] using (show L 7 2=(A 7 3+L 7 3)/10 from r.low 7 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [n8,hv7] using (show A 8 3=(A 7 3+L 7 3)%10+(A 7 3+H 7 2)%10 from r.odd 7 (by decide) (by decide) 3 (by decide) (by decide)))
    have hn5 : H 5 3=1 :=
      high_one 13 (H 5 2) (H 5 3) (by decide) (by decide) (r.bounds 5 (by decide) 2).2.2
        (by simpa only [n5] using (show H 5 3=(A 5 3+H 5 2)/10 from r.high 5 (by decide) 3 (by decide) (by decide)))
    have hn6 : H 6 3=0 :=
      high_zero 7 (H 6 2) (H 6 3) (by decide) (r.bounds 6 (by decide) 2).2.2
        (by simpa only [n6] using (show H 6 3=(A 6 3+H 6 2)/10 from r.high 6 (by decide) 3 (by decide) (by decide)))
    have pc6 := p_six_b (A 6 4) (L 6 3) (L 6 4)
      (r.bounds 6 (by decide) 4).1 (r.bounds 6 (by decide) 3).2.1 (r.bounds 6 (by decide) 4).2.1
      (show L 6 3=(A 6 4+L 6 4)/10 from r.low 6 (by decide) 3 (by decide) (by decide)) (by simpa only [n6,n7,hn6] using (show A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 from r.even 6 (by decide) (by decide) 3 (by decide) (by decide)))
    have pc5 := p_five_b (A 5 4) (L 5 4) (A 6 4)
      (r.bounds 5 (by decide) 4).1 (r.bounds 5 (by decide) 4).2.1 pc6
      (by simpa only [j5] using (show L 5 3=(A 5 4+L 5 4)/10 from r.low 5 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [hn5] using (show A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 from r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)))
    have pu : A 5 4≤9 := nine_one_upper (A 4 5) (H 4 4) (A 5 4)
      (by simpa only [p4,r4] using (show A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 from r.even 4 (by decide) (by decide) 4 (by decide) (by decide)))
    rcases pc5 with hp | hp
    · rw [hp] at pu
      exact (by decide : ¬10≤9) pu
    · rw [hp] at pu
      exact (by decide : ¬15≤9) pu

private theorem complemented_column (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (18-p+(1-c))%10=9-(p+c)%10 ∧
    (18-p+(1-c))/10=1-(p+c)/10 := by
  have hs := P196.PaperCarryCentralizer.complement_column
    (b:=10) (p:=p) (c:=c) (by decide) hp hc
  exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩

private theorem complemented_update (p l n h q : Nat)
    (hp : p≤18) (hl : l≤1) (hn : n≤18) (hh : h≤1)
    (he : q=(p+l)%10+(n+h)%10) :
    18-q=(18-p+(1-l))%10+(18-n+(1-h))%10 := by
  rw [(complemented_column p l hp hl).1,
    (complemented_column n h hn hh).1,he]
  have hx := Nat.mod_lt (p+l) (show 0<10 by decide)
  have hy := Nat.mod_lt (n+h) (show 0<10 by decide)
  omega

/-- Existing scalar carry complement transports this restricted SAME-array
stencil. No bound on the eleventh target coefficient or inlet is requested. -/
theorem complement_rules (A L H : Nat → Nat → Nat) (r : Rules A L H) :
    Rules (fun i d => 18-A i d) (fun i d => 1-L i d)
      (fun i d => 1-H i d) := by
  constructor
  · intro i _hi d
    exact ⟨Nat.sub_le 18 (A i d),Nat.sub_le 1 (L i d),Nat.sub_le 1 (H i d)⟩
  · intro i hi d hd hd3
    have hb := r.bounds i hi (d+1)
    change 1-L i d=(18-A i (d+1)+(1-L i (d+1)))/10
    rw [(complemented_column _ _ hb.1 hb.2.1).2,r.low i hi d hd hd3]
  · intro i hi d hd hd4
    have ha := (r.bounds i hi d).1
    have hh := (r.bounds i hi (d-1)).2.2
    change 1-H i d=(18-A i d+(1-H i (d-1)))/10
    rw [(complemented_column _ _ ha hh).2,r.high i hi d hd hd4]
  · intro i hi he d hd hd4
    have hb := r.bounds i hi d
    have hn := (r.bounds i hi (d+1)).1
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hn hb.2.2
      (r.even i hi he d hd hd4)
  · intro i hi he d hd hd4
    have hi10 : i≤10 := Nat.le_trans hi (by decide)
    have hb := r.bounds i hi10 d
    have hh := (r.bounds i hi10 (d-1)).2.2
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hb.1 hh
      (r.odd i hi he d hd hd4)

/-- Fixed clock rotation changes only the local coefficient and port
readouts. Absolute even/odd update parity is unchanged. -/
theorem normalized_rules (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (rotation : Nat) :
    Rules (fun i d => normalizeCoefficient rotation (A i d))
      (fun i d => normalizeInlet rotation (L i d))
      (fun i d => normalizeInlet rotation (H i d)) := by
  by_cases hr : rotation%2=0
  · have ha : (fun i d => normalizeCoefficient rotation (A i d))=A := by
      funext i d
      simp only [normalizeCoefficient,if_pos hr]
    have hl : (fun i d => normalizeInlet rotation (L i d))=L := by
      funext i d
      simp only [normalizeInlet,if_pos hr]
    have hh : (fun i d => normalizeInlet rotation (H i d))=H := by
      funext i d
      simp only [normalizeInlet,if_pos hr]
    rw [ha,hl,hh]
    exact r
  · have ha : (fun i d => normalizeCoefficient rotation (A i d))=
        (fun i d => 18-A i d) := by
      funext i d
      simp only [normalizeCoefficient,if_neg hr]
    have hl : (fun i d => normalizeInlet rotation (L i d))=
        (fun i d => 1-L i d) := by
      funext i d
      simp only [normalizeInlet,if_neg hr]
    have hh : (fun i d => normalizeInlet rotation (H i d))=
        (fun i d => 1-H i d) := by
      funext i d
      simp only [normalizeInlet,if_neg hr]
    rw [ha,hl,hh]
    exact complement_rules A L H r

/-- All five rules are direct applications of the accepted physical API.
The origin margin is seven, and every carry/bound is read at a source row. -/
theorem fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd hd3
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs

/-- Finite physical exclusion. All carry bounds are at source rows0..10. -/
theorem no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=17)
    (hz1 : Fields.column E (t+1) (c-1)=12)
    (hz2 : Fields.column E (t+2) (c-1)=5)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=7)
    (hz8 : Fields.column E (t+8) (c-1)=15)
    (hz9 : Fields.column E (t+9) (c-1)=5)
    (hz10 : Fields.column E (t+10) (c-1)=11)
    (hz11 : Fields.column E (t+11) (c-1)=2)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0)
    (hlow7 : Fields.inlet E (t+7) (c-1)=1)
    (hlow8 : Fields.inlet E (t+8) (c-1)=0)
    (hlow9 : Fields.inlet E (t+9) (c-1)=1)
    (hlow10 : Fields.inlet E (t+10) (c-1)=0) : False := by
  exact stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9,hz10,hz11⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8,hlow9,hlow10⟩

/-- The same finite statement for the original First228 stream. -/
theorem first228_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=17)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=12)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=5)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=7)
    (hz8 : SpatialFourRigidity.column Q (t+8) (c-1)=15)
    (hz9 : SpatialFourRigidity.column Q (t+9) (c-1)=5)
    (hz10 : SpatialFourRigidity.column Q (t+10) (c-1)=11)
    (hz11 : SpatialFourRigidity.column Q (t+11) (c-1)=2)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=1)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=1)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0)
    (hlow9 : Fields.inlet (edge228 Q) (t+9) (c-1)=1)
    (hlow10 : Fields.inlet (edge228 Q) (t+10) (c-1)=0) : False := by
  exact no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

/-- A fixed rotation complements only this shared finite stencil. -/
theorem fields_normalized_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=12)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=5)
    (hz3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=9)
    (hz4 : normalizeCoefficient rotation (Fields.column E (t+4) (c-1))=0)
    (hz5 : normalizeCoefficient rotation (Fields.column E (t+5) (c-1))=0)
    (hz6 : normalizeCoefficient rotation (Fields.column E (t+6) (c-1))=0)
    (hz7 : normalizeCoefficient rotation (Fields.column E (t+7) (c-1))=7)
    (hz8 : normalizeCoefficient rotation (Fields.column E (t+8) (c-1))=15)
    (hz9 : normalizeCoefficient rotation (Fields.column E (t+9) (c-1))=5)
    (hz10 : normalizeCoefficient rotation (Fields.column E (t+10) (c-1))=11)
    (hz11 : normalizeCoefficient rotation (Fields.column E (t+11) (c-1))=2)
    (hlow0 : normalizeInlet rotation (Fields.inlet E t (c-1))=1)
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=1)
    (hlow3 : normalizeInlet rotation (Fields.inlet E (t+3) (c-1))=1)
    (hlow4 : normalizeInlet rotation (Fields.inlet E (t+4) (c-1))=0)
    (hlow5 : normalizeInlet rotation (Fields.inlet E (t+5) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=0)
    (hlow7 : normalizeInlet rotation (Fields.inlet E (t+7) (c-1))=1)
    (hlow8 : normalizeInlet rotation (Fields.inlet E (t+8) (c-1))=0)
    (hlow9 : normalizeInlet rotation (Fields.inlet E (t+9) (c-1))=1)
    (hlow10 : normalizeInlet rotation (Fields.inlet E (t+10) (c-1))=0) : False := by
  have rr := normalized_rules
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_rules E h t c ht hc heven ho) rotation
  exact stencil_excluded _ _ _ rr
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9,hz10,hz11⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8,hlow9,hlow10⟩

/-- Genuine First228 specialization of the normalized finite exclusion. -/
theorem first228_normalized_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=12)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=5)
    (hz3 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1))=9)
    (hz4 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1))=0)
    (hz5 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+5) (c-1))=0)
    (hz6 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+6) (c-1))=0)
    (hz7 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+7) (c-1))=7)
    (hz8 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+8) (c-1))=15)
    (hz9 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+9) (c-1))=5)
    (hz10 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+10) (c-1))=11)
    (hz11 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+11) (c-1))=2)
    (hlow0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1))=1)
    (hlow1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=1)
    (hlow3 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+3) (c-1))=1)
    (hlow4 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+4) (c-1))=0)
    (hlow5 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+5) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+6) (c-1))=0)
    (hlow7 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+7) (c-1))=1)
    (hlow8 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+8) (c-1))=0)
    (hlow9 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+9) (c-1))=1)
    (hlow10 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+10) (c-1))=0) : False := by
  exact fields_normalized_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) rotation t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

#print axioms stencil_excluded
#print axioms complement_rules
#print axioms normalized_rules
#print axioms fields_rules
#print axioms no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms first228_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms fields_normalized_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms first228_normalized_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five_eleven_two
end UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn
