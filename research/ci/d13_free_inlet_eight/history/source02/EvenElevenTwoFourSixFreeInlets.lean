import P196.UniformSixRelaxationProbe.EvenEightSharedDepth

/-! An eight-row SAME-field exclusion with every observed inlet free.
The new first-inlet-one branch retains three actual inward columns.
The first-inlet-zero branch calls the accepted EvenEightSharedDepth theorem.
Only source rows 0 through 6 are bounded; the last observed row may be T.
No hidden trajectory is periodized or chosen from independent windows. -/
namespace UniformSixRelaxationProbe.EvenElevenTwoFourSixFreeInlets
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private structure ScalarRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤6 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem small_high (a r : Nat) (_ha : a≤8) (_hr : r≤1) :
    (a+r)/10=0 := by omega

private theorem large_high (a r : Nat) (_ha : 10≤a) (_hb : a≤18)
    (_hr : r≤1) : (a+r)/10=1 := by omega

private theorem low_sum (v k : Nat) (_hq : (v+k)/10=0) :
    (v+k)%10+v%10=2*v+k := by
  have hs : v+k<10 := by omega
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv]
  omega

private theorem odd_two_ports (l r : Nat) (_hl : l≤1) (_hr : r≤1)
    (_he : 4=(2+l)%10+(2+r)%10) : l=0 ∧ r=0 := by
  rw [Nat.mod_eq_of_lt (by omega : 2+l<10),
    Nat.mod_eq_of_lt (by omega : 2+r<10)] at _he
  omega

private theorem odd_six_ports (l r : Nat) (_hl : l≤1) (_hr : r≤1)
    (_he : 14=(6+l)%10+(6+r)%10) : l=1 ∧ r=1 := by
  rw [Nat.mod_eq_of_lt (by omega : 6+l<10),
    Nat.mod_eq_of_lt (by omega : 6+r<10)] at _he
  omega

private theorem odd_nine_ports (l r : Nat) (_hl : l≤1) (_hr : r≤1)
    (_he : 0=(9+l)%10+(9+r)%10) : l=1 ∧ r=1 := by
  have hld := Nat.mod_add_div (9+l) 10
  have hrd := Nat.mod_add_div (9+r) 10
  omega

private theorem even_four_cases (l v k : Nat) (_hl : l≤1)
    (_hv : v≤18) (_hk : k≤1) (_hq : (v+k)/10=l)
    (_he : 6=(4+l)%10+v%10) :
    (l=0 ∧ v=2) ∨ (l=1 ∧ v=11) := by
  rw [Nat.mod_eq_of_lt (by omega : 4+l<10)] at _he
  have hd := Nat.mod_add_div v 10
  have hkd := Nat.mod_add_div (v+k) 10
  have hbit : l=0 ∨ l=1 := by omega
  rcases hbit with hbit | hbit <;> subst l <;> omega

private theorem even_fourteen_cases (l v k : Nat) (_hl : l≤1)
    (_hv : v≤18) (_hk : k≤1) (_hq : (v+k)/10=l)
    (_he : 9=(14+l)%10+(v+1)%10) :
    (l=0 ∧ v=4) ∨ (l=1 ∧ v=13) := by
  have hm : (14+l)%10=4+l := by omega
  rw [hm] at _he
  have hd := Nat.mod_add_div (v+1) 10
  have hkd := Nat.mod_add_div (v+k) 10
  have hbit : l=0 ∨ l=1 := by omega
  rcases hbit with hbit | hbit <;> subst l <;> omega

private theorem even_two_residue_upper (v k r z : Nat)
    (_hv : v=2 ∨ v=11) (_hk : k≤1)
    (_he : z=(v+k)%10+r%10) :
    z≤12 ∧ (v=11 → z≤11) := by
  have hr := Nat.mod_lt r (by decide : 0<10)
  rcases _hv with h | h
  · subst v
    rw [Nat.mod_eq_of_lt (by omega : 2+k<10)] at _he
    constructor
    · omega
    · intro hfalse
      omega
  · subst v
    have hm : (11+k)%10=1+k := by omega
    rw [hm] at _he
    constructor
    · omega
    · intro _h
      omega

private theorem middle_forced (v k z : Nat) (_hv : v≤12) (_hk : k≤1)
    (_hq : (v+k)/10=1) (_hz : z=4 ∨ z=13)
    (_he : z=(v+k)%10+v%10) : v=12 ∧ k=0 ∧ z=4 := by
  have hlow : 9≤v := by omega
  by_cases hv9 : v=9
  · subst v
    have hk1 : k=1 := by omega
    subst k
    have hm : (9+1)%10+9%10=9 := by decide
    rw [hm] at _he
    omega
  · have hhigh : 10≤v := by omega
    have hd : v/10=1 := by omega
    have hm := Nat.mod_add_div v 10
    have hkm := Nat.mod_add_div (v+k) 10
    omega

private theorem zero_even (l v k : Nat) (_hl : l≤1)
    (_hq : (v+k)/10=l) (_he : 0=l%10+v%10) : l=0 ∧ v=0 := by
  have hlmod : l%10=l := Nat.mod_eq_of_lt (by omega)
  rw [hlmod] at _he
  have hl0 : l=0 := by omega
  have hvlt : v<10 := by omega
  rw [Nat.mod_eq_of_lt hvlt] at _he
  omega

private theorem hidden_odd_zero (v k : Nat) (_hv : v≤18) (_hk : k≤1)
    (_he : 0=(v+k)%10+(v+1)%10) : v=9 ∧ k=1 := by
  have hvm := Nat.mod_add_div (v+1) 10
  have hkm := Nat.mod_add_div (v+k) 10
  omega

private theorem low_odd_two (v k : Nat) (_hk : k≤1)
    (_hq : (v+k)/10=0) (_he : 2=(v+k)%10+v%10) : v=1 ∧ k=0 := by
  rw [low_sum v k _hq] at _he
  omega

private theorem two_to_twelve (k n j : Nat) (_hk : k≤1)
    (_hn : n≤18) (_hj : j≤1) (_hq : (n+j)/10=k)
    (_he : 12=(2+k)%10+n%10) : k=1 ∧ n=9 ∧ j=1 := by
  rw [Nat.mod_eq_of_lt (by omega : 2+k<10)] at _he
  have hm := Nat.mod_add_div n 10
  have hjm := Nat.mod_add_div (n+j) 10
  have hbit : k=0 ∨ k=1 := by omega
  rcases hbit with hbit | hbit <;> subst k <;> omega

private theorem four_to_nine (k n j : Nat) (_hk : k≤1)
    (_hn : n≤18) (_hj : j≤1) (_hq : (n+j)/10=k)
    (_he : 9=(4+k)%10+n%10) : n=5 ∨ n=14 := by
  rw [Nat.mod_eq_of_lt (by omega : 4+k<10)] at _he
  have hm := Nat.mod_add_div n 10
  have hjm := Nat.mod_add_div (n+j) 10
  have hbit : k=0 ∨ k=1 := by omega
  rcases hbit with hbit | hbit <;> subst k <;> omega

private theorem odd_tail_cases (n j z : Nat) (_hj : j≤1)
    (_hq : (n+j)/10=0) (_hz : z=5 ∨ z=14)
    (_he : z=(n+j)%10+(n+1)%10) : n=2 ∨ n=6 := by
  have hs : n+j<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at _he
  have hm := Nat.mod_add_div (n+1) 10
  omega

private theorem low_odd_nine (n j : Nat) (_hj : j≤1)
    (_hq : (n+j)/10=0) (_he : 9=(n+j)%10+n%10) : n=4 ∧ j=1 := by
  rw [low_sum n j _hq] at _he
  omega

private theorem high_first_v (v k : Nat) (_hv : v≤18) (_hk : k≤1)
    (_hq : (v+k)/10=1) (_he : 2=2+(v+1)%10) : v=9 ∧ k=1 := by
  have hm := Nat.mod_add_div (v+1) 10
  have hkm := Nat.mod_add_div (v+k) 10
  omega

private theorem high_first_n (n j : Nat) (_hn : n≤18) (_hj : j≤1)
    (_hq : (n+j)/10=1) (_he : 1=(n+1)%10) : n=10 := by
  have hm := Nat.mod_add_div (n+1) 10
  have hjm := Nat.mod_add_div (n+j) 10
  omega

private theorem first_deep_cases (p e j : Nat) (_hp : p≤18)
    (_he : e≤1) (_hj : j≤1) (_hq : (p+e)/10=j)
    (_hu : 4=(10+j)%10+(p+1)%10) : p=3 ∨ p=12 := by
  have hjmod : (10+j)%10=j := by omega
  rw [hjmod] at _hu
  have hm := Nat.mod_add_div (p+1) 10
  have hem := Nat.mod_add_div (p+e) 10
  have hbit : j=0 ∨ j=1 := by omega
  rcases hbit with hbit | hbit <;> subst j <;> omega

private theorem deep_even_upper (p e r z : Nat)
    (_hp : p=3 ∨ p=12) (_he : e≤1)
    (_hu : z=(p+e)%10+r%10) : z≤13 := by
  have hr := Nat.mod_lt r (by decide : 0<10)
  rcases _hp with h | h
  · subst p
    rw [Nat.mod_eq_of_lt (by omega : 3+e<10)] at _hu
    omega
  · subst p
    have hm : (12+e)%10=2+e := by omega
    rw [hm] at _hu
    omega

private theorem deep_odd_upper (p e z : Nat) (_hp : p≤13) (_he : e≤1)
    (_hq : (p+e)/10=1) (_hu : z=(p+e)%10+p%10) : z≤9 := by
  have hm := Nat.mod_add_div p 10
  have hem := Nat.mod_add_div (p+e) 10
  by_cases hsmall : p<10
  · have hd : p/10=0 := by omega
    omega
  · have hd : p/10=1 := by omega
    omega

private theorem deep_lower (p e n : Nat) (_hp : p≤18) (_he : e≤1)
    (_hq : (p+e)/10=1) (_hn : n=2 ∨ n=6) (_hu : n=p%10) : 12≤p := by
  have hm := Nat.mod_add_div p 10
  have hem := Nat.mod_add_div (p+e) 10
  omega

private structure CommonFacts (A L H : Nat → Nat → Nat) : Prop where
  l1 : L 1 1=0
  l2 : L 2 1=0
  l3 : L 3 1=1
  l4 : L 4 1=0
  l5 : L 5 1=1
  l6 : L 6 1=0
  v1 : A 1 2=1
  k1 : L 1 2=0
  n2 : A 2 3=9
  j2 : L 2 3=1
  n3 : A 3 3=2 ∨ A 3 3=6
  hw0 : H 0 1=1
  hv1 : H 1 2=0
  hv2 : H 2 2=0

private theorem common_facts (A L H : Nat → Nat → Nat)
    (R : ScalarRules A L H)
    (values : A 0 1=11 ∧ A 1 1=2 ∧ A 2 1=4 ∧ A 3 1=6 ∧
      A 4 1=14 ∧ A 5 1=9 ∧ A 6 1=0 ∧ A 7 1=0) :
    CommonFacts A L H := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  have e1 : A 2 1=(A 1 1+L 1 1)%10+(A 1 1+H 1 0)%10 :=
    R.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
  have ports1 := odd_two_ports (L 1 1) (H 1 0)
    (R.bounds 1 (by decide) 1).2.1 (R.bounds 1 (by decide) 0).2.2
    (by simpa only [w1,w2] using e1)
  have e3 : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
    R.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
  have ports3 := odd_six_ports (L 3 1) (H 3 0)
    (R.bounds 3 (by decide) 1).2.1 (R.bounds 3 (by decide) 0).2.2
    (by simpa only [w3,w4] using e3)
  have e5 : A 6 1=(A 5 1+L 5 1)%10+(A 5 1+H 5 0)%10 :=
    R.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
  have ports5 := odd_nine_ports (L 5 1) (H 5 0)
    (R.bounds 5 (by decide) 1).2.1 (R.bounds 5 (by decide) 0).2.2
    (by simpa only [w5,w6] using e5)
  have wh0 : H 0 1=(A 0 1+H 0 0)/10 :=
    R.high 0 (by decide) 1 (by decide) (by decide)
  have hw0 : H 0 1=1 := by
    rw [w0] at wh0
    exact wh0.trans (large_high 11 (H 0 0) (by decide) (by decide)
      (R.bounds 0 (by decide) 0).2.2)
  have wh1 : H 1 1=(A 1 1+H 1 0)/10 :=
    R.high 1 (by decide) 1 (by decide) (by decide)
  have hw1 : H 1 1=0 := by
    rw [w1] at wh1
    exact wh1.trans (small_high 2 (H 1 0) (by decide)
      (R.bounds 1 (by decide) 0).2.2)
  have wh2 : H 2 1=(A 2 1+H 2 0)/10 :=
    R.high 2 (by decide) 1 (by decide) (by decide)
  have hw2 : H 2 1=0 := by
    rw [w2] at wh2
    exact wh2.trans (small_high 4 (H 2 0) (by decide)
      (R.bounds 2 (by decide) 0).2.2)
  have wh3 : H 3 1=(A 3 1+H 3 0)/10 :=
    R.high 3 (by decide) 1 (by decide) (by decide)
  have hw3 : H 3 1=0 := by
    rw [w3] at wh3
    exact wh3.trans (small_high 6 (H 3 0) (by decide)
      (R.bounds 3 (by decide) 0).2.2)
  have wh4 : H 4 1=(A 4 1+H 4 0)/10 :=
    R.high 4 (by decide) 1 (by decide) (by decide)
  have hw4 : H 4 1=1 := by
    rw [w4] at wh4
    exact wh4.trans (large_high 14 (H 4 0) (by decide) (by decide)
      (R.bounds 4 (by decide) 0).2.2)
  have wh5 : H 5 1=(A 5 1+H 5 0)/10 :=
    R.high 5 (by decide) 1 (by decide) (by decide)
  have hw5 : H 5 1=1 := by
    simpa only [w5,ports5.2,show (9+1)/10=1 by decide] using wh5
  have wh6 : H 6 1=(A 6 1+H 6 0)/10 :=
    R.high 6 (by decide) 1 (by decide) (by decide)
  have hw6 : H 6 1=0 := by
    rw [w6] at wh6
    exact wh6.trans (small_high 0 (H 6 0) (by decide)
      (R.bounds 6 (by decide) 0).2.2)
  have e2 : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
    R.even 2 (by decide) (by decide) 1 (by decide) (by decide)
  have cases2 := even_four_cases (L 2 1) (A 2 2) (L 2 2)
    (R.bounds 2 (by decide) 1).2.1 (R.bounds 2 (by decide) 2).1
    (R.bounds 2 (by decide) 2).2.1
    (R.low 2 (by decide) 1 (by decide) (by decide)).symm
    (by simpa only [w2,w3,hw2,Nat.add_zero] using e2)
  have e4 : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
    R.even 4 (by decide) (by decide) 1 (by decide) (by decide)
  have cases4 := even_fourteen_cases (L 4 1) (A 4 2) (L 4 2)
    (R.bounds 4 (by decide) 1).2.1 (R.bounds 4 (by decide) 2).1
    (R.bounds 4 (by decide) 2).2.1
    (R.low 4 (by decide) 1 (by decide) (by decide)).symm
    (by simpa only [w4,w5,hw4] using e4)
  have vc2 : A 2 2=2 ∨ A 2 2=11 :=
    cases2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have vc4 : A 4 2=4 ∨ A 4 2=13 :=
    cases4.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have ev2 : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
    R.even 2 (by decide) (by decide) 2 (by decide) (by decide)
  have v3upper := even_two_residue_upper (A 2 2) (L 2 2)
    (A 2 3+H 2 2) (A 3 2) vc2 (R.bounds 2 (by decide) 2).2.1 ev2
  have ov3 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
    R.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
  have middle := middle_forced (A 3 2) (L 3 2) (A 4 2)
    v3upper.1 (R.bounds 3 (by decide) 2).2.1
    (by simpa only [ports3.1] using
      (R.low 3 (by decide) 1 (by decide) (by decide)).symm)
    vc4 (by simpa only [hw3,Nat.add_zero] using ov3)
  have lv2 : L 2 1=0 ∧ A 2 2=2 := by
    rcases cases2 with h | h
    · exact h
    · have hb : (12:Nat)≤11 := by
        simpa only [middle.1] using v3upper.2 h.2
      exact False.elim ((by decide : ¬((12:Nat)≤11)) hb)
  have l4 : L 4 1=0 := by
    rcases cases4 with h | h
    · exact h.1
    · exact False.elim ((by decide : (4:Nat)≠13) (middle.2.2.symm.trans h.2))
  have ov1 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
    R.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
  have vk1 := low_odd_two (A 1 2) (L 1 2) (R.bounds 1 (by decide) 2).2.1
    (by simpa only [ports1.1] using
      (R.low 1 (by decide) 1 (by decide) (by decide)).symm)
    (by simpa only [lv2.2,hw1,Nat.add_zero] using ov1)
  have e6 : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
    R.even 6 (by decide) (by decide) 1 (by decide) (by decide)
  have lv6 := zero_even (L 6 1) (A 6 2) (L 6 2)
    (R.bounds 6 (by decide) 1).2.1
    (R.low 6 (by decide) 1 (by decide) (by decide)).symm
    (by simpa only [w6,w7,hw6,Nat.zero_add,Nat.add_zero] using e6)
  have ov5 : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
    R.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
  have vk5 := hidden_odd_zero (A 5 2) (L 5 2)
    (R.bounds 5 (by decide) 2).1 (R.bounds 5 (by decide) 2).2.1
    (by simpa only [lv6.2,hw5] using ov5)
  have vh1 : H 1 2=(A 1 2+H 1 1)/10 :=
    R.high 1 (by decide) 2 (by decide) (by decide)
  have hv1 : H 1 2=0 := by
    simpa only [vk1.1,hw1,show (1+0)/10=0 by decide] using vh1
  have vh2 : H 2 2=(A 2 2+H 2 1)/10 :=
    R.high 2 (by decide) 2 (by decide) (by decide)
  have hv2 : H 2 2=0 := by
    simpa only [lv2.2,hw2,show (2+0)/10=0 by decide] using vh2
  have vh3 : H 3 2=(A 3 2+H 3 1)/10 :=
    R.high 3 (by decide) 2 (by decide) (by decide)
  have hv3 : H 3 2=1 := by
    simpa only [middle.1,hw3,show (12+0)/10=1 by decide] using vh3
  have vh4 : H 4 2=(A 4 2+H 4 1)/10 :=
    R.high 4 (by decide) 2 (by decide) (by decide)
  have hv4 : H 4 2=0 := by
    simpa only [middle.2.2,hw4,show (4+1)/10=0 by decide] using vh4
  have nk2 := two_to_twelve (L 2 2) (A 2 3) (L 2 3)
    (R.bounds 2 (by decide) 2).2.1 (R.bounds 2 (by decide) 3).1
    (R.bounds 2 (by decide) 3).2.1
    (R.low 2 (by decide) 2 (by decide) (by decide)).symm
    (by simpa only [lv2.2,middle.1,hv2,Nat.add_zero] using ev2)
  have ev4 : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
    R.even 4 (by decide) (by decide) 2 (by decide) (by decide)
  have n4 := four_to_nine (L 4 2) (A 4 3) (L 4 3)
    (R.bounds 4 (by decide) 2).2.1 (R.bounds 4 (by decide) 3).1
    (R.bounds 4 (by decide) 3).2.1
    (R.low 4 (by decide) 2 (by decide) (by decide)).symm
    (by simpa only [middle.2.2,vk5.1,hv4,Nat.add_zero] using ev4)
  have on3 : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
    R.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
  have n3 := odd_tail_cases (A 3 3) (L 3 3) (A 4 3)
    (R.bounds 3 (by decide) 3).2.1
    (by simpa only [middle.2.1] using
      (R.low 3 (by decide) 2 (by decide) (by decide)).symm)
    n4 (by simpa only [hv3] using on3)
  exact ⟨ports1.1,lv2.1,ports3.1,l4,ports5.1,lv6.1,
    vk1.1,vk1.2,nk2.2.1,nk2.2.2,n3,hw0,hv1,hv2⟩

private theorem scalar_high_first (A L H : Nat → Nat → Nat)
    (R : ScalarRules A L H) (F : CommonFacts A L H)
    (w0 : A 0 1=11) (w1 : A 1 1=2) (l0 : L 0 1=1) : False := by
  have ew0 : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
    R.even 0 (by decide) (by decide) 1 (by decide) (by decide)
  have vk0 := high_first_v (A 0 2) (L 0 2)
    (R.bounds 0 (by decide) 2).1 (R.bounds 0 (by decide) 2).2.1
    (by simpa only [l0] using
      (R.low 0 (by decide) 1 (by decide) (by decide)).symm)
    (by simpa only [w0,w1,l0,F.hw0,show (11+1)%10=2 by decide] using ew0)
  have vh0 : H 0 2=(A 0 2+H 0 1)/10 :=
    R.high 0 (by decide) 2 (by decide) (by decide)
  have hv0 : H 0 2=1 := by
    simpa only [vk0.1,F.hw0,show (9+1)/10=1 by decide] using vh0
  have ev0 : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
    R.even 0 (by decide) (by decide) 2 (by decide) (by decide)
  have n0 := high_first_n (A 0 3) (L 0 3)
    (R.bounds 0 (by decide) 3).1 (R.bounds 0 (by decide) 3).2.1
    (by simpa only [vk0.2] using
      (R.low 0 (by decide) 2 (by decide) (by decide)).symm)
    (by simpa only [F.v1,vk0.1,vk0.2,hv0,
      show (9+1)%10=0 by decide,Nat.zero_add] using ev0)
  have on1 : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
    R.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
  have nj1 := low_odd_nine (A 1 3) (L 1 3)
    (R.bounds 1 (by decide) 3).2.1
    (by simpa only [F.k1] using
      (R.low 1 (by decide) 2 (by decide) (by decide)).symm)
    (by simpa only [F.n2,F.hv1,Nat.add_zero] using on1)
  have nh0 : H 0 3=(A 0 3+H 0 2)/10 :=
    R.high 0 (by decide) 3 (by decide) (by decide)
  have hn0 : H 0 3=1 := by
    simpa only [n0,hv0,show (10+1)/10=1 by decide] using nh0
  have nh1 : H 1 3=(A 1 3+H 1 2)/10 :=
    R.high 1 (by decide) 3 (by decide) (by decide)
  have hn1 : H 1 3=0 := by
    simpa only [nj1.1,F.hv1,show (4+0)/10=0 by decide] using nh1
  have nh2 : H 2 3=(A 2 3+H 2 2)/10 :=
    R.high 2 (by decide) 3 (by decide) (by decide)
  have hn2 : H 2 3=0 := by
    simpa only [F.n2,F.hv2,show (9+0)/10=0 by decide] using nh2
  have en0 : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
    R.even 0 (by decide) (by decide) 3 (by decide) (by decide)
  have p0 := first_deep_cases (A 0 4) (L 0 4) (L 0 3)
    (R.bounds 0 (by decide) 4).1 (R.bounds 0 (by decide) 4).2.1
    (R.bounds 0 (by decide) 3).2.1
    (R.low 0 (by decide) 3 (by decide) (by decide)).symm
    (by simpa only [nj1.1,n0,hn0] using en0)
  have ep0 : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
    R.even 0 (by decide) (by decide) 4 (by decide) (by decide)
  have p1upper := deep_even_upper (A 0 4) (L 0 4)
    (A 0 5+H 0 4) (A 1 4) p0 (R.bounds 0 (by decide) 4).2.1 ep0
  have op1 : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
    R.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
  have p2upper := deep_odd_upper (A 1 4) (L 1 4) (A 2 4)
    p1upper (R.bounds 1 (by decide) 4).2.1
    (by simpa only [nj1.2] using
      (R.low 1 (by decide) 3 (by decide) (by decide)).symm)
    (by simpa only [hn1,Nat.add_zero] using op1)
  have en2 : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
    R.even 2 (by decide) (by decide) 3 (by decide) (by decide)
  have p2lower := deep_lower (A 2 4) (L 2 4) (A 3 3)
    (R.bounds 2 (by decide) 4).1 (R.bounds 2 (by decide) 4).2.1
    (by simpa only [F.j2] using
      (R.low 2 (by decide) 3 (by decide) (by decide)).symm)
    F.n3
    (by simpa only [F.n2,F.j2,hn2,show (9+1)%10=0 by decide,
      Nat.add_zero,Nat.zero_add] using en2)
  have hbad : (12:Nat)≤9 := Nat.le_trans p2lower p2upper
  exact (by decide : ¬((12:Nat)≤9)) hbad

private theorem actual_rules {M T : Nat} (E : Nat → MWEdge)
    (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c) :
    ScalarRules
      (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd1 hd3
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd1 hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd1 hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd1 hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs

private theorem bit_cases (k : Nat) (_hk : k≤1) : k=0 ∨ k=1 := by omega

/-- The eight observed coefficients are impossible with every source and target
inlet unrestricted. All inward states in the proof belong to this SAME E. -/
theorem no_even_eleven_two_four_six_fourteen_nine_zero_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=11)
    (hz1 : Fields.column E (t+1) (c-1)=2)
    (hz2 : Fields.column E (t+2) (c-1)=4)
    (hz3 : Fields.column E (t+3) (c-1)=6)
    (hz4 : Fields.column E (t+4) (c-1)=14)
    (hz5 : Fields.column E (t+5) (c-1)=9)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=0) : False := by
  let A := fun i d => Fields.column E (t+i) (c-d)
  let L := fun i d => Fields.inlet E (t+i) (c-d)
  let H := fun i d => Fields.high E (t+i) (c-d)
  have R : ScalarRules A L H := actual_rules E h t c ht hc heven ho
  have values : A 0 1=11 ∧ A 1 1=2 ∧ A 2 1=4 ∧ A 3 1=6 ∧
      A 4 1=14 ∧ A 5 1=9 ∧ A 6 1=0 ∧ A 7 1=0 :=
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
  have F := common_facts A L H R values
  rcases bit_cases (L 0 1) (R.bounds 0 (by decide) 1).2.1 with h0 | h1
  · exact EvenEightSharedDepth.no_even_eleven_two_four_six_fourteen_nine_zero_zero
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
      h0 F.l1 F.l2 F.l3 F.l4 F.l5 F.l6
  · exact scalar_high_first A L H R F hz0 hz1 h1

/-- The same free-inlet exclusion for the genuine First228 stream. The
observation at t+7 is read as a target and need not satisfy a source bound. -/
theorem first228_no_even_eleven_two_four_six_fourteen_nine_zero_zero
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=4)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=6)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=14)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=0) : False := by
  exact no_even_eleven_two_four_six_fourteen_nine_zero_zero (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7

#print axioms no_even_eleven_two_four_six_fourteen_nine_zero_zero
#print axioms first228_no_even_eleven_two_four_six_fourteen_nine_zero_zero
end UniformSixRelaxationProbe.EvenElevenTwoFourSixFreeInlets
