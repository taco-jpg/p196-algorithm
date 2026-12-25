import P196.UniformSixRelaxationProbe.EvenLargeGapTurn

/-! A finite overlap obstruction for the low-zero eight-to-twelve branch.
All inward columns are actual columns of one field. The final target inlet
is unrestricted. The depth-five contradiction reuses the accepted gap
theorem, without imposing any hidden temporal period. -/
namespace UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem small_high (a r q : Nat) (ha : a≤8) (hr : r≤1)
    (he : q=(a+r)/10) : q=0 := by omega

private theorem large_high (a r q : Nat) (ha : 10≤a) (hb : a≤18) (hr : r≤1)
    (he : q=(a+r)/10) : q=1 := by omega

private theorem low_residue (v k r : Nat)
    (hl : 0=(v+k)/10) (he : v%10=r) : v=r := by
  have hv : v<10 := by omega
  simpa only [Nat.mod_eq_of_lt hv] using he

private theorem high_residue (v k r : Nat) (hv : v≤18) (hk : k≤1)
    (hr : r≤8) (hl : 1=(v+k)/10) (he : v%10=r) : v=r+10 := by
  have hvl : 10≤v := by
    apply Decidable.byContradiction
    intro h
    have hlt : v<10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at he
    omega
  have hd : v/10=1 := by omega
  have hm := Nat.mod_add_div v 10
  rw [hd,he] at hm
  omega

private theorem low_odd (v k out : Nat)
    (hl : 0=(v+k)/10) (he : out=(v+k)%10+v%10) :
    out=2*v+k := by
  have hs : v+k<10 := by omega
  have hv : v<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv] at he
  omega

private theorem low_odd_high (v k out : Nat) (_hk : k≤1)
    (hl : 0=(v+k)/10) (he : out=(v+k)%10+(v+1)%10) :
    (v=9 ∧ k=0 ∧ out=9) ∨ (v≤8 ∧ out=2*v+k+1) := by
  have hs : v+k<10 := by omega
  by_cases h9 : v=9
  · left
    have hk0 : k=0 := by omega
    simp only [h9,hk0] at he
    exact ⟨h9,hk0,by omega⟩
  · right
    have hv : v≤8 := by omega
    have hv1 : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hv1] at he
    exact ⟨hv,by omega⟩

private theorem high_odd_high (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hl : 1=(v+k)/10) (he : out=(v+k)%10+(v+1)%10) :
    (v=9 ∧ k=1 ∧ out=0) ∨ (10≤v ∧ out+19=2*v+k) := by
  have hlo : 9≤v := by omega
  by_cases h9 : v=9
  · left
    have hk1 : k=1 := by omega
    simp only [h9,hk1] at he
    exact ⟨h9,hk1,by omega⟩
  · right
    have hvl : 10≤v := by omega
    have hq0 : (v+k)/10=1 := by omega
    have hq1 : (v+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (v+k) 10
    have hm1 := Nat.mod_add_div (v+1) 10
    rw [hq0] at hm0
    rw [hq1] at hm1
    exact ⟨hvl,by omega⟩

private theorem high_odd_low (v k out : Nat) (hv : v≤18) (hk : k≤1)
    (hl : 1=(v+k)/10) (he : out=(v+k)%10+v%10) :
    (v=9 ∧ k=1 ∧ out=9) ∨ (10≤v ∧ out+20=2*v+k) := by
  have hlo : 9≤v := by omega
  by_cases h9 : v=9
  · left
    have hk1 : k=1 := by omega
    simp only [h9,hk1] at he
    exact ⟨h9,hk1,by omega⟩
  · right
    have hvl : 10≤v := by omega
    have hq0 : (v+k)/10=1 := by omega
    have hq1 : v/10=1 := by omega
    have hm0 := Nat.mod_add_div (v+k) 10
    have hm1 := Nat.mod_add_div v 10
    rw [hq0] at hm0
    rw [hq1] at hm1
    exact ⟨hvl,by omega⟩

private theorem port_low (n j k r : Nat) (hn : n≤18) (hj : j≤1)
    (_hr0 : 1≤r) (hr8 : r≤8)
    (hk : k=(n+j)/10) (he : r=k+n%10) :
    (n=r ∧ k=0) ∨ (n=r+9 ∧ k=1) := by
  have hkb : k≤1 := by omega
  by_cases hk0 : k=0
  · left
    have hnlt : n<10 := by omega
    rw [Nat.mod_eq_of_lt hnlt,hk0] at he
    exact ⟨by omega,hk0⟩
  · right
    have hk1 : k=1 := by omega
    have hnl : 10≤n := by
      apply Decidable.byContradiction
      intro h
      have hnlt : n<10 := by omega
      rw [Nat.mod_eq_of_lt hnlt,hk1] at he
      omega
    have hq : n/10=1 := by omega
    have hm := Nat.mod_add_div n 10
    rw [hq] at hm
    exact ⟨by omega,hk1⟩

private theorem port_high (n j k r : Nat) (hn : n≤18) (hj : j≤1)
    (hr2 : 2≤r) (_hr9 : r≤9)
    (hk : k=(n+j)/10) (he : r=k+(n+1)%10) :
    (n+1=r ∧ k=0) ∨ (n=r+8 ∧ k=1) := by
  have hkb : k≤1 := by omega
  by_cases hk0 : k=0
  · left
    have hnl : n≤9 := by omega
    have hn9 : n≠9 := by
      intro h
      simp only [h,hk0] at he
      omega
    have hnlt : n+1<10 := by omega
    rw [Nat.mod_eq_of_lt hnlt,hk0] at he
    exact ⟨by omega,hk0⟩
  · right
    have hk1 : k=1 := by omega
    have hnl : 9≤n := by omega
    have hn9 : n≠9 := by
      intro h
      simp only [h,hk1] at he
      omega
    have hq : (n+1)/10=1 := by omega
    have hm := Nat.mod_add_div (n+1) 10
    rw [hq] at hm
    exact ⟨by omega,hk1⟩

private theorem even_upper_zero_nine (a l next r : Nat) (hl : l≤1)
    (ha : a=0 ∨ (a=9 ∧ l=1))
    (he : next=(a+l)%10+r%10) : next≤10 := by
  have hr := Nat.mod_lt r (by decide : 0<10)
  rcases ha with ha | ⟨ha,h1⟩
  · have hm : (a+l)%10=l := by rw [ha,Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega
  · simp only [ha,h1] at he
    omega

private theorem even_lower_five_fourteen (a l next r : Nat) (hl : l≤1)
    (ha : a=5 ∨ a=14)
    (he : next=(a+l)%10+r%10) : 4≤next := by
  rcases ha with ha | ha
  · have hm : (a+l)%10=5+l := by rw [ha]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega
  · have hm : (a+l)%10=4+l := by rw [ha]; omega
    rw [hm] at he
    omega

private theorem even_upper_two_eleven (a l next r : Nat) (hl : l≤1)
    (ha : a=2 ∨ a=11)
    (he : next=(a+l)%10+r%10) : next≤12 := by
  have hr := Nat.mod_lt r (by decide : 0<10)
  rcases ha with ha | ha
  · have hm : (a+l)%10=2+l := by rw [ha]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    omega
  · have hm : (a+l)%10=1+l := by rw [ha]; omega
    rw [hm] at he
    omega

private structure Rules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤8 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem Rules.small (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (i d : Nat) (hi : i≤8) (hd : 1≤d) (hd4 : d≤4)
    (ha : A i d≤8) : H i d=0 :=
  small_high _ _ _ ha (r.bounds i hi (d-1)).2.2 (r.high i hi d hd hd4)

private theorem Rules.large (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (i d : Nat) (hi : i≤8) (hd : 1≤d) (hd4 : d≤4)
    (ha : 10≤A i d) : H i d=1 :=
  large_high _ _ _ ha (r.bounds i hi d).1
    (r.bounds i hi (d-1)).2.2 (r.high i hi d hd hd4)

private structure Prefix (A L H : Nat → Nat → Nat) : Prop where
  v0 : A 0 2=4
  v1 : A 1 2=6
  k1 : L 1 2=0
  v2 : A 2 2=13
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  v5 : A 5 2=3
  k5 : L 5 2=1
  v6 : A 6 2=7
  v7 : A 7 2=9 ∨ A 7 2=14
  k7 : L 7 2=1
  v8 : A 8 2=9
  k8 : L 8 2=0
  h0 : H 0 2=0
  h1 : H 1 2=0
  h2 : H 2 2=1
  h3 : H 3 2=1
  h4 : H 4 2=0
  h5 : H 5 2=0
  h6 : H 6 2=0

private theorem actual_prefix
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧ A 8 1=15 ∧ A 9 1=5)
    (inlets : L 0 1=0 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0) :
    Prefix A L H := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8⟩
  have h0 : H 0 1=0 := Rules.small A L H r 0 1 (by decide) (by decide) (by decide) (by simpa only [w0] using (Nat.le_refl 8))
  have h1 : H 1 1=1 := Rules.large A L H r 1 1 (by decide) (by decide) (by decide) (by rw [w1]; decide)
  have h2 : H 2 1=0 := Rules.small A L H r 2 1 (by decide) (by decide) (by decide) (by rw [w2]; decide)
  have h4 : H 4 1=0 := Rules.small A L H r 4 1 (by decide) (by decide) (by decide) (by rw [w4]; decide)
  have h5 : H 5 1=0 := Rules.small A L H r 5 1 (by decide) (by decide) (by decide) (by rw [w5]; decide)
  have h6 : H 6 1=0 := Rules.small A L H r 6 1 (by decide) (by decide) (by decide) (by rw [w6]; decide)
  have h7 : H 7 1=0 := Rules.small A L H r 7 1 (by decide) (by decide) (by decide) (by rw [w7]; decide)
  have h8 : H 8 1=1 := Rules.large A L H r 8 1 (by decide) (by decide) (by decide) (by rw [w8]; decide)
  have h3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    have hh : H 3 1=(A 3 1+H 3 0)/10 := r.high 3 (by decide) 1 (by decide) (by decide)
    have hb := (r.bounds 3 (by decide) 0).2.2
    rw [w4,w3,b3] at he
    rw [w3] at hh
    omega
  have v0 : A 0 2=4 := by
    have hl : L 0 1=(A 0 2+L 0 2)/10 := r.low 0 (by decide) 1 (by decide) (by decide)
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b0] at hl
    simp only [w0,w1,b0,h0,Nat.add_zero] at he
    exact low_residue _ _ 4 hl (by omega)
  have v2 : A 2 2=13 := by
    have hl : L 2 1=(A 2 2+L 2 2)/10 := r.low 2 (by decide) 1 (by decide) (by decide)
    have he : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
      r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hb := r.bounds 2 (by decide) 2
    rw [b2] at hl
    simp only [w2,w3,b2,h2,Nat.add_zero] at he
    exact high_residue _ _ 3 hb.1 hb.2.1 (by decide) hl (by omega)
  have v4 : A 4 2=0 := by
    have hl : L 4 1=(A 4 2+L 4 2)/10 := r.low 4 (by decide) 1 (by decide) (by decide)
    have he : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b4] at hl
    simp only [w4,w5,b4,h4,Nat.add_zero,Nat.zero_add,Nat.zero_mod] at he
    exact low_residue _ _ 0 hl he.symm
  have v6 : A 6 2=7 := by
    have hl : L 6 1=(A 6 2+L 6 2)/10 := r.low 6 (by decide) 1 (by decide) (by decide)
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b6] at hl
    simp only [w6,w7,b6,h6,Nat.add_zero,Nat.zero_add,Nat.zero_mod] at he
    exact low_residue _ _ 7 hl he.symm
  have vk8 : A 8 2=9 ∧ L 8 2=0 := by
    have hl : L 8 1=(A 8 2+L 8 2)/10 := r.low 8 (by decide) 1 (by decide) (by decide)
    have he : A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 :=
      r.even 8 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b8] at hl
    simp only [w8,w9,b8,h8,Nat.add_zero] at he
    have hk := (r.bounds 8 (by decide) 2).2.1
    omega
  have vk1 : A 1 2=6 ∧ L 1 2=0 := by
    have hl : L 1 1=(A 1 2+L 1 2)/10 := r.low 1 (by decide) 1 (by decide) (by decide)
    have he : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    rw [b1] at hl
    rw [v2,h1] at he
    have hk : L 1 2≤1 := (r.bounds 1 (by decide) 2).2.1
    have hs := low_odd_high _ _ _ hk hl he
    omega
  have vk3 : A 3 2=9 ∧ L 3 2=1 := by
    have hl : L 3 1=(A 3 2+L 3 2)/10 := r.low 3 (by decide) 1 (by decide) (by decide)
    have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 3 (by decide) 2
    rw [b3] at hl
    rw [v4,h3] at he
    have hs := high_odd_high _ _ _ hb.1 hb.2.1 hl he
    omega
  have vk5 : A 5 2=3 ∧ L 5 2=1 := by
    have hl : L 5 1=(A 5 2+L 5 2)/10 := r.low 5 (by decide) 1 (by decide) (by decide)
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    rw [b5] at hl
    simp only [v6,h5,Nat.add_zero] at he
    have hs := low_odd _ _ _ hl he
    have hk := (r.bounds 5 (by decide) 2).2.1
    omega
  have vk7 : (A 7 2=9 ∨ A 7 2=14) ∧ L 7 2=1 := by
    have hl : L 7 1=(A 7 2+L 7 2)/10 := r.low 7 (by decide) 1 (by decide) (by decide)
    have he : A 8 2=(A 7 2+L 7 2)%10+(A 7 2+H 7 1)%10 :=
      r.odd 7 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 7 (by decide) 2
    rw [b7] at hl
    simp only [vk8.1,h7,Nat.add_zero] at he
    have hs := high_odd_low _ _ _ hb.1 hb.2.1 hl he
    omega
  have hv0 : H 0 2=0 := Rules.small A L H r 0 2 (by decide) (by decide) (by decide) (by rw [v0]; decide)
  have hv1 : H 1 2=0 := Rules.small A L H r 1 2 (by decide) (by decide) (by decide) (by rw [vk1.1]; decide)
  have hv2 : H 2 2=1 := Rules.large A L H r 2 2 (by decide) (by decide) (by decide) (by rw [v2]; decide)
  have hv3 : H 3 2=1 := by
    have hh : H 3 2=(A 3 2+H 3 1)/10 := r.high 3 (by decide) 2 (by decide) (by decide)
    rw [vk3.1,h3] at hh
    exact hh
  have hv4 : H 4 2=0 := Rules.small A L H r 4 2 (by decide) (by decide) (by decide) (by rw [v4]; decide)
  have hv5 : H 5 2=0 := Rules.small A L H r 5 2 (by decide) (by decide) (by decide) (by rw [vk5.1]; decide)
  have hv6 : H 6 2=0 := Rules.small A L H r 6 2 (by decide) (by decide) (by decide) (by rw [v6]; decide)
  exact ⟨v0,vk1.1,vk1.2,v2,vk3.1,vk3.2,v4,vk5.1,vk5.2,v6,
    vk7.1,vk7.2,vk8.1,vk8.2,hv0,hv1,hv2,hv3,hv4,hv5,hv6⟩

private structure Second (A L : Nat → Nat → Nat) : Prop where
  n0 : A 0 3=2 ∨ A 0 3=11
  n12 : (A 1 3=2 ∧ L 1 3=1 ∧ A 2 3=5) ∨
    (A 1 3=7 ∧ L 1 3=0 ∧ A 2 3=14)
  n34 : (A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3) ∨
    (A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12)
  n56 : (A 5 3=11 ∧ L 5 3=0 ∧ A 6 3=2) ∨
    (A 5 3=15 ∧ L 5 3=1 ∧ A 6 3=11) ∨
    (A 5 3=13 ∧ L 5 3=1 ∧ A 6 3=7) ∨
    (A 5 3=18 ∧ L 5 3=0 ∧ A 6 3=16)
  n5lower : 9≤A 5 3
  n7lower : 9≤A 7 3

private theorem second
    (A L H : Nat → Nat → Nat) (r : Rules A L H) (p : Prefix A L H) :
    Second A L := by
  have n0 : A 0 3=2 ∨ A 0 3=11 := by
    have hl : L 0 2=(A 0 3+L 0 3)/10 := r.low 0 (by decide) 2 (by decide) (by decide)
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 0 (by decide) 3
    have hk := (r.bounds 0 (by decide) 2).2.1
    have hm : (4+L 0 2)%10=4+L 0 2 := Nat.mod_eq_of_lt (by omega)
    simp only [p.v0,p.v1,p.h0,Nat.add_zero,hm] at he
    have hp := port_low _ _ _ 2 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
    omega
  have n2 : A 2 3=5 ∨ A 2 3=14 := by
    have hl : L 2 2=(A 2 3+L 2 3)/10 := r.low 2 (by decide) 2 (by decide) (by decide)
    have he : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 2 (by decide) 3
    have hk := (r.bounds 2 (by decide) 2).2.1
    have hm : (13+L 2 2)%10=3+L 2 2 := by omega
    simp only [p.v2,p.v3,p.h2,hm] at he
    have hp := port_high _ _ _ 6 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
    omega
  have n12 : (A 1 3=2 ∧ L 1 3=1 ∧ A 2 3=5) ∨
      (A 1 3=7 ∧ L 1 3=0 ∧ A 2 3=14) := by
    have hl : L 1 2=(A 1 3+L 1 3)/10 := r.low 1 (by decide) 2 (by decide) (by decide)
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    rw [p.k1] at hl
    simp only [p.h1,Nat.add_zero] at he
    have hs := low_odd _ _ _ hl he
    have hj := (r.bounds 1 (by decide) 3).2.1
    omega
  have n4 : A 4 3=3 ∨ A 4 3=12 := by
    have hl : L 4 2=(A 4 3+L 4 3)/10 := r.low 4 (by decide) 2 (by decide) (by decide)
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 4 (by decide) 3
    have hk := (r.bounds 4 (by decide) 2).2.1
    have hm : (L 4 2)%10=L 4 2 := Nat.mod_eq_of_lt (by omega)
    simp only [p.v4,p.v5,p.h4,Nat.add_zero,Nat.zero_add,hm] at he
    have hp := port_low _ _ _ 3 hb.1 hb.2.1 (by decide) (by decide) hl he
    omega
  have n34 : (A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3) ∨
      (A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12) := by
    have hl : L 3 2=(A 3 3+L 3 3)/10 := r.low 3 (by decide) 2 (by decide) (by decide)
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 3 (by decide) 3
    rw [p.k3] at hl
    rw [p.h3] at he
    have hs := high_odd_high _ _ _ hb.1 hb.2.1 hl he
    omega
  have n6 : A 6 3=2 ∨ A 6 3=11 ∨ A 6 3=7 ∨ A 6 3=16 := by
    have hl : L 6 2=(A 6 3+L 6 3)/10 := r.low 6 (by decide) 2 (by decide) (by decide)
    have he : A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 :=
      r.even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := r.bounds 6 (by decide) 3
    have hk := (r.bounds 6 (by decide) 2).2.1
    have hm : (7+L 6 2)%10=7+L 6 2 := Nat.mod_eq_of_lt (by omega)
    simp only [p.v6,p.h6,Nat.add_zero,hm] at he
    rcases p.v7 with h9 | h14
    · rw [h9] at he
      have hp := port_low _ _ _ 2 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
      omega
    · rw [h14] at he
      have hp := port_low _ _ _ 7 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
      omega
  have n56 : (A 5 3=11 ∧ L 5 3=0 ∧ A 6 3=2) ∨
      (A 5 3=15 ∧ L 5 3=1 ∧ A 6 3=11) ∨
      (A 5 3=13 ∧ L 5 3=1 ∧ A 6 3=7) ∨
      (A 5 3=18 ∧ L 5 3=0 ∧ A 6 3=16) := by
    have hl : L 5 2=(A 5 3+L 5 3)/10 := r.low 5 (by decide) 2 (by decide) (by decide)
    have he : A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 :=
      r.odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 5 (by decide) 3
    rw [p.k5] at hl
    simp only [p.h5,Nat.add_zero] at he
    have hs := high_odd_low _ _ _ hb.1 hb.2.1 hl he
    omega
  have n5lower : 9≤A 5 3 := by
    have hl : L 5 2=(A 5 3+L 5 3)/10 := r.low 5 (by decide) 2 (by decide) (by decide)
    have hj := (r.bounds 5 (by decide) 3).2.1
    rw [p.k5] at hl
    omega
  have n7lower : 9≤A 7 3 := by
    have hl : L 7 2=(A 7 3+L 7 3)/10 := r.low 7 (by decide) 2 (by decide) (by decide)
    have hj := (r.bounds 7 (by decide) 3).2.1
    rw [p.k7] at hl
    omega
  exact ⟨n0,n12,n34,n56,n5lower,n7lower⟩

private theorem minimal_predecessor (a n j k : Nat)
    (ha : a=2 ∨ a=11) (hn : n≤18) (hj : j≤1) (hk : k≤1)
    (hl : k=(n+j)/10)
    (he : 2=(a+k)%10+(n+a/10)%10) :
    n=0 ∨ (n=9 ∧ j=1) := by
  rcases ha with ha | ha
  · have hm : (a+k)%10=2+k := by rw [ha]; exact Nat.mod_eq_of_lt (by omega)
    rw [hm,ha] at he
    change 2=2+k+n%10 at he
    have hk0 : k=0 := by omega
    have hnl : n<10 := by omega
    rw [Nat.mod_eq_of_lt hnl] at he
    left
    omega
  · have hm : (a+k)%10=1+k := by rw [ha]; omega
    rw [hm,ha] at he
    change 2=1+k+(n+1)%10 at he
    by_cases hk0 : k=0
    · left
      have hnl : n≤9 := by omega
      omega
    · right
      have hk1 : k=1 := by omega
      have hnl : 9≤n := by omega
      constructor <;> omega

private theorem five_late (v j out : Nat) (hv : v=0 ∨ v=1 ∨ v=9)
    (hj : j≤1) (ho : out=11 ∨ out=15)
    (he : out=(5+j)%10+v%10) :
    v=9 ∧ j=1 ∧ out=15 := by
  have hm : (5+j)%10=5+j := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  rcases hv with hv | hv | hv
  · simp only [hv] at he
    omega
  · simp only [hv] at he
    omega
  · simp only [hv] at he
    exact ⟨hv,by omega,by omega⟩

private theorem branch_two_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H) (p : Prefix A L H)
    (s : Second A L) (n1 : A 1 3=2) (j1 : L 1 3=1) (n2 : A 2 3=5) :
    False := by
  have hn0 : H 0 3=A 0 3/10 := by
    have hs : H 0 3=(A 0 3+H 0 2)/10 := r.high 0 (by decide) 3 (by decide) (by decide)
    simpa only [p.h0,Nat.add_zero] using hs
  have pp0 : A 0 4=0 ∨ (A 0 4=9 ∧ L 0 4=1) := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 0 3=(A 0 4+L 0 4)/10 := r.low 0 (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 0 (by decide) 4
    rw [n1,hn0] at he
    exact minimal_predecessor _ _ _ _ s.n0 hb.1 hb.2.1
      (r.bounds 0 (by decide) 3).2.1 hl he
  have p1upper : A 1 4≤10 :=
    even_upper_zero_nine _ _ _ _ (r.bounds 0 (by decide) 4).2.1 pp0
      (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have hn1 : H 1 3=0 :=
    Rules.small A L H r 1 3 (by decide) (by decide) (by decide) (by rw [n1]; decide)
  have pp2 : A 2 4=0 ∨ A 2 4=1 ∨ A 2 4=9 := by
    have hl : L 1 3=(A 1 4+L 1 4)/10 := r.low 1 (by decide) 3 (by decide) (by decide)
    have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
      r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hb := r.bounds 1 (by decide) 4
    rw [j1] at hl
    simp only [hn1,Nat.add_zero] at he
    have hs := high_odd_low _ _ _ hb.1 hb.2.1 hl he
    omega
  have hn2 : H 2 3=0 :=
    Rules.small A L H r 2 3 (by decide) (by decide) (by decide) (by rw [n2]; decide)
  have pn3 : A 2 4=9 ∧ L 2 3=1 ∧ A 3 3=15 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    simp only [n2,hn2,Nat.add_zero] at he
    exact five_late _ _ _ pp2 (r.bounds 2 (by decide) 3).2.1
      (by
        rcases s.n34 with hs | hs
        · exact Or.inl hs.1
        · exact Or.inr hs.1) he
  have e2 : L 2 4=1 := by
    have hl : L 2 3=(A 2 4+L 2 4)/10 := r.low 2 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 2 (by decide) 4).2.1
    rw [pn3.1,pn3.2.1] at hl
    omega
  have jp3 : L 3 3=1 ∧ A 4 3=12 := by
    have hs := s.n34
    omega
  have hp2 : H 2 4=0 := by
    have hs : H 2 4=(A 2 4+H 2 3)/10 := r.high 2 (by decide) 4 (by decide) (by decide)
    rw [pn3.1,hn2] at hs
    exact hs
  have p3upper : A 3 4≤9 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    simp only [pn3.1,e2,hp2,Nat.add_zero] at he
    have hb := Nat.mod_lt (A 2 5) (by decide : 0<10)
    omega
  have pe3 : A 3 4=9 ∧ L 3 4=1 := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 := r.low 3 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 3 (by decide) 4).2.1
    rw [jp3.1] at hl
    omega
  have hn3 : H 3 3=1 :=
    Rules.large A L H r 3 3 (by decide) (by decide) (by decide) (by rw [pn3.2.2]; decide)
  have p4 : A 4 4=0 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [pe3.1,pe3.2,hn3] at he
    exact he
  have j4 : L 4 3=0 := by
    have hl : L 4 3=(A 4 4+L 4 4)/10 := r.low 4 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 4 (by decide) 4).2.1
    rw [p4] at hl
    omega
  have hn4 : H 4 3=1 :=
    Rules.large A L H r 4 3 (by decide) (by decide) (by decide) (by rw [jp3.2]; decide)
  have n5 : A 5 3=3 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rw [jp3.2,j4,p4,hn4] at he
    exact he
  have hs := s.n5lower
  omega

private theorem seven_predecessor (a n j k : Nat)
    (ha : a=2 ∨ a=11) (hn : n≤18) (hj : j≤1) (hk : k≤1)
    (hl : k=(n+j)/10) (he : 7=(a+k)%10+(n+a/10)%10) :
    n=5 ∨ n=14 := by
  rcases ha with ha | ha
  · have hm : (2+k)%10=2+k := Nat.mod_eq_of_lt (by omega)
    simp only [ha,hm] at he
    have hs := port_low n j k 5 hn hj (by decide) (by decide) hl (by omega)
    omega
  · have hm : (11+k)%10=1+k := by omega
    simp only [ha,hm] at he
    have hs := port_high n j k 6 hn hj (by decide) (by decide) hl (by omega)
    omega

private theorem shallow_seven_predecessor (a n j k : Nat)
    (ha : a=5 ∨ a=14) (hn : n≤18) (hj : j≤1) (hk : k≤1)
    (hl : k=(n+j)/10) (he : 7=(a+k)%10+(n+a/10)%10) :
    n=2 ∨ n=11 := by
  rcases ha with ha | ha
  · have hm : (5+k)%10=5+k := Nat.mod_eq_of_lt (by omega)
    simp only [ha,hm] at he
    have hs := port_low n j k 2 hn hj (by decide) (by decide) hl (by omega)
    omega
  · have hm : (14+k)%10=4+k := by omega
    simp only [ha,hm] at he
    have hs := port_high n j k 3 hn hj (by decide) (by decide) hl (by omega)
    omega

private structure Seven (A L H : Nat → Nat → Nat) : Prop where
  n3 : A 3 3=11
  j3 : L 3 3=0
  n4 : A 4 3=3
  p0 : A 0 4=5 ∨ A 0 4=14
  p1 : A 1 4=7
  e1 : L 1 4=1
  p2 : A 2 4=15
  p3lower : 5≤A 3 4
  p4 : A 4 4=9 ∨ (11≤A 4 4 ∧ A 4 4≤18)
  n5upper : A 5 3≤13
  hn1 : H 1 3=0
  hn2 : H 2 3=1
  hn3 : H 3 3=1
  hn4 : H 4 3=0

private theorem branch_seven
    (A L H : Nat → Nat → Nat) (r : Rules A L H) (p : Prefix A L H)
    (s : Second A L) (n1 : A 1 3=7) (j1 : L 1 3=0) (n2 : A 2 3=14) :
    Seven A L H := by
  have hn1 : H 1 3=0 :=
    Rules.small A L H r 1 3 (by decide) (by decide) (by decide) (by rw [n1]; decide)
  have hn2 : H 2 3=1 :=
    Rules.large A L H r 2 3 (by decide) (by decide) (by decide) (by rw [n2]; decide)
  have n3upper : A 3 3≤14 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hj := (r.bounds 2 (by decide) 3).2.1
    have hm : (14+L 2 3)%10=4+L 2 3 := by omega
    have hb := Nat.mod_lt (A 2 4+H 2 3) (by decide : 0<10)
    rw [n2,hm] at he
    omega
  have nj34 : A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3 := by
    have hs := s.n34
    omega
  have pp2 : A 2 4=6 ∨ A 2 4=15 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 2 3=(A 2 4+L 2 4)/10 := r.low 2 (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 2 (by decide) 4
    have hj := (r.bounds 2 (by decide) 3).2.1
    have hm : (14+L 2 3)%10=4+L 2 3 := by omega
    rw [nj34.1,n2,hn2,hm] at he
    have hs := port_high _ _ _ 7 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
    omega
  have pe12 : (A 1 4=3 ∧ L 1 4=0 ∧ A 2 4=6) ∨
      (A 1 4=7 ∧ L 1 4=1 ∧ A 2 4=15) := by
    have hl : L 1 3=(A 1 4+L 1 4)/10 := r.low 1 (by decide) 3 (by decide) (by decide)
    have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
      r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    rw [j1] at hl
    simp only [hn1,Nat.add_zero] at he
    have hs := low_odd _ _ _ hl he
    have hb := (r.bounds 1 (by decide) 4).2.1
    omega
  have hn0 : H 0 3=A 0 3/10 := by
    have hs : H 0 3=(A 0 3+H 0 2)/10 := r.high 0 (by decide) 3 (by decide) (by decide)
    simpa only [p.h0,Nat.add_zero] using hs
  have pp0 : A 0 4=5 ∨ A 0 4=14 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 0 3=(A 0 4+L 0 4)/10 := r.low 0 (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 0 (by decide) 4
    rw [n1,hn0] at he
    exact seven_predecessor _ _ _ _ s.n0 hb.1 hb.2.1
      (r.bounds 0 (by decide) 3).2.1 hl he
  have p1lower : 4≤A 1 4 :=
    even_lower_five_fourteen _ _ _ _ (r.bounds 0 (by decide) 4).2.1 pp0
      (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have pp12 : A 1 4=7 ∧ L 1 4=1 ∧ A 2 4=15 := by omega
  have p3lower : 5≤A 3 4 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hb := (r.bounds 2 (by decide) 4).2.1
    have hm : (15+L 2 4)%10=5+L 2 4 := by omega
    rw [pp12.2.2,hm] at he
    omega
  have hn3 : H 3 3=1 :=
    Rules.large A L H r 3 3 (by decide) (by decide) (by decide) (by rw [nj34.1]; decide)
  have pp4 : A 4 4=9 ∨ (11≤A 4 4 ∧ A 4 4≤18) := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 := r.low 3 (by decide) 3 (by decide) (by decide)
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [nj34.2.1] at hl
    rw [hn3] at he
    have hs := low_odd_high _ _ _ (r.bounds 3 (by decide) 4).2.1 hl he
    have hb := (r.bounds 4 (by decide) 4).1
    omega
  have hn4 : H 4 3=0 :=
    Rules.small A L H r 4 3 (by decide) (by decide) (by decide) (by rw [nj34.2.2]; decide)
  have n5upper : A 5 3≤13 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hj := (r.bounds 4 (by decide) 3).2.1
    have hm : (3+L 4 3)%10=3+L 4 3 := Nat.mod_eq_of_lt (by omega)
    have hb := Nat.mod_lt (A 4 4) (by decide : 0<10)
    simp only [nj34.2.2,hn4,Nat.add_zero,hm] at he
    omega
  exact ⟨nj34.1,nj34.2.1,nj34.2.2,pp0,pp12.1,pp12.2.1,pp12.2.2,
    p3lower,pp4,n5upper,hn1,hn2,hn3,hn4⟩

private theorem maximal_thirteen (n j k : Nat) (hn : n≤18) (hj : j≤1)
    (hk : k≤1) (hl : k=(n+j)/10)
    (he : 13=(3+k)%10+n%10) : n=9 ∧ j=1 := by
  have hm : (3+k)%10=3+k := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  have hb := Nat.mod_lt n (by decide : 0<10)
  have hk1 : k=1 := by omega
  have hd : n/10≤1 := by omega
  have hsplit := Nat.mod_add_div n 10
  constructor <;> omega

private theorem branch_thirteen_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (s : Second A L) (q : Seven A L H) (n5 : A 5 3=13) :
    False := by
  have jn56 : L 5 3=1 ∧ A 6 3=7 := by
    have hs := s.n56
    omega
  have pe4 : A 4 4=9 ∧ L 4 4=1 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 4 3=(A 4 4+L 4 4)/10 := r.low 4 (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 4 (by decide) 4
    simp only [n5,q.n4,q.hn4,Nat.add_zero] at he
    exact maximal_thirteen _ _ _ hb.1 hb.2.1
      (r.bounds 4 (by decide) 3).2.1 hl he
  have hp4 : H 4 4=0 := by
    have hh : H 4 4=(A 4 4+H 4 3)/10 := r.high 4 (by decide) 4 (by decide) (by decide)
    rw [pe4.1,q.hn4] at hh
    exact hh
  have p5upper : A 5 4≤9 := by
    have he : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
      r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    simp only [pe4.1,pe4.2,hp4,Nat.add_zero] at he
    have hb := Nat.mod_lt (A 4 5) (by decide : 0<10)
    omega
  have pe5 : A 5 4=9 ∧ L 5 4=1 := by
    have hl : L 5 3=(A 5 4+L 5 4)/10 := r.low 5 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 5 (by decide) 4).2.1
    rw [jn56.1] at hl
    omega
  have hn5 : H 5 3=1 :=
    Rules.large A L H r 5 3 (by decide) (by decide) (by decide) (by rw [n5]; decide)
  have p6 : A 6 4=0 := by
    have he : A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 :=
      r.odd 5 (by decide) (by decide) 4 (by decide) (by decide)
    rw [pe5.1,pe5.2,hn5] at he
    exact he
  have j6 : L 6 3=0 := by
    have hl : L 6 3=(A 6 4+L 6 4)/10 := r.low 6 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 6 (by decide) 4).2.1
    rw [p6] at hl
    omega
  have hn6 : H 6 3=0 :=
    Rules.small A L H r 6 3 (by decide) (by decide) (by decide) (by rw [jn56.2]; decide)
  have n7 : A 7 3=7 := by
    have he : A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 :=
      r.even 6 (by decide) (by decide) 3 (by decide) (by decide)
    rw [jn56.2,j6,p6,hn6] at he
    exact he
  have hs := s.n7lower
  omega

private theorem branch_eleven_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (q : Seven A L H) (n5 : A 5 3=11)
    (gap : (A 0 5=2 ∨ A 0 5=11) → A 1 5=11 → L 1 5=0 →
      A 2 5+8≤A 3 5) : False := by
  have p4 : A 4 4=17 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 4 3=(A 4 4+L 4 4)/10 := r.low 4 (by decide) 3 (by decide) (by decide)
    have hb := r.bounds 4 (by decide) 4
    have hj := (r.bounds 4 (by decide) 3).2.1
    have hm : (3+L 4 3)%10=3+L 4 3 := Nat.mod_eq_of_lt (by omega)
    simp only [n5,q.n4,q.hn4,Nat.add_zero,hm] at he
    have hs := port_low _ _ _ 8 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
    have hcases := q.p4
    omega
  have pe3 : A 3 4=8 ∧ L 3 4=0 := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 := r.low 3 (by decide) 3 (by decide) (by decide)
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      r.odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [q.j3] at hl
    rw [p4,q.hn3] at he
    have hs := low_odd_high _ _ _ (r.bounds 3 (by decide) 4).2.1 hl he
    have hk := (r.bounds 3 (by decide) 4).2.1
    omega
  have hp2 : H 2 4=1 :=
    Rules.large A L H r 2 4 (by decide) (by decide) (by decide) (by rw [q.p2]; decide)
  have qq2 : A 2 5=2 ∨ A 2 5=11 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hl : L 2 4=(A 2 5+L 2 5)/10 := r.low 2 (by decide) 4 (by decide) (by decide)
    have hb := r.bounds 2 (by decide) 5
    have hk := (r.bounds 2 (by decide) 4).2.1
    have hm : (15+L 2 4)%10=5+L 2 4 := by omega
    rw [pe3.1,q.p2,hp2,hm] at he
    have hs := port_high _ _ _ 3 hb.1 hb.2.1 (by decide) (by decide) hl (by omega)
    omega
  have hp1 : H 1 4=0 :=
    Rules.small A L H r 1 4 (by decide) (by decide) (by decide) (by rw [q.p1]; decide)
  have qf12 : (A 1 5=11 ∧ L 1 5=0 ∧ A 2 5=2) ∨
      (A 1 5=15 ∧ L 1 5=1 ∧ A 2 5=11) := by
    have hl : L 1 4=(A 1 5+L 1 5)/10 := r.low 1 (by decide) 4 (by decide) (by decide)
    have he : A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 :=
      r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hb := r.bounds 1 (by decide) 5
    rw [q.e1] at hl
    simp only [hp1,Nat.add_zero] at he
    have hs := high_odd_low _ _ _ hb.1 hb.2.1 hl he
    omega
  have hp0 : H 0 4=A 0 4/10 := by
    have hh : H 0 4=(A 0 4+H 0 3)/10 := r.high 0 (by decide) 4 (by decide) (by decide)
    have hb := (r.bounds 0 (by decide) 3).2.2
    rcases q.p0 with h5 | h14
    · rw [h5] at hh ⊢
      omega
    · rw [h14] at hh ⊢
      omega
  have qq0 : A 0 5=2 ∨ A 0 5=11 := by
    have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
      r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hl : L 0 4=(A 0 5+L 0 5)/10 := r.low 0 (by decide) 4 (by decide) (by decide)
    have hb := r.bounds 0 (by decide) 5
    rw [q.p1,hp0] at he
    exact shallow_seven_predecessor _ _ _ _ q.p0 hb.1 hb.2.1
      (r.bounds 0 (by decide) 4).2.1 hl he
  have q1upper : A 1 5≤12 :=
    even_upper_two_eleven _ _ _ _ (r.bounds 0 (by decide) 5).2.1 qq0
      (r.even 0 (by decide) (by decide) 5 (by decide) (by decide))
  have qf : A 1 5=11 ∧ L 1 5=0 ∧ A 2 5=2 := by omega
  have lower := gap qq0 qf.1 qf.2.1
  have upper : A 3 5≤9 := by
    have hl : L 3 4=(A 3 5+L 3 5)/10 := r.low 3 (by decide) 4 (by decide) (by decide)
    rw [pe3.2] at hl
    omega
  rw [qf.2.2] at lower
  omega

private theorem depth_impossible
    (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧ A 8 1=15 ∧ A 9 1=5)
    (inlets : L 0 1=0 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0)
    (gap : (A 0 5=2 ∨ A 0 5=11) → A 1 5=11 → L 1 5=0 →
      A 2 5+8≤A 3 5) : False := by
  have p := actual_prefix A L H r values inlets
  have s := second A L H r p
  rcases s.n12 with ⟨n1,j1,n2⟩ | ⟨n1,j1,n2⟩
  · exact branch_two_impossible A L H r p s n1 j1 n2
  · have q := branch_seven A L H r p s n1 j1 n2
    have hn5 : A 5 3=11 ∨ A 5 3=13 := by
      have hs := s.n56
      have hb := q.n5upper
      omega
    rcases hn5 with h11 | h13
    · exact branch_eleven_impossible A L H r q h11 gap
    · exact branch_thirteen_impossible A L H r s q h13

private theorem actual_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd hd4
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
  · intro i hi he d hd hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs

/-- Ten actual coefficients and nine actual source inlets exclude this branch.
The final row may equal T, and its inlet is unrestricted. -/
theorem no_even_eight_twelve_five_nine_zero_zero_zero_seven_fifteen_five {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=12)
    (hz2 : Fields.column E (t+2) (c-1)=5)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=7)
    (hz8 : Fields.column E (t+8) (c-1)=15)
    (hz9 : Fields.column E (t+9) (c-1)=5)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0)
    (hlow7 : Fields.inlet E (t+7) (c-1)=1)
    (hlow8 : Fields.inlet E (t+8) (c-1)=0) : False := by
  refine depth_impossible
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (actual_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8⟩ ?_
  intro hq0 hq1 hf1
  have hsub : c-4-1=c-5 := by omega
  have hs := EvenLargeGapTurn.even_gap_zero_inlet_bounds E h t (c-4) 2 9
    (by omega) (by omega) heven
    (by
      intro u hu hu3
      have hou := ho u hu (by omega)
      omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [hsub] using hq0)
    (by simpa only [hsub] using hq1)
    (by simpa only [hsub] using hf1)
  simpa only [hsub] using hs.1

/-- The same finite exclusion for the original First228 stream. -/
theorem first228_no_even_eight_twelve_five_nine_zero_zero_zero_seven_fifteen_five
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=12)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=5)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=7)
    (hz8 : SpatialFourRigidity.column Q (t+8) (c-1)=15)
    (hz9 : SpatialFourRigidity.column Q (t+9) (c-1)=5)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=1)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0) : False := by
  exact no_even_eight_twelve_five_nine_zero_zero_zero_seven_fifteen_five
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+9)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8

#print axioms no_even_eight_twelve_five_nine_zero_zero_zero_seven_fifteen_five
#print axioms first228_no_even_eight_twelve_five_nine_zero_zero_zero_seven_fifteen_five
end UniformSixRelaxationProbe.EvenEightTwelveLowZeroTurn
