import P196.UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenSparseInlets

/-! Independent SOURCE-ONLY strengthening of the accepted sparse-inlet exclusion.
Exact accepted source 327780e3409108725d05ae68edfea2ef48f7b971, core a3853ff32434da26e230436975f54e211606c567.
The 118 original rule projections fit a shorter stencil: source rows 0..6,
low depth <= 3, high and updates <= 4.  Rebind the same arithmetic argument
to these weaker premises.  No proof acceptance, monitor modification, or
query execution is asserted. The original source/object remain unchanged. -/
namespace UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenShortStencil
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

structure ShortRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤6 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

abbrev Values (A : Nat → Nat → Nat) : Prop := EvenSeventeenSixteenFourteenSparseInlets.Values A
abbrev Inlets (L : Nat → Nat → Nat) : Prop := EvenSeventeenSixteenFourteenSparseInlets.Inlets L

private theorem high_one (a b q : Nat)
    (ha : 10≤a) (hu : a≤18) (hb : b≤1)
    (he : q=(a+b)/10) : q=1 := by omega
private theorem high_zero (a b q : Nat) (ha : a≤8) (hb : b≤1)
    (he : q=(a+b)/10) : q=0 := by omega
private theorem v_start (v k b : Nat) (_hv : v≤18) (hk : k≤1)
    (hb : b≤1) (hl : b=(v+k)/10)
    (he : 16=(17+b)%10+(v+1)%10) : v=8 ∨ v=17 := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem v_two (v k : Nat) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 9=(14+0)%10+(v+1)%10) : v=4 := by omega
private theorem odd_one_four (v k : Nat) (_hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 4=(v+k)%10+(v+1)%10) : v=11 ∧ k=1 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem nine_inlet (b : Nat) (hb : b≤1)
    (he : 0=(9+1)%10+(9+b)%10) : b=1 := by omega
private theorem low_zero_value (v k out : Nat)
    (hl : (v+k)/10=0) (he : out=v%10) : v=out := by omega
private theorem odd_one_zero (v k : Nat) (_hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 0=(v+k)%10+(v+1)%10) : v=9 ∧ k=1 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem odd_zero_seven (v k : Nat) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 7=(v+k)%10+v%10) : v=3 ∧ k=1 := by omega

private theorem n_zero (start v k j h : Nat)
    (hs : start=8 ∨ start=17) (_hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hh : h=(start+1)/10) (hl : k=(v+j)/10)
    (he : 11=(start+k)%10+(v+h)%10) : v=3 ∨ v=12 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hs with hs | hs <;> rcases hc with hc | hc <;>
    rw [hs,hc] at he <;> rw [hs] at hh <;> rw [hc] at hl <;> omega
private theorem n_two (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 9=(4+k)%10+v%10) : v=5 ∨ v=14 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem n_one (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=5 ∨ out=14) (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) :
    (v=12 ∧ k=0 ∧ out=5) ∨ (v=16 ∧ k=1 ∧ out=14) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hout with ho | ho <;> rcases hc with hc | hc <;>
    rw [ho,hc] at he <;> rw [hc] at hl <;> omega
private theorem n_one_upper (n j p h out : Nat)
    (hn : n=3 ∨ n=12) (hj : j≤1)
    (he : out=(n+j)%10+(p+h)%10) : out≤13 := by
  have hm := Nat.mod_lt (p+h) (show 0<10 by decide)
  have hc : j=0 ∨ j=1 := by omega
  rcases hn with hn | hn <;> rcases hc with hc | hc <;>
    rw [hn,hc] at he <;> omega
private theorem n_four (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 3=k+v%10) : v=3 ∨ v=12 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem n_three (v k out : Nat) (_hv : v≤18) (hk : k≤1)
    (hout : out=3 ∨ out=12) (hl : (v+k)/10=1)
    (he : out=(v+k)%10+(v+1)%10) :
    (v=11 ∧ k=0 ∧ out=3) ∨ (v=15 ∧ k=1 ∧ out=12) := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hout with ho | ho <;> rcases hc with hc | hc <;>
    rw [ho,hc] at he <;> rw [hc] at hl <;> omega
private theorem p_zero (n p r j : Nat)
    (hn : n=3 ∨ n=12) (hp : p≤18) (hr : r≤1) (hj : j≤1)
    (hl : j=(p+r)/10)
    (he : 12=(n+j)%10+(p+(n+1)/10)%10) :
    (p=9 ∧ r=0) ∨ p=18 := by
  have hc : j=0 ∨ j=1 := by omega
  rcases hn with hn | hn <;> rcases hc with hc | hc <;>
    rw [hn,hc] at he <;> rw [hc] at hl <;> omega
private theorem p_one_lower (p r q h out : Nat)
    (hp : (p=9 ∧ r=0) ∨ p=18) (hr : r≤1)
    (he : out=(p+r)%10+(q+h)%10) : 8≤out := by
  rcases hp with ⟨hp,hr0⟩ | hp
  · rw [hp,hr0] at he
    omega
  · have hc : r=0 ∨ r=1 := by omega
    rcases hc with hc | hc <;> rw [hp,hc] at he <;> omega
private theorem p_two (v k out : Nat) (hlow : 8≤v) (hup : v≤9)
    (hk : k≤1) (hl : (v+k)/10=0)
    (he : out=(v+k)%10+(v+1)%10) : out=9 ∨ out=17 ∨ out=18 := by
  have hv : v=8 ∨ v=9 := by omega
  have hc : k=0 ∨ k=1 := by omega
  rcases hv with hv | hv <;> rcases hc with hc | hc <;>
    rw [hv,hc] at hl he <;> omega
private theorem p_two_selected (p r j out : Nat)
    (hp : p=9 ∨ p=17 ∨ p=18) (hr : r≤1) (hj : j≤1)
    (ho : out=11 ∨ out=15) (hl : j=(p+r)/10)
    (he : out=(5+j)%10+p%10) : p=9 ∧ r=1 ∧ j=1 ∧ out=15 := by
  have hc : j=0 ∨ j=1 := by omega
  rcases hp with hp | hp | hp <;> rcases hc with hc | hc <;>
    rw [hp,hc] at he <;> rw [hp,hc] at hl <;> omega
private theorem ceiling_nine (v k : Nat) (hv : v≤9) (hk : k≤1)
    (hl : (v+k)/10=1) : v=9 ∧ k=1 := by omega

private theorem port_mod (k : Nat) (hk : k≤1) : k%10=k :=
  Nat.mod_eq_of_lt (by omega)

theorem stencil_excluded (A L H : Nat → Nat → Nat) (r : ShortRules A L H)
    (values : Values A) (inlets : Inlets L) : False := by
  rcases values with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  rcases inlets with ⟨l2,l6⟩
  have l1 : L 1 1=1 := by
    have he : 14=(16+L 1 1)%10+(16+H 1 0)%10 := by
      simpa only [a1,a2] using (r.odd 1 (by decide) (by decide) 1 (by decide) (by decide))
    have hb := (r.bounds 1 (by decide) 1).2.1
    have hh := (r.bounds 1 (by decide) 0).2.2
    omega
  have l3 : L 3 1=1 := by
    have he : 0=(9+L 3 1)%10+(9+H 3 0)%10 := by
      simpa only [a3,a4] using (r.odd 3 (by decide) (by decide) 1 (by decide) (by decide))
    have hb := (r.bounds 3 (by decide) 1).2.1
    have hh := (r.bounds 3 (by decide) 0).2.2
    omega
  have l4 : L 4 1=0 := by
    have he : 0=(0+L 4 1)%10+(A 4 2+H 4 1)%10 := by
      simpa only [a4,a5] using (r.even 4 (by decide) (by decide) 1 (by decide) (by decide))
    have hb := (r.bounds 4 (by decide) 1).2.1
    omega
  have l5 : L 5 1=0 := by
    have he : 0=(0+L 5 1)%10+(0+H 5 0)%10 := by
      simpa only [a5,a6] using (r.odd 5 (by decide) (by decide) 1 (by decide) (by decide))
    have hb := (r.bounds 5 (by decide) 1).2.1
    have hh := (r.bounds 5 (by decide) 0).2.2
    omega
  have h01 : H 0 1=1 := high_one 17 (H 0 0) (H 0 1) (by decide) (by decide) (r.bounds 0 (by decide) 0).2.2 (by simpa only [a0] using (r.high 0 (by decide) 1 (by decide) (by decide)))
  have h11 : H 1 1=1 := high_one 16 (H 1 0) (H 1 1) (by decide) (by decide) (r.bounds 1 (by decide) 0).2.2 (by simpa only [a1] using (r.high 1 (by decide) 1 (by decide) (by decide)))
  have h21 : H 2 1=1 := high_one 14 (H 2 0) (H 2 1) (by decide) (by decide) (r.bounds 2 (by decide) 0).2.2 (by simpa only [a2] using (r.high 2 (by decide) 1 (by decide) (by decide)))
  have h41 : H 4 1=0 := high_zero 0 (H 4 0) (H 4 1) (by decide) (r.bounds 4 (by decide) 0).2.2 (by simpa only [a4] using (r.high 4 (by decide) 1 (by decide) (by decide)))
  have h51 : H 5 1=0 := high_zero 0 (H 5 0) (H 5 1) (by decide) (r.bounds 5 (by decide) 0).2.2 (by simpa only [a5] using (r.high 5 (by decide) 1 (by decide) (by decide)))
  have h61 : H 6 1=0 := high_zero 0 (H 6 0) (H 6 1) (by decide) (r.bounds 6 (by decide) 0).2.2 (by simpa only [a6] using (r.high 6 (by decide) 1 (by decide) (by decide)))
  have v0 : A 0 2=8 ∨ A 0 2=17 :=
    v_start (A 0 2) (L 0 2) (L 0 1)
      (r.bounds 0 (by decide) 2).1 (r.bounds 0 (by decide) 2).2.1
      (r.bounds 0 (by decide) 1).2.1 (r.low 0 (by decide) 1 (by decide) (by decide))
      (by simpa only [a0,a1,h01] using (r.even 0 (by decide) (by decide) 1 (by decide) (by decide)))
  have v2 : A 2 2=4 := v_two (A 2 2) (L 2 2) (r.bounds 2 (by decide) 2).2.1 (by simpa only [l2] using (r.low 2 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [a2,a3,l2,h21] using (r.even 2 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v1,k1⟩ := odd_one_four (A 1 2) (L 1 2) (r.bounds 1 (by decide) 2).1 (r.bounds 1 (by decide) 2).2.1 (by simpa only [l1] using (r.low 1 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v2,h11] using (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)))
  have h30 : H 3 0=1 := nine_inlet (H 3 0) (r.bounds 3 (by decide) 0).2.2 (by simpa only [a3,a4,l3] using (r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)))
  have h31 : H 3 1=1 := by simpa only [a3,h30] using (r.high 3 (by decide) 1 (by decide) (by decide))
  have v4 : A 4 2=0 := low_zero_value (A 4 2) (L 4 2) 0 (by simpa only [l4] using (r.low 4 (by decide) 1 (by decide) (by decide)).symm) (by simpa [a4,a5,l4,h41,Nat.zero_add,Nat.add_zero] using (r.even 4 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v3,k3⟩ := odd_one_zero (A 3 2) (L 3 2) (r.bounds 3 (by decide) 2).1 (r.bounds 3 (by decide) 2).2.1 (by simpa only [l3] using (r.low 3 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v4,h31] using (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)))
  have v6 : A 6 2=7 := low_zero_value (A 6 2) (L 6 2) 7 (by simpa only [l6] using (r.low 6 (by decide) 1 (by decide) (by decide)).symm) (by simpa [a6,a7,l6,h61,Nat.zero_add,Nat.add_zero] using (r.even 6 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v5,k5⟩ := odd_zero_seven (A 5 2) (L 5 2) (r.bounds 5 (by decide) 2).2.1 (by simpa only [l5] using (r.low 5 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v6,h51,Nat.add_zero] using (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)))
  have h02 : H 0 2=(A 0 2+1)/10 := by
    simpa only [h01] using (r.high 0 (by decide) 2 (by decide) (by decide))
  have h12 : H 1 2=1 := high_one 11 (H 1 1) (H 1 2) (by decide) (by decide) (r.bounds 1 (by decide) 1).2.2 (by simpa only [v1] using (r.high 1 (by decide) 2 (by decide) (by decide)))
  have h22 : H 2 2=0 := high_zero 4 (H 2 1) (H 2 2) (by decide) (r.bounds 2 (by decide) 1).2.2 (by simpa only [v2] using (r.high 2 (by decide) 2 (by decide) (by decide)))
  have h42 : H 4 2=0 := high_zero 0 (H 4 1) (H 4 2) (by decide) (r.bounds 4 (by decide) 1).2.2 (by simpa only [v4] using (r.high 4 (by decide) 2 (by decide) (by decide)))
  have h32 : H 3 2=1 := by simpa only [v3,h31] using (r.high 3 (by decide) 2 (by decide) (by decide))
  have nc0 := n_zero (A 0 2) (A 0 3) (L 0 2) (L 0 3) (H 0 2) v0
    (r.bounds 0 (by decide) 3).1 (r.bounds 0 (by decide) 2).2.1
    (r.bounds 0 (by decide) 3).2.1 h02 (r.low 0 (by decide) 2 (by decide) (by decide))
    (by simpa only [v1] using (r.even 0 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc2 := n_two (A 2 3) (L 2 2) (L 2 3) (r.bounds 2 (by decide) 3).1 (r.bounds 2 (by decide) 2).2.1 (r.bounds 2 (by decide) 3).2.1 (r.low 2 (by decide) 2 (by decide) (by decide)) (by simpa only [v2,v3,h22,Nat.add_zero] using (r.even 2 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc1 := n_one (A 1 3) (L 1 3) (A 2 3) (r.bounds 1 (by decide) 3).1 (r.bounds 1 (by decide) 3).2.1 nc2 (by simpa only [k1] using (r.low 1 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [h12] using (r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)))
  have nu1 := n_one_upper (A 0 3) (L 0 3) (A 0 4) (H 0 3) (A 1 3) nc0 (r.bounds 0 (by decide) 3).2.1 (r.even 0 (by decide) (by decide) 3 (by decide) (by decide))
  have nn1 : A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5 := by
    rcases nc1 with hc | ⟨hn,_,_⟩
    · exact hc
    · omega
  rcases nn1 with ⟨n1,j1,n2⟩
  have nc4 := n_four (A 4 3) (L 4 2) (L 4 3) (r.bounds 4 (by decide) 3).1 (r.bounds 4 (by decide) 2).2.1 (r.bounds 4 (by decide) 3).2.1 (r.low 4 (by decide) 2 (by decide) (by decide)) (by simpa only [v4,v5,h42,Nat.zero_add,Nat.add_zero,port_mod (L 4 2) (r.bounds 4 (by decide) 2).2.1] using (r.even 4 (by decide) (by decide) 2 (by decide) (by decide)))
  have nc3 := n_three (A 3 3) (L 3 3) (A 4 3) (r.bounds 3 (by decide) 3).1 (r.bounds 3 (by decide) 3).2.1 nc4 (by simpa only [k3] using (r.low 3 (by decide) 2 (by decide) (by decide)).symm) (by simpa only [h32] using (r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)))
  have hp1u : A 1 4≤9 := by
    have hp : L 1 3=(A 1 4+L 1 4)/10 := r.low 1 (by decide) 3 (by decide) (by decide)
    rw [j1] at hp
    omega
  have h03 : H 0 3=(A 0 3+1)/10 := by
    have he : H 0 3=(A 0 3+H 0 2)/10 := r.high 0 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 0 (by decide) 2).2.2
    rcases nc0 with hn | hn <;> rw [hn] at he ⊢ <;> omega
  have pc0 := p_zero (A 0 3) (A 0 4) (L 0 4) (L 0 3) nc0 (r.bounds 0 (by decide) 4).1 (r.bounds 0 (by decide) 4).2.1 (r.bounds 0 (by decide) 3).2.1 (r.low 0 (by decide) 3 (by decide) (by decide)) (by simpa only [n1,h03] using (r.even 0 (by decide) (by decide) 3 (by decide) (by decide)))
  have hp1l := p_one_lower (A 0 4) (L 0 4) (A 0 5) (H 0 4) (A 1 4) pc0 (r.bounds 0 (by decide) 4).2.1 (r.even 0 (by decide) (by decide) 4 (by decide) (by decide))
  have h13 : H 1 3=1 := high_one 12 (H 1 2) (H 1 3) (by decide) (by decide) (r.bounds 1 (by decide) 2).2.2 (by simpa only [n1] using (r.high 1 (by decide) 3 (by decide) (by decide)))
  have h23 : H 2 3=0 := high_zero 5 (H 2 2) (H 2 3) (by decide) (r.bounds 2 (by decide) 2).2.2 (by simpa only [n2] using (r.high 2 (by decide) 3 (by decide) (by decide)))
  have pc2 := p_two (A 1 4) (L 1 4) (A 2 4) hp1l hp1u (r.bounds 1 (by decide) 4).2.1 (by simpa only [j1] using (r.low 1 (by decide) 3 (by decide) (by decide)).symm) (by simpa only [h13] using (r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)))
  have hn3cases : A 3 3=11 ∨ A 3 3=15 := by
    rcases nc3 with ⟨hn,_,_⟩ | ⟨hn,_,_⟩
    · exact Or.inl hn
    · exact Or.inr hn
  obtain ⟨p2,r2,_j2,n3⟩ := p_two_selected (A 2 4) (L 2 4) (L 2 3) (A 3 3) pc2 (r.bounds 2 (by decide) 4).2.1 (r.bounds 2 (by decide) 3).2.1 hn3cases (r.low 2 (by decide) 3 (by decide) (by decide)) (by simpa only [n2,h23,Nat.add_zero] using (r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
  have nn3 : L 3 3=1 ∧ A 4 3=12 := by
    rcases nc3 with ⟨hn,_,_⟩ | ⟨_,hj,ho⟩
    · omega
    · exact ⟨hj,ho⟩
  rcases nn3 with ⟨j3,n4⟩
  have h24 : H 2 4=0 := by simpa only [p2,h23] using (r.high 2 (by decide) 4 (by decide) (by decide))
  have ep3 : A 3 4=(A 2 5)%10 := by
    simpa [p2,r2,h24,Nat.zero_add,Nat.add_zero] using (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
  have hp3u : A 3 4≤9 := by
    have hm := Nat.mod_lt (A 2 5) (show 0<10 by decide)
    omega
  obtain ⟨p3,r3⟩ := ceiling_nine (A 3 4) (L 3 4) hp3u (r.bounds 3 (by decide) 4).2.1 (by simpa only [j3] using (r.low 3 (by decide) 3 (by decide) (by decide)).symm)
  have h33 : H 3 3=1 := high_one 15 (H 3 2) (H 3 3) (by decide) (by decide) (r.bounds 3 (by decide) 2).2.2 (by simpa only [n3] using (r.high 3 (by decide) 3 (by decide) (by decide)))
  have p4 : A 4 4=0 := by simpa only [p3,r3,h33] using (r.odd 3 (by decide) (by decide) 4 (by decide) (by decide))
  have j4 : L 4 3=0 := by
    have hl : L 4 3=(A 4 4+L 4 4)/10 := r.low 4 (by decide) 3 (by decide) (by decide)
    have hb := (r.bounds 4 (by decide) 4).2.1
    rw [p4] at hl
    omega
  have h43 : H 4 3=1 := high_one 12 (H 4 2) (H 4 3) (by decide) (by decide) (r.bounds 4 (by decide) 2).2.2 (by simpa only [n4] using (r.high 4 (by decide) 3 (by decide) (by decide)))
  have n5 : A 5 3=3 := by simpa only [n4,j4,p4,h43] using (r.even 4 (by decide) (by decide) 3 (by decide) (by decide))
  have contra : L 5 2=(A 5 3+L 5 3)/10 := r.low 5 (by decide) 2 (by decide) (by decide)
  have hb := (r.bounds 5 (by decide) 3).2.1
  rw [k5,n5] at contra
  omega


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
stencil. No bound on the final target coefficient or inlet is requested. -/
theorem short_complement_rules (A L H : Nat → Nat → Nat) (r : ShortRules A L H) :
    ShortRules (fun i d => 18-A i d) (fun i d => 1-L i d)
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
    have hi6 : i≤6 := Nat.le_trans hi (by decide)
    have hb := r.bounds i hi6 d
    have hh := (r.bounds i hi6 (d-1)).2.2
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hb.1 hh
      (r.odd i hi he d hd hd4)

/-- Fixed clock rotation changes only the local coefficient and port
readouts. Absolute even/odd update parity is unchanged. -/
theorem short_normalized_rules (A L H : Nat → Nat → Nat) (r : ShortRules A L H)
    (rotation : Nat) :
    ShortRules (fun i d => normalizeCoefficient rotation (A i d))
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
    exact short_complement_rules A L H r


theorem short_fields_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c) :
    ShortRules (fun i d => Fields.column E (t+i) (c-d))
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


theorem fields_prefix_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=17)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=7)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  exact stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (short_fields_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
    ⟨hlow2,hlow6⟩

/-- The same finite statement for the original First228 stream. -/
theorem first228_prefix_excluded
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=17)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=7)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact fields_prefix_excluded
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    hlow2 hlow6

/-- A fixed rotation complements only this shared finite stencil. -/
theorem fields_normalized_prefix_excluded {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=16)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=14)
    (hz3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=9)
    (hz4 : normalizeCoefficient rotation (Fields.column E (t+4) (c-1))=0)
    (hz5 : normalizeCoefficient rotation (Fields.column E (t+5) (c-1))=0)
    (hz6 : normalizeCoefficient rotation (Fields.column E (t+6) (c-1))=0)
    (hz7 : normalizeCoefficient rotation (Fields.column E (t+7) (c-1))=7)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet E (t+6) (c-1))=0) : False := by
  have rr := short_normalized_rules
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (short_fields_rules E h t c ht hc heven ho) rotation
  exact stencil_excluded _ _ _ rr
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
    ⟨hlow2,hlow6⟩

/-- Genuine First228 specialization of the normalized finite exclusion. -/
theorem first228_normalized_prefix_excluded
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=16)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=14)
    (hz3 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1))=9)
    (hz4 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1))=0)
    (hz5 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+5) (c-1))=0)
    (hz6 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+6) (c-1))=0)
    (hz7 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+7) (c-1))=7)
    (hlow2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+6) (c-1))=0) : False := by
  exact fields_normalized_prefix_excluded
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+7)) rotation t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    hlow2 hlow6

#print axioms stencil_excluded
#print axioms fields_prefix_excluded
#print axioms first228_prefix_excluded
#print axioms fields_normalized_prefix_excluded
#print axioms first228_normalized_prefix_excluded
end UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenShortStencil
