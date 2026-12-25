import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! New Query16 word [17,16,14,9,0,0,0,7,15,5,11,2],
source lows [1,1,0,1,0,0,0,1,0,1,0]. Accepted twelve-row Rules
and physical bridges are reused. No hidden period is assumed. -/
namespace UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenTwelveTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts
open EvenSeventeenTwelveLowOneTurn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def Values (A : Nat → Nat → Nat) : Prop :=
  A 0 1=17 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
  A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧
  A 8 1=15 ∧ A 9 1=5 ∧ A 10 1=11 ∧ A 11 1=2
def Inlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
  L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧
  L 8 1=0 ∧ L 9 1=1 ∧ L 10 1=0

private theorem high_one (a b q : Nat)
    (ha : 10≤a) (hu : a≤18) (hb : b≤1)
    (he : q=(a+b)/10) : q=1 := by omega
private theorem high_zero (a b q : Nat) (ha : a≤8) (hb : b≤1)
    (he : q=(a+b)/10) : q=0 := by omega
private theorem v_start (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 16=(17+1)%10+(v+1)%10) : v=17 := by omega
private theorem v_two (v k : Nat) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 9=(14+0)%10+(v+1)%10) : v=4 := by omega
private theorem odd_one_four (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 4=(v+k)%10+(v+1)%10) : v=11 ∧ k=1 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem nine_inlet (b : Nat) (hb : b≤1)
    (he : 0=(9+1)%10+(9+b)%10) : b=1 := by omega
private theorem low_zero_value (v k out : Nat)
    (hl : (v+k)/10=0) (he : out=v%10) : v=out := by omega
private theorem odd_one_zero (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : (v+k)/10=1)
    (he : 0=(v+k)%10+(v+1)%10) : v=9 ∧ k=1 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem odd_zero_seven (v k : Nat) (hk : k≤1)
    (hl : (v+k)/10=0)
    (he : 7=(v+k)%10+v%10) : v=3 ∧ k=1 := by omega

private theorem n_zero (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 11=(17+k)%10+(v+1)%10) : v=3 ∨ v=12 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem n_two (v k j : Nat)
    (hv : v≤18) (hk : k≤1) (hj : j≤1)
    (hl : k=(v+j)/10)
    (he : 9=(4+k)%10+v%10) : v=5 ∨ v=14 := by
  have hc : k=0 ∨ k=1 := by omega
  rcases hc with hc | hc <;> rw [hc] at hl he <;> omega
private theorem n_one (v k out : Nat) (hv : v≤18) (hk : k≤1)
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
private theorem n_three (v k out : Nat) (hv : v≤18) (hk : k≤1)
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

theorem stencil_excluded (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Values A) (inlets : Inlets L) : False := by
  rcases values with ⟨a0,a1,a2,a3,a4,a5,a6,a7,_,_,_,_⟩
  rcases inlets with ⟨l0,l1,l2,l3,l4,l5,l6,_,_,_,_⟩
  have h01 : H 0 1=1 := high_one 17 (H 0 0) (H 0 1) (by decide) (by decide) (r.bounds 0 (by decide) 0).2.2 (by simpa only [a0] using (r.high 0 (by decide) 1 (by decide) (by decide)))
  have h11 : H 1 1=1 := high_one 16 (H 1 0) (H 1 1) (by decide) (by decide) (r.bounds 1 (by decide) 0).2.2 (by simpa only [a1] using (r.high 1 (by decide) 1 (by decide) (by decide)))
  have h21 : H 2 1=1 := high_one 14 (H 2 0) (H 2 1) (by decide) (by decide) (r.bounds 2 (by decide) 0).2.2 (by simpa only [a2] using (r.high 2 (by decide) 1 (by decide) (by decide)))
  have h41 : H 4 1=0 := high_zero 0 (H 4 0) (H 4 1) (by decide) (r.bounds 4 (by decide) 0).2.2 (by simpa only [a4] using (r.high 4 (by decide) 1 (by decide) (by decide)))
  have h51 : H 5 1=0 := high_zero 0 (H 5 0) (H 5 1) (by decide) (r.bounds 5 (by decide) 0).2.2 (by simpa only [a5] using (r.high 5 (by decide) 1 (by decide) (by decide)))
  have h61 : H 6 1=0 := high_zero 0 (H 6 0) (H 6 1) (by decide) (r.bounds 6 (by decide) 0).2.2 (by simpa only [a6] using (r.high 6 (by decide) 1 (by decide) (by decide)))
  have v0 : A 0 2=17 := v_start (A 0 2) (L 0 2) (r.bounds 0 (by decide) 2).1 (r.bounds 0 (by decide) 2).2.1 (by simpa only [l0] using (r.low 0 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [a0,a1,l0,h01] using (r.even 0 (by decide) (by decide) 1 (by decide) (by decide)))
  have v2 : A 2 2=4 := v_two (A 2 2) (L 2 2) (r.bounds 2 (by decide) 2).2.1 (by simpa only [l2] using (r.low 2 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [a2,a3,l2,h21] using (r.even 2 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v1,k1⟩ := odd_one_four (A 1 2) (L 1 2) (r.bounds 1 (by decide) 2).1 (r.bounds 1 (by decide) 2).2.1 (by simpa only [l1] using (r.low 1 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v2,h11] using (r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)))
  have h30 : H 3 0=1 := nine_inlet (H 3 0) (r.bounds 3 (by decide) 0).2.2 (by simpa only [a3,a4,l3] using (r.odd 3 (by decide) (by decide) 1 (by decide) (by decide)))
  have h31 : H 3 1=1 := by simpa only [a3,h30] using (r.high 3 (by decide) 1 (by decide) (by decide))
  have v4 : A 4 2=0 := low_zero_value (A 4 2) (L 4 2) 0 (by simpa only [l4] using (r.low 4 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [a4,a5,l4,h41,Nat.zero_add,Nat.add_zero] using (r.even 4 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v3,k3⟩ := odd_one_zero (A 3 2) (L 3 2) (r.bounds 3 (by decide) 2).1 (r.bounds 3 (by decide) 2).2.1 (by simpa only [l3] using (r.low 3 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v4,h31] using (r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)))
  have v6 : A 6 2=7 := low_zero_value (A 6 2) (L 6 2) 7 (by simpa only [l6] using (r.low 6 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [a6,a7,l6,h61,Nat.zero_add,Nat.add_zero] using (r.even 6 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨v5,k5⟩ := odd_zero_seven (A 5 2) (L 5 2) (r.bounds 5 (by decide) 2).2.1 (by simpa only [l5] using (r.low 5 (by decide) 1 (by decide) (by decide)).symm) (by simpa only [v6,h51,Nat.add_zero] using (r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)))
  have h02 : H 0 2=1 := high_one 17 (H 0 1) (H 0 2) (by decide) (by decide) (r.bounds 0 (by decide) 1).2.2 (by simpa only [v0] using (r.high 0 (by decide) 2 (by decide) (by decide)))
  have h12 : H 1 2=1 := high_one 11 (H 1 1) (H 1 2) (by decide) (by decide) (r.bounds 1 (by decide) 1).2.2 (by simpa only [v1] using (r.high 1 (by decide) 2 (by decide) (by decide)))
  have h22 : H 2 2=0 := high_zero 4 (H 2 1) (H 2 2) (by decide) (r.bounds 2 (by decide) 1).2.2 (by simpa only [v2] using (r.high 2 (by decide) 2 (by decide) (by decide)))
  have h42 : H 4 2=0 := high_zero 0 (H 4 1) (H 4 2) (by decide) (r.bounds 4 (by decide) 1).2.2 (by simpa only [v4] using (r.high 4 (by decide) 2 (by decide) (by decide)))
  have h32 : H 3 2=1 := by simpa only [v3,h31] using (r.high 3 (by decide) 2 (by decide) (by decide))
  have nc0 := n_zero (A 0 3) (L 0 2) (L 0 3) (r.bounds 0 (by decide) 3).1 (r.bounds 0 (by decide) 2).2.1 (r.bounds 0 (by decide) 3).2.1 (r.low 0 (by decide) 2 (by decide) (by decide)) (by simpa only [v0,v1,h02] using (r.even 0 (by decide) (by decide) 2 (by decide) (by decide)))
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
  have h03 : H 0 3=(A 0 3+1)/10 := by simpa only [h02] using (r.high 0 (by decide) 3 (by decide) (by decide))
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
    simpa only [p2,r2,h24,Nat.zero_add,Nat.add_zero] using (r.even 2 (by decide) (by decide) 4 (by decide) (by decide))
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

theorem no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=17)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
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
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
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
theorem first228_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=17)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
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
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0)
    (hlow9 : Fields.inlet (edge228 Q) (t+9) (c-1)=1)
    (hlow10 : Fields.inlet (edge228 Q) (t+10) (c-1)=0) : False := by
  exact no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

/-- A fixed rotation complements only this shared finite stencil. -/
theorem fields_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=16)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=14)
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
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=1)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0)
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
theorem first228_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=17)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=16)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=14)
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
    (hlow1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1))=1)
    (hlow2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=0)
    (hlow3 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+3) (c-1))=1)
    (hlow4 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+4) (c-1))=0)
    (hlow5 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+5) (c-1))=0)
    (hlow6 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+6) (c-1))=0)
    (hlow7 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+7) (c-1))=1)
    (hlow8 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+8) (c-1))=0)
    (hlow9 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+9) (c-1))=1)
    (hlow10 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+10) (c-1))=0) : False := by
  exact fields_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+11)) rotation t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

#print axioms stencil_excluded
#print axioms no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms first228_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms fields_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
#print axioms first228_normalized_no_even_seventeen_sixteen_fourteen_nine_zero_zero_zero_seven_fifteen_five_eleven_two
end UniformSixRelaxationProbe.EvenSeventeenSixteenFourteenTwelveTurn
