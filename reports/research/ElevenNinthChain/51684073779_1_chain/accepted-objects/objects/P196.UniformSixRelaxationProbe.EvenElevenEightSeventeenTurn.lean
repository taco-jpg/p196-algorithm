import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! A finite actual-column obstruction for the six-row prefix
11,8,17,12,5,9 with source low inlets0,1,0,0,1.
All inward values and carries belong to one actual stream. The fifth inward
coefficient is read only inside a nonnegative remainder. No periodicity,
uniform right boundary, graph coverage or realization converse is assumed. -/
namespace UniformSixRelaxationProbe.EvenElevenEightSeventeenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem quotient_zero (a h q : Nat)
    (ha : a≤8) (hh : h≤1) (hq : q=(a+h)/10) : q=0 := by
  have hs : a+h<10 := by omega
  rw [Nat.div_eq_of_lt hs] at hq
  exact hq

private theorem quotient_one (a h q : Nat)
    (ha : 10≤a) (hb : a≤18) (hh : h≤1)
    (hq : q=(a+h)/10) : q=1 := by
  omega

private theorem low_sum_lt (a k : Nat)
    (hq : 0=(a+k)/10) : a+k<10 :=
  Nat.lt_of_div_eq_zero (by decide) hq.symm

private theorem zero_low_positive_digit (v k d : Nat)
    (hl : 0=(v+k)/10) (hm : (v+1)%10=d) (hd : 0<d) :
    v+1=d := by
  have hs := low_sum_lt v k hl
  by_cases hv : v=9
  · rw [hv] at hm
    change 0=d at hm
    omega
  · have hvsmall : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt hvsmall] at hm
    exact hm

private theorem first_v (v k : Nat)
    (hl : 0=(v+k)/10)
    (he : 8=(11+0)%10+(v+1)%10) : v=6 := by
  change 8=1+(v+1)%10 at he
  have hm : (v+1)%10=7 := by omega
  have hs := zero_low_positive_digit v k 7 hl hm (by decide)
  omega

private theorem third_v (v k : Nat)
    (hl : 0=(v+k)/10)
    (he : 12=(17+0)%10+(v+1)%10) : v=4 := by
  change 12=7+(v+1)%10 at he
  have hm : (v+1)%10=5 := by omega
  have hs := zero_low_positive_digit v k 5 hl hm (by decide)
  omega

private theorem fifth_v (v k : Nat) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (he : 9=(5+1)%10+(v+0)%10) : v=13 := by
  change 9=6+v%10 at he
  have hm : v%10=3 := by omega
  by_cases hv : v<10
  · rw [Nat.mod_eq_of_lt hv] at hm
    have hs : v+k<10 := by omega
    rw [Nat.div_eq_of_lt hs] at hl
    omega
  · have hb : v<20 := by omega
    have hq : v/10=1 := by omega
    have hs := Nat.mod_add_div v 10
    rw [hm,hq] at hs
    omega

private theorem second_v (v k : Nat) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (he : 4=(v+k)%10+v%10) : v=12 ∧ k=0 := by
  have hlo : 10≤v+k := by omega
  have hhi : v+k<20 := by omega
  by_cases hv : v<10
  · have hv9 : v=9 := by omega
    have hk1 : k=1 := by omega
    rw [hv9,hk1] at he
    change 4=9 at he
    omega
  · have hq : v/10=1 := by omega
    have hs := Nat.mod_add_div (v+k) 10
    have hvsum := Nat.mod_add_div v 10
    rw [←hl] at hs
    rw [hq] at hvsum
    constructor <;> omega

private theorem fourth_v (v k : Nat) (hk : k≤1)
    (hl : 0=(v+k)/10)
    (he : 13=(v+k)%10+(v+1)%10) : v=6 ∧ k=0 := by
  have hs := low_sum_lt v k hl
  rw [Nat.mod_eq_of_lt hs] at he
  by_cases hv : v=9
  · have hk0 : k=0 := by omega
    rw [hv,hk0] at he
    change 13=9 at he
    omega
  · have hvsmall : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt hvsmall] at he
    constructor <;> omega

private theorem carry_digit_options (n j k d : Nat)
    (hn : n≤18) (hj : j≤1) (hd : d≤8)
    (hk : k=(n+j)/10) (he : d=k+n%10) :
    n=d ∨ n=d+9 := by
  by_cases hsmall : n<10
  · rw [Nat.mod_eq_of_lt hsmall] at he
    by_cases hn9 : n=9
    · omega
    · have hsum : n+j<10 := by omega
      rw [Nat.div_eq_of_lt hsum] at hk
      left
      omega
  · have hq : n/10=1 := by omega
    have hqj : (n+j)/10=1 := by omega
    have hs := Nat.mod_add_div n 10
    rw [hq] at hs
    rw [hqj] at hk
    right
    omega

private theorem first_n_options (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hk : k=(n+j)/10)
    (he : 12=(6+k)%10+(n+0)%10) : n=6 ∨ n=15 := by
  have hkb : k≤1 := by omega
  have hsmall : 6+k<10 := by omega
  change 12=(6+k)%10+n%10 at he
  rw [Nat.mod_eq_of_lt hsmall] at he
  have hd : 6=k+n%10 := by omega
  exact carry_digit_options n j k 6 hn hj (by decide) hk hd

private theorem third_n_options (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hk : k=(n+j)/10)
    (he : 6=(4+k)%10+(n+0)%10) : n=2 ∨ n=11 := by
  have hkb : k≤1 := by omega
  have hsmall : 4+k<10 := by omega
  change 6=(4+k)%10+n%10 at he
  rw [Nat.mod_eq_of_lt hsmall] at he
  have hd : 2=k+n%10 := by omega
  exact carry_digit_options n j k 2 hn hj (by decide) hk hd

private theorem middle_n_options (n j n2 : Nat) (hj : j≤1)
    (hl : 0=(n+j)/10) (hn2 : n2=2 ∨ n2=11)
    (he : n2=(n+j)%10+(n+1)%10) :
    (n=0 ∧ j=1 ∧ n2=2) ∨ (n=5 ∧ j=0 ∧ n2=11) := by
  have hs := low_sum_lt n j hl
  rw [Nat.mod_eq_of_lt hs] at he
  by_cases hn9 : n=9
  · have hj0 : j=0 := by omega
    rw [hn9,hj0] at he
    change n2=9 at he
    omega
  · have hsmall : n+1<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    rcases hn2 with h2 | h11
    · left
      exact ⟨by omega,by omega,h2⟩
    · right
      exact ⟨by omega,by omega,h11⟩

private theorem zero_low_zero_digit (p r : Nat)
    (hl : 0=(p+r)/10) (hm : (p+1)%10=0) : p=9 ∧ r=0 := by
  have hs := low_sum_lt p r hl
  by_cases hp9 : p=9
  · exact ⟨hp9,by omega⟩
  · have hsmall : p+1<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at hm
    omega

private theorem first_np_forced (n0 j0 p0 r0 n1 q0 : Nat)
    (hn0 : n0=6 ∨ n0=15) (hj0 : j0≤1) (hn1 : n1≤5)
    (hl : j0=(p0+r0)/10) (hq : q0=n0/10)
    (he : n1=(n0+j0)%10+(p0+q0)%10) :
    n0=15 ∧ n1=5 ∧ j0=0 ∧ p0=9 ∧ r0=0 := by
  rcases hn0 with h6 | h15
  · have hsmall : n0+j0<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    omega
  · have hdiv : (n0+j0)/10=1 := by omega
    have hsum := Nat.mod_add_div (n0+j0) 10
    rw [hdiv] at hsum
    have hmod : (n0+j0)%10=5+j0 := by omega
    rw [hmod] at he
    have hjzero : j0=0 := by omega
    have hn5 : n1=5 := by omega
    have hqone : q0=1 := by
      rw [h15] at hq
      exact hq
    rw [hqone] at he
    have hpmod : (p0+1)%10=0 := by omega
    have hlow : 0=(p0+r0)/10 := by simpa only [hjzero] using hl
    obtain ⟨hp9,hr0⟩ := zero_low_zero_digit p0 r0 hlow hpmod
    exact ⟨h15,hn5,hjzero,hp9,hr0⟩

private theorem middle_n_resolved (n j n2 : Nat)
    (h : (n=0 ∧ j=1 ∧ n2=2) ∨ (n=5 ∧ j=0 ∧ n2=11))
    (hn : n=5) : j=0 ∧ n2=11 := by
  rcases h with h0 | h5
  · omega
  · exact h5.2

private theorem second_p_forced (p r q h : Nat)
    (hl : 0=(p+r)/10)
    (he : p=9+(q+h)%10) : p=9 ∧ r=0 := by
  have hs := low_sum_lt p r hl
  constructor <;> omega

private theorem final_low_contradiction (j : Nat)
    (hl : 0=(11+j)/10) : False := by
  omega

/-- Source rows0..4 share all actual columns. Depth5 is only read by
the even update at depth4; no value is prescribed for that coefficient. -/
private structure ScalarRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i<5 → ∀ d, d≤4 →
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i<5 → ∀ d, 1≤d → d≤3 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i<5 → ∀ d, 1≤d → d≤3 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i<5 → i%2=0 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i<5 → i%2=1 → ∀ d, 1≤d → d≤4 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem actual_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c) :
    ScalarRules
      (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d _hd
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd1 hd3
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd1 hd3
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

private theorem depth_impossible (A L H : Nat → Nat → Nat)
    (r : ScalarRules A L H)
    (values : A 0 1=11 ∧ A 1 1=8 ∧ A 2 1=17 ∧
      A 3 1=12 ∧ A 4 1=5 ∧ A 5 1=9)
    (inlets : L 0 1=0 ∧ L 1 1=1 ∧ L 2 1=0 ∧
      L 3 1=0 ∧ L 4 1=1) : False := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4⟩

  have hw0raw : H 0 1=(A 0 1+H 0 0)/10 :=
    r.high 0 (by decide) 1 (by decide) (by decide)
  have hw0eq : H 0 1=(11+H 0 0)/10 := by
    simpa only [w0] using hw0raw
  have hw0 : H 0 1=1 := quotient_one 11 (H 0 0) (H 0 1)
    (by decide) (by decide) (r.bounds 0 (by decide) 0 (by decide)).2.2 hw0eq
  have hw1raw : H 1 1=(A 1 1+H 1 0)/10 :=
    r.high 1 (by decide) 1 (by decide) (by decide)
  have hw1eq : H 1 1=(8+H 1 0)/10 := by
    simpa only [w1] using hw1raw
  have hw1 : H 1 1=0 := quotient_zero 8 (H 1 0) (H 1 1)
    (by decide) (r.bounds 1 (by decide) 0 (by decide)).2.2 hw1eq
  have hw2raw : H 2 1=(A 2 1+H 2 0)/10 :=
    r.high 2 (by decide) 1 (by decide) (by decide)
  have hw2eq : H 2 1=(17+H 2 0)/10 := by
    simpa only [w2] using hw2raw
  have hw2 : H 2 1=1 := quotient_one 17 (H 2 0) (H 2 1)
    (by decide) (by decide) (r.bounds 2 (by decide) 0 (by decide)).2.2 hw2eq
  have hw3raw : H 3 1=(A 3 1+H 3 0)/10 :=
    r.high 3 (by decide) 1 (by decide) (by decide)
  have hw3eq : H 3 1=(12+H 3 0)/10 := by
    simpa only [w3] using hw3raw
  have hw3 : H 3 1=1 := quotient_one 12 (H 3 0) (H 3 1)
    (by decide) (by decide) (r.bounds 3 (by decide) 0 (by decide)).2.2 hw3eq
  have hw4raw : H 4 1=(A 4 1+H 4 0)/10 :=
    r.high 4 (by decide) 1 (by decide) (by decide)
  have hw4eq : H 4 1=(5+H 4 0)/10 := by
    simpa only [w4] using hw4raw
  have hw4 : H 4 1=0 := quotient_zero 5 (H 4 0) (H 4 1)
    (by decide) (r.bounds 4 (by decide) 0 (by decide)).2.2 hw4eq

  have lo0raw : L 0 1=(A 0 2+L 0 2)/10 :=
    r.low 0 (by decide) 1 (by decide) (by decide)
  have lo0 : 0=(A 0 2+L 0 2)/10 := by simpa only [b0] using lo0raw
  have lo1raw : L 1 1=(A 1 2+L 1 2)/10 :=
    r.low 1 (by decide) 1 (by decide) (by decide)
  have lo1 : 1=(A 1 2+L 1 2)/10 := by simpa only [b1] using lo1raw
  have lo2raw : L 2 1=(A 2 2+L 2 2)/10 :=
    r.low 2 (by decide) 1 (by decide) (by decide)
  have lo2 : 0=(A 2 2+L 2 2)/10 := by simpa only [b2] using lo2raw
  have lo3raw : L 3 1=(A 3 2+L 3 2)/10 :=
    r.low 3 (by decide) 1 (by decide) (by decide)
  have lo3 : 0=(A 3 2+L 3 2)/10 := by simpa only [b3] using lo3raw
  have lo4raw : L 4 1=(A 4 2+L 4 2)/10 :=
    r.low 4 (by decide) 1 (by decide) (by decide)
  have lo4 : 1=(A 4 2+L 4 2)/10 := by simpa only [b4] using lo4raw

  have ew0 : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
    r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
  have ve0 : 8=(11+0)%10+(A 0 2+1)%10 := by
    simpa only [w0,w1,b0,hw0] using ew0
  have v0 : A 0 2=6 := first_v (A 0 2) (L 0 2) lo0 ve0
  have ew2 : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
    r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
  have ve2 : 12=(17+0)%10+(A 2 2+1)%10 := by
    simpa only [w2,w3,b2,hw2] using ew2
  have v2 : A 2 2=4 := third_v (A 2 2) (L 2 2) lo2 ve2
  have ew4 : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
    r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
  have ve4 : 9=(5+1)%10+(A 4 2+0)%10 := by
    simpa only [w4,w5,b4,hw4] using ew4
  have v4 : A 4 2=13 := fifth_v (A 4 2) (L 4 2)
    (r.bounds 4 (by decide) 2 (by decide)).2.1 lo4 ve4

  have ov1 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
    r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
  have voe1 : 4=(A 1 2+L 1 2)%10+A 1 2%10 := by
    simpa only [v2,hw1,Nat.add_zero] using ov1
  obtain ⟨v1,k1⟩ := second_v (A 1 2) (L 1 2)
    (r.bounds 1 (by decide) 2 (by decide)).2.1 lo1 voe1
  have ov3 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
    r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
  have voe3 : 13=(A 3 2+L 3 2)%10+(A 3 2+1)%10 := by
    simpa only [v4,hw3] using ov3
  obtain ⟨v3,k3⟩ := fourth_v (A 3 2) (L 3 2)
    (r.bounds 3 (by decide) 2 (by decide)).2.1 lo3 voe3

  have hv0raw : H 0 2=(A 0 2+H 0 1)/10 :=
    r.high 0 (by decide) 2 (by decide) (by decide)
  have hv0eq : H 0 2=(6+1)/10 := by
    simpa only [v0,hw0] using hv0raw
  have hV0 : H 0 2=0 := quotient_zero 6 1 (H 0 2)
    (by decide) (by decide) hv0eq
  have hv1raw : H 1 2=(A 1 2+H 1 1)/10 :=
    r.high 1 (by decide) 2 (by decide) (by decide)
  have hv1eq : H 1 2=(12+0)/10 := by
    simpa only [v1,hw1] using hv1raw
  have hV1 : H 1 2=1 := quotient_one 12 0 (H 1 2)
    (by decide) (by decide) (by decide) hv1eq
  have hv2raw : H 2 2=(A 2 2+H 2 1)/10 :=
    r.high 2 (by decide) 2 (by decide) (by decide)
  have hv2eq : H 2 2=(4+1)/10 := by
    simpa only [v2,hw2] using hv2raw
  have hV2 : H 2 2=0 := quotient_zero 4 1 (H 2 2)
    (by decide) (by decide) hv2eq

  have lk0 : L 0 2=(A 0 3+L 0 3)/10 :=
    r.low 0 (by decide) 2 (by decide) (by decide)
  have ev0 : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
    r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
  have ne0 : 12=(6+L 0 2)%10+(A 0 3+0)%10 := by
    simpa only [v0,v1,hV0] using ev0
  have n0choices : A 0 3=6 ∨ A 0 3=15 :=
    first_n_options (A 0 3) (L 0 3) (L 0 2)
      (r.bounds 0 (by decide) 3 (by decide)).1
      (r.bounds 0 (by decide) 3 (by decide)).2.1 lk0 ne0
  have lk2 : L 2 2=(A 2 3+L 2 3)/10 :=
    r.low 2 (by decide) 2 (by decide) (by decide)
  have ev2 : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
    r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
  have ne2 : 6=(4+L 2 2)%10+(A 2 3+0)%10 := by
    simpa only [v2,v3,hV2] using ev2
  have n2choices : A 2 3=2 ∨ A 2 3=11 :=
    third_n_options (A 2 3) (L 2 3) (L 2 2)
      (r.bounds 2 (by decide) 3 (by decide)).1
      (r.bounds 2 (by decide) 3 (by decide)).2.1 lk2 ne2

  have lk1raw : L 1 2=(A 1 3+L 1 3)/10 :=
    r.low 1 (by decide) 2 (by decide) (by decide)
  have lk1 : 0=(A 1 3+L 1 3)/10 := by
    simpa only [k1] using lk1raw
  have on1 : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
    r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
  have ne1 : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+1)%10 := by
    simpa only [hV1] using on1
  have mid :
      (A 1 3=0 ∧ L 1 3=1 ∧ A 2 3=2) ∨
      (A 1 3=5 ∧ L 1 3=0 ∧ A 2 3=11) :=
    middle_n_options (A 1 3) (L 1 3) (A 2 3)
      (r.bounds 1 (by decide) 3 (by decide)).2.1 lk1 n2choices ne1
  have n1le : A 1 3≤5 := by
    rcases mid with h0 | h5
    · rw [h0.1]
      decide
    · rw [h5.1]
      decide

  have hn0raw : H 0 3=(A 0 3+H 0 2)/10 :=
    r.high 0 (by decide) 3 (by decide) (by decide)
  have hn0eq : H 0 3=A 0 3/10 := by
    simpa only [hV0,Nat.add_zero] using hn0raw
  have lj0 : L 0 3=(A 0 4+L 0 4)/10 :=
    r.low 0 (by decide) 3 (by decide) (by decide)
  have en0 : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
    r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
  obtain ⟨_n0,n1,_j0,p0,r0⟩ :=
    first_np_forced (A 0 3) (L 0 3) (A 0 4) (L 0 4) (A 1 3) (H 0 3)
      n0choices (r.bounds 0 (by decide) 3 (by decide)).2.1
      n1le lj0 hn0eq en0
  obtain ⟨j1,n2⟩ :=
    middle_n_resolved (A 1 3) (L 1 3) (A 2 3) mid n1

  have lj1raw : L 1 3=(A 1 4+L 1 4)/10 :=
    r.low 1 (by decide) 3 (by decide) (by decide)
  have lj1 : 0=(A 1 4+L 1 4)/10 := by
    simpa only [j1] using lj1raw
  have ep0 : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
    r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
  have pe0 : A 1 4=9+(A 0 5+H 0 4)%10 := by
    rw [p0,r0] at ep0
    exact ep0
  obtain ⟨p1,r1⟩ :=
    second_p_forced (A 1 4) (L 1 4) (A 0 5) (H 0 4) lj1 pe0

  have hn1raw : H 1 3=(A 1 3+H 1 2)/10 :=
    r.high 1 (by decide) 3 (by decide) (by decide)
  have hn1eq : H 1 3=(5+1)/10 := by
    simpa only [n1,hV1] using hn1raw
  have hN1 : H 1 3=0 := quotient_zero 5 1 (H 1 3)
    (by decide) (by decide) hn1eq
  have op1 : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
    r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
  have p2 : A 2 4=18 := by
    rw [p1,r1,hN1] at op1
    exact op1

  have lj2raw : L 2 3=(A 2 4+L 2 4)/10 :=
    r.low 2 (by decide) 3 (by decide) (by decide)
  have lj2eq : L 2 3=(18+L 2 4)/10 := by
    simpa only [p2] using lj2raw
  have j2 : L 2 3=1 := quotient_one 18 (L 2 4) (L 2 3)
    (by decide) (by decide) (r.bounds 2 (by decide) 4 (by decide)).2.1 lj2eq
  have hn2raw : H 2 3=(A 2 3+H 2 2)/10 :=
    r.high 2 (by decide) 3 (by decide) (by decide)
  have hn2eq : H 2 3=(11+0)/10 := by
    simpa only [n2,hV2] using hn2raw
  have hN2 : H 2 3=1 := quotient_one 11 0 (H 2 3)
    (by decide) (by decide) (by decide) hn2eq
  have en2 : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
    r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
  have n3 : A 3 3=11 := by
    rw [n2,j2,p2,hN2] at en2
    exact en2
  have lk3raw : L 3 2=(A 3 3+L 3 3)/10 :=
    r.low 3 (by decide) 2 (by decide) (by decide)
  have impossible : 0=(11+L 3 3)/10 := by
    simpa only [k3,n3] using lk3raw
  exact final_low_contradiction (L 3 3) impossible

/-- The six observed coefficients and five source inlets cannot occur
in one actual finite physical stream. The last inlet is unrestricted. -/
theorem no_even_eleven_eight_seventeen_twelve_five_nine {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c)
    (hw0 : Fields.column E t (c-1)=11)
    (hw1 : Fields.column E (t+1) (c-1)=8)
    (hw2 : Fields.column E (t+2) (c-1)=17)
    (hw3 : Fields.column E (t+3) (c-1)=12)
    (hw4 : Fields.column E (t+4) (c-1)=5)
    (hw5 : Fields.column E (t+5) (c-1)=9)
    (hl0 : Fields.inlet E t (c-1)=0)
    (hl1 : Fields.inlet E (t+1) (c-1)=1)
    (hl2 : Fields.inlet E (t+2) (c-1)=0)
    (hl3 : Fields.inlet E (t+3) (c-1)=0)
    (hl4 : Fields.inlet E (t+4) (c-1)=1) : False := by
  exact depth_impossible
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (actual_rules E h t c ht hc heven ho)
    ⟨hw0,hw1,hw2,hw3,hw4,hw5⟩ ⟨hl0,hl1,hl2,hl3,hl4⟩

/-- Genuine original-stream form with the same finite margins and actual
five source inlets; no terminal inlet or hidden return premise is added. -/
theorem first228_no_even_eleven_eight_seventeen_twelve_five_nine
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+5≤c)
    (hw0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hw1 : SpatialFourRigidity.column Q (t+1) (c-1)=8)
    (hw2 : SpatialFourRigidity.column Q (t+2) (c-1)=17)
    (hw3 : SpatialFourRigidity.column Q (t+3) (c-1)=12)
    (hw4 : SpatialFourRigidity.column Q (t+4) (c-1)=5)
    (hw5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hl0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hl1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hl2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hl3 : Fields.inlet (edge228 Q) (t+3) (c-1)=0)
    (hl4 : Fields.inlet (edge228 Q) (t+4) (c-1)=1) : False := by
  exact no_even_eleven_eight_seventeen_twelve_five_nine (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho hw0 hw1 hw2 hw3 hw4 hw5 hl0 hl1 hl2 hl3 hl4

#print axioms no_even_eleven_eight_seventeen_twelve_five_nine
#print axioms first228_no_even_eleven_eight_seventeen_twelve_five_nine
end UniformSixRelaxationProbe.EvenElevenEightSeventeenTurn
