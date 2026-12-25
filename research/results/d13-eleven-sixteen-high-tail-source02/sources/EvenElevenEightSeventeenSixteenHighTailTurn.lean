import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields
import P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenTurn

/-! A finite actual-column obstruction for the eight-row word
11,8,17,16,14,9,0,0 with source low inlets0,1,0,1,1,1,0.
The same inward columns and carries connect the early prefix to the late
zeros. Depth4 coefficients occur only in nonnegative remainders.
Source rows0..6 suffice; target7 may equal the horizon and its inlet is free.
A final binary case split reuses the accepted low4=0 six-row theorem, so the
stronger public corollaries drop the low4 premise entirely.
No hidden period, graph coverage or realization converse is assumed. -/
namespace UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn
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
    (he : 16=(17+0)%10+(v+1)%10) : v=8 := by
  change 16=7+(v+1)%10 at he
  have hm : (v+1)%10=9 := by omega
  have hs := zero_low_positive_digit v k 9 hl hm (by decide)
  omega

private theorem second_v (v k : Nat) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (he : 8=(v+k)%10+v%10) : v=14 ∧ k=0 := by
  have hlo : 10≤v+k := by omega
  have hhi : v+k<20 := by omega
  by_cases hv : v<10
  · have hv9 : v=9 := by omega
    have hk1 : k=1 := by omega
    rw [hv9,hk1] at he
    change 8=9 at he
    omega
  · have hq : v/10=1 := by omega
    have hs := Nat.mod_add_div (v+k) 10
    have hvsum := Nat.mod_add_div v 10
    rw [←hl] at hs
    rw [hq] at hvsum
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
    (he : 14=(6+k)%10+(n+0)%10) : n=8 ∨ n=17 := by
  have hkb : k≤1 := by omega
  have hsmall : 6+k<10 := by omega
  change 14=(6+k)%10+n%10 at he
  rw [Nat.mod_eq_of_lt hsmall] at he
  have hd : 8=k+n%10 := by omega
  exact carry_digit_options n j k 8 hn hj (by decide) hk hd

private theorem even_n_lower (n0 j0 n1 p0 h0 : Nat)
    (hn0 : n0=8 ∨ n0=17) (hj0 : j0≤1)
    (he : n1=(n0+j0)%10+(p0+h0)%10) : 7≤n1 := by
  rcases hn0 with h8 | h17
  · have hsmall : n0+j0<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    omega
  · have hq : (n0+j0)/10=1 := by omega
    have hs := Nat.mod_add_div (n0+j0) 10
    rw [hq] at hs
    have hm : (n0+j0)%10=7+j0 := by omega
    rw [hm] at he
    omega

private theorem fifth_v_high (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (he : 9=(14+1)%10+(v+1)%10) : v=13 := by
  change 9=5+(v+1)%10 at he
  have hm : (v+1)%10=4 := by omega
  have hlo : 9≤v := by omega
  by_cases hv9 : v=9
  · rw [hv9] at hm
    change 0=4 at hm
    omega
  · have hv10 : 10≤v := by omega
    have hq : (v+1)/10=1 :=
      quotient_one v 1 ((v+1)/10) hv10 hv (by decide) rfl
    have hs := Nat.mod_add_div (v+1) 10
    rw [hm,hq] at hs
    omega

private theorem fourth_v_high (v k : Nat) (hv : v≤18) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (he : 13=(v+k)%10+(v+1)%10) : v=16 ∧ k=0 := by
  have hlo : 9≤v := by omega
  by_cases hv9 : v=9
  · have hk1 : k=1 := by omega
    rw [hv9,hk1] at he
    change 13=0 at he
    omega
  · have hv10 : 10≤v := by omega
    have hq : (v+1)/10=1 :=
      quotient_one v 1 ((v+1)/10) hv10 hv (by decide) rfl
    have hs := Nat.mod_add_div (v+k) 10
    have ht := Nat.mod_add_div (v+1) 10
    rw [←hl] at hs
    rw [hq] at ht
    constructor <;> omega

private theorem third_n_high_options (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hk : k=(n+j)/10)
    (he : 16=(8+k)%10+(n+0)%10) : n=8 ∨ n=17 := by
  have hkb : k≤1 := by omega
  have hsmall : 8+k<10 := by omega
  change 16=(8+k)%10+n%10 at he
  rw [Nat.mod_eq_of_lt hsmall] at he
  have hd : 8=k+n%10 := by omega
  exact carry_digit_options n j k 8 hn hj (by decide) hk hd

private theorem middle_n_high_options (n j n2 : Nat) (hj : j≤1)
    (hl : 0=(n+j)/10) (hn2 : n2=8 ∨ n2=17)
    (he : n2=(n+j)%10+(n+1)%10) :
    (n=3 ∧ j=1 ∧ n2=8) ∨ (n=8 ∧ j=0 ∧ n2=17) := by
  have hs := low_sum_lt n j hl
  rw [Nat.mod_eq_of_lt hs] at he
  by_cases hn9 : n=9
  · have hj0 : j=0 := by omega
    rw [hn9,hj0] at he
    change n2=9 at he
    omega
  · have hsmall : n+1<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    rcases hn2 with h8 | h17
    · left
      exact ⟨by omega,by omega,h8⟩
    · right
      exact ⟨by omega,by omega,h17⟩

private theorem select_n2 (n j n2 : Nat) (hge : 7≤n)
    (hm : (n=3 ∧ j=1 ∧ n2=8) ∨ (n=8 ∧ j=0 ∧ n2=17)) :
    n2=17 := by
  rcases hm with h3 | h8
  · have hn3 := h3.1
    omega
  · exact h8.2.2

private theorem later_n_options (n j n4 : Nat)
    (hge : 7≤n) (hj : j≤1) (hl : 0=(n+j)/10)
    (he : n4=(n+j)%10+(n+1)%10) :
    n4=9 ∨ n4=15 ∨ n4=16 ∨ n4=17 ∨ n4=18 := by
  have hs := low_sum_lt n j hl
  rw [Nat.mod_eq_of_lt hs] at he
  by_cases hn9 : n=9
  · have hj0 : j=0 := by omega
    rw [hn9,hj0] at he
    change n4=9 at he
    exact Or.inl he
  · have hsmall : n+1<10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at he
    right
    omega

private theorem later_v_options (n j k v : Nat)
    (hn : n=9 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18)
    (hj : j≤1) (hk : k=(n+j)/10)
    (he : v=(13+k)%10+(n+1)%10) :
    v=3 ∨ v=4 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 := by
  rcases hn with h9 | h15 | h16 | h17 | h18
  · rw [h9] at hk he
    omega
  · rw [h15] at hk he
    omega
  · rw [h16] at hk he
    omega
  · rw [h17] at hk he
    omega
  · rw [h18] at hk he
    omega

private theorem selected_v_range (v k : Nat) (hk : k≤1)
    (hl : 1=(v+k)/10)
    (hv : v=3 ∨ v=4 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13) :
    10≤v ∧ v≤13 := by
  constructor <;> omega

private theorem nine_zero_high (h q : Nat) (hh : h≤1)
    (he : 0=(9+1)%10+(9+h)%10)
    (hq : q=(9+h)/10) : q=1 := by
  have h1 : h=1 := by omega
  rw [h1] at hq
  exact hq

private theorem positive_odd (v k z : Nat)
    (hlo : 10≤v) (hhi : v≤13) (hk : k≤1)
    (he : z=(v+k)%10+(v+1)%10) : 1≤z := by
  have hv18 : v≤18 := Nat.le_trans hhi (by decide)
  have hq : (v+k)/10=1 :=
    quotient_one v k ((v+k)/10) hlo hv18 hk rfl
  have hq1 : (v+1)/10=1 :=
    quotient_one v 1 ((v+1)/10) hlo hv18 (by decide) rfl
  have hs := Nat.mod_add_div (v+k) 10
  have ht := Nat.mod_add_div (v+1) 10
  rw [hq] at hs
  rw [hq1] at ht
  omega

private theorem terminal_v_zero (v k : Nat)
    (hl : 0=(v+k)/10)
    (he : 0=(0+0)%10+(v+0)%10) : v=0 := by
  have hs := low_sum_lt v k hl
  have hv : v<10 := by omega
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_mod] at he
  rw [Nat.mod_eq_of_lt hv] at he
  exact he.symm

/-- Bounds concern depths0..3. Low/high identities stop at depth2.
The deepest update is at depth3 and reads depth4 only as a remainder. -/
private structure ScalarRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i<7 → ∀ d, d≤3 →
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i<7 → ∀ d, 1≤d → d≤2 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i<7 → ∀ d, 1≤d → d≤2 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i<7 → i%2=0 → ∀ d, 1≤d → d≤3 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i<7 → i%2=1 → ∀ d, 1≤d → d≤3 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem actual_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤c) :
    ScalarRules
      (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d _hd
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd1 hd2
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd1 hd2
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd1 hd3
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd1 hd3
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
      A 3 1=16 ∧ A 4 1=14 ∧ A 5 1=9 ∧ A 6 1=0 ∧ A 7 1=0)
    (inlets : L 0 1=0 ∧ L 1 1=1 ∧ L 2 1=0 ∧
      L 3 1=1 ∧ L 4 1=1 ∧ L 5 1=1 ∧ L 6 1=0) : False := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6⟩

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
  have hw3eq : H 3 1=(16+H 3 0)/10 := by
    simpa only [w3] using hw3raw
  have hw3 : H 3 1=1 := quotient_one 16 (H 3 0) (H 3 1)
    (by decide) (by decide) (r.bounds 3 (by decide) 0 (by decide)).2.2 hw3eq
  have hw4raw : H 4 1=(A 4 1+H 4 0)/10 :=
    r.high 4 (by decide) 1 (by decide) (by decide)
  have hw4eq : H 4 1=(14+H 4 0)/10 := by
    simpa only [w4] using hw4raw
  have hw4 : H 4 1=1 := quotient_one 14 (H 4 0) (H 4 1)
    (by decide) (by decide) (r.bounds 4 (by decide) 0 (by decide)).2.2 hw4eq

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
  have lo3 : 1=(A 3 2+L 3 2)/10 := by simpa only [b3] using lo3raw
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
  have ve2 : 16=(17+0)%10+(A 2 2+1)%10 := by
    simpa only [w2,w3,b2,hw2] using ew2
  have v2 : A 2 2=8 := third_v (A 2 2) (L 2 2) lo2 ve2
  have ew4 : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
    r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
  have ve4 : 9=(14+1)%10+(A 4 2+1)%10 := by
    simpa only [w4,w5,b4,hw4] using ew4
  have v4 : A 4 2=13 := fifth_v_high (A 4 2) (L 4 2)
    (r.bounds 4 (by decide) 2 (by decide)).1
    (r.bounds 4 (by decide) 2 (by decide)).2.1 lo4 ve4

  have ov1 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
    r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
  have voe1 : 8=(A 1 2+L 1 2)%10+A 1 2%10 := by
    simpa only [v2,hw1,Nat.add_zero] using ov1
  obtain ⟨v1,k1⟩ := second_v (A 1 2) (L 1 2)
    (r.bounds 1 (by decide) 2 (by decide)).2.1 lo1 voe1
  have ov3 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
    r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
  have voe3 : 13=(A 3 2+L 3 2)%10+(A 3 2+1)%10 := by
    simpa only [v4,hw3] using ov3
  obtain ⟨v3,k3⟩ := fourth_v_high (A 3 2) (L 3 2)
    (r.bounds 3 (by decide) 2 (by decide)).1
    (r.bounds 3 (by decide) 2 (by decide)).2.1 lo3 voe3

  have hv0raw : H 0 2=(A 0 2+H 0 1)/10 :=
    r.high 0 (by decide) 2 (by decide) (by decide)
  have hv0eq : H 0 2=(6+1)/10 := by
    simpa only [v0,hw0] using hv0raw
  have hV0 : H 0 2=0 := quotient_zero 6 1 (H 0 2)
    (by decide) (by decide) hv0eq
  have hv1raw : H 1 2=(A 1 2+H 1 1)/10 :=
    r.high 1 (by decide) 2 (by decide) (by decide)
  have hv1eq : H 1 2=(14+0)/10 := by
    simpa only [v1,hw1] using hv1raw
  have hV1 : H 1 2=1 := quotient_one 14 0 (H 1 2)
    (by decide) (by decide) (by decide) hv1eq
  have hv2raw : H 2 2=(A 2 2+H 2 1)/10 :=
    r.high 2 (by decide) 2 (by decide) (by decide)
  have hv2eq : H 2 2=(8+1)/10 := by
    simpa only [v2,hw2] using hv2raw
  have hV2 : H 2 2=0 := quotient_zero 8 1 (H 2 2)
    (by decide) (by decide) hv2eq

  have hv3raw : H 3 2=(A 3 2+H 3 1)/10 :=
    r.high 3 (by decide) 2 (by decide) (by decide)
  have hv3eq : H 3 2=(16+1)/10 := by
    simpa only [v3,hw3] using hv3raw
  have hV3 : H 3 2=1 := quotient_one 16 1 (H 3 2)
    (by decide) (by decide) (by decide) hv3eq
  have hv4raw : H 4 2=(A 4 2+H 4 1)/10 :=
    r.high 4 (by decide) 2 (by decide) (by decide)
  have hv4eq : H 4 2=(13+1)/10 := by
    simpa only [v4,hw4] using hv4raw
  have hV4 : H 4 2=1 := quotient_one 13 1 (H 4 2)
    (by decide) (by decide) (by decide) hv4eq

  have lk0 : L 0 2=(A 0 3+L 0 3)/10 :=
    r.low 0 (by decide) 2 (by decide) (by decide)
  have ev0 : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
    r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
  have ne0 : 14=(6+L 0 2)%10+(A 0 3+0)%10 := by
    simpa only [v0,v1,hV0] using ev0
  have n0choices : A 0 3=8 ∨ A 0 3=17 :=
    first_n_options (A 0 3) (L 0 3) (L 0 2)
      (r.bounds 0 (by decide) 3 (by decide)).1
      (r.bounds 0 (by decide) 3 (by decide)).2.1 lk0 ne0
  have lk2 : L 2 2=(A 2 3+L 2 3)/10 :=
    r.low 2 (by decide) 2 (by decide) (by decide)
  have ev2 : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
    r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
  have ne2 : 16=(8+L 2 2)%10+(A 2 3+0)%10 := by
    simpa only [v2,v3,hV2] using ev2
  have n2choices : A 2 3=8 ∨ A 2 3=17 :=
    third_n_high_options (A 2 3) (L 2 3) (L 2 2)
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
      (A 1 3=3 ∧ L 1 3=1 ∧ A 2 3=8) ∨
      (A 1 3=8 ∧ L 1 3=0 ∧ A 2 3=17) :=
    middle_n_high_options (A 1 3) (L 1 3) (A 2 3)
      (r.bounds 1 (by decide) 3 (by decide)).2.1 lk1 n2choices ne1
  have en0 : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
    r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
  have n1ge : 7≤A 1 3 :=
    even_n_lower (A 0 3) (L 0 3) (A 1 3) (A 0 4) (H 0 3)
      n0choices (r.bounds 0 (by decide) 3 (by decide)).2.1 en0
  have n2 : A 2 3=17 :=
    select_n2 (A 1 3) (L 1 3) (A 2 3) n1ge mid
  have en2 : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
    r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
  have n3ge : 7≤A 3 3 :=
    even_n_lower (A 2 3) (L 2 3) (A 3 3) (A 2 4) (H 2 3)
      (Or.inr n2) (r.bounds 2 (by decide) 3 (by decide)).2.1 en2
  have lk3raw : L 3 2=(A 3 3+L 3 3)/10 :=
    r.low 3 (by decide) 2 (by decide) (by decide)
  have lk3 : 0=(A 3 3+L 3 3)/10 := by simpa only [k3] using lk3raw
  have on3 : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
    r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
  have ne3 : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+1)%10 := by
    simpa only [hV3] using on3
  have n4choices :
      A 4 3=9 ∨ A 4 3=15 ∨ A 4 3=16 ∨ A 4 3=17 ∨ A 4 3=18 :=
    later_n_options (A 3 3) (L 3 3) (A 4 3) n3ge
      (r.bounds 3 (by decide) 3 (by decide)).2.1 lk3 ne3
  have lk4 : L 4 2=(A 4 3+L 4 3)/10 :=
    r.low 4 (by decide) 2 (by decide) (by decide)
  have ev4 : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
    r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
  have ve4tail : A 5 2=(13+L 4 2)%10+(A 4 3+1)%10 := by
    simpa only [v4,hV4] using ev4
  have v5choices :
      A 5 2=3 ∨ A 5 2=4 ∨ A 5 2=10 ∨ A 5 2=11 ∨ A 5 2=12 ∨ A 5 2=13 :=
    later_v_options (A 4 3) (L 4 3) (L 4 2) (A 5 2) n4choices
      (r.bounds 4 (by decide) 3 (by decide)).2.1 lk4 ve4tail
  have lo5raw : L 5 1=(A 5 2+L 5 2)/10 :=
    r.low 5 (by decide) 1 (by decide) (by decide)
  have lo5 : 1=(A 5 2+L 5 2)/10 := by simpa only [b5] using lo5raw
  have v5range : 10≤A 5 2 ∧ A 5 2≤13 :=
    selected_v_range (A 5 2) (L 5 2)
      (r.bounds 5 (by decide) 2 (by decide)).2.1 lo5 v5choices

  have ow5 : A 6 1=(A 5 1+L 5 1)%10+(A 5 1+H 5 0)%10 :=
    r.odd 5 (by decide) (by decide) 1 (by decide) (by decide)
  have we5 : 0=(9+1)%10+(9+H 5 0)%10 := by
    simpa only [w5,w6,b5] using ow5
  have hw5raw : H 5 1=(A 5 1+H 5 0)/10 :=
    r.high 5 (by decide) 1 (by decide) (by decide)
  have hw5eq : H 5 1=(9+H 5 0)/10 := by
    simpa only [w5] using hw5raw
  have hw5 : H 5 1=1 := nine_zero_high (H 5 0) (H 5 1)
    (r.bounds 5 (by decide) 0 (by decide)).2.2 we5 hw5eq
  have ov5 : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
    r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
  have ve5odd : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+1)%10 := by
    simpa only [hw5] using ov5
  have v6pos : 1≤A 6 2 :=
    positive_odd (A 5 2) (L 5 2) (A 6 2) v5range.1 v5range.2
      (r.bounds 5 (by decide) 2 (by decide)).2.1 ve5odd

  have hw6raw : H 6 1=(A 6 1+H 6 0)/10 :=
    r.high 6 (by decide) 1 (by decide) (by decide)
  have hw6eq : H 6 1=(0+H 6 0)/10 := by
    simpa only [w6] using hw6raw
  have hw6 : H 6 1=0 := quotient_zero 0 (H 6 0) (H 6 1)
    (by decide) (r.bounds 6 (by decide) 0 (by decide)).2.2 hw6eq
  have lo6raw : L 6 1=(A 6 2+L 6 2)/10 :=
    r.low 6 (by decide) 1 (by decide) (by decide)
  have lo6 : 0=(A 6 2+L 6 2)/10 := by simpa only [b6] using lo6raw
  have ew6 : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
    r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
  have ve6 : 0=(0+0)%10+(A 6 2+0)%10 := by
    simpa only [w6,w7,b6,hw6] using ew6
  have v6zero : A 6 2=0 := terminal_v_zero (A 6 2) (L 6 2) lo6 ve6
  rw [v6zero] at v6pos
  exact (by decide : ¬(1≤0)) v6pos

/-- A finite obstruction using seven actual source inlets. The final
coefficient at time t+7 may lie at the horizon; its inlet is unrestricted. -/
theorem no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤c)
    (hw0 : Fields.column E t (c-1)=11)
    (hw1 : Fields.column E (t+1) (c-1)=8)
    (hw2 : Fields.column E (t+2) (c-1)=17)
    (hw3 : Fields.column E (t+3) (c-1)=16)
    (hw4 : Fields.column E (t+4) (c-1)=14)
    (hw5 : Fields.column E (t+5) (c-1)=9)
    (hw6 : Fields.column E (t+6) (c-1)=0)
    (hw7 : Fields.column E (t+7) (c-1)=0)
    (hl0 : Fields.inlet E t (c-1)=0)
    (hl1 : Fields.inlet E (t+1) (c-1)=1)
    (hl2 : Fields.inlet E (t+2) (c-1)=0)
    (hl3 : Fields.inlet E (t+3) (c-1)=1)
    (hl4 : Fields.inlet E (t+4) (c-1)=1)
    (hl5 : Fields.inlet E (t+5) (c-1)=1)
    (hl6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  exact depth_impossible
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (actual_rules E h t c ht hc heven ho)
    ⟨hw0,hw1,hw2,hw3,hw4,hw5,hw6,hw7⟩
    ⟨hl0,hl1,hl2,hl3,hl4,hl5,hl6⟩

/-- The same obstruction for the genuine original First228 stream. -/
theorem first228_no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤c)
    (hw0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hw1 : SpatialFourRigidity.column Q (t+1) (c-1)=8)
    (hw2 : SpatialFourRigidity.column Q (t+2) (c-1)=17)
    (hw3 : SpatialFourRigidity.column Q (t+3) (c-1)=16)
    (hw4 : SpatialFourRigidity.column Q (t+4) (c-1)=14)
    (hw5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hw6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hw7 : SpatialFourRigidity.column Q (t+7) (c-1)=0)
    (hl0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hl1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hl2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hl3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hl4 : Fields.inlet (edge228 Q) (t+4) (c-1)=1)
    (hl5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hl6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
    hl0 hl1 hl2 hl3 hl4 hl5 hl6

/-- The source inlet at index4 is free. Its zero case is the previously
accepted six-row obstruction; its one case is the eight-row result above. -/
theorem no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤c)
    (hw0 : Fields.column E t (c-1)=11)
    (hw1 : Fields.column E (t+1) (c-1)=8)
    (hw2 : Fields.column E (t+2) (c-1)=17)
    (hw3 : Fields.column E (t+3) (c-1)=16)
    (hw4 : Fields.column E (t+4) (c-1)=14)
    (hw5 : Fields.column E (t+5) (c-1)=9)
    (hw6 : Fields.column E (t+6) (c-1)=0)
    (hw7 : Fields.column E (t+7) (c-1)=0)
    (hl0 : Fields.inlet E t (c-1)=0)
    (hl1 : Fields.inlet E (t+1) (c-1)=1)
    (hl2 : Fields.inlet E (t+2) (c-1)=0)
    (hl3 : Fields.inlet E (t+3) (c-1)=1)
    (hl5 : Fields.inlet E (t+5) (c-1)=1)
    (hl6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  have hb : Fields.inlet E (t+4) (c-1)≤1 :=
    Physical.inlet_bound E h (t+4) (c-1) (by omega)
  have hcases : Fields.inlet E (t+4) (c-1)=0 ∨
      Fields.inlet E (t+4) (c-1)=1 := by omega
  rcases hcases with hl4 | hl4
  · exact EvenElevenEightSeventeenSixteenTurn.no_even_eleven_eight_seventeen_sixteen_fourteen_nine
      E h t c (by omega) hc heven
      (fun u htu hut => ho u htu (by omega))
      hw0 hw1 hw2 hw3 hw4 hw5 hl0 hl1 hl2 hl3 hl4
  · exact no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero
      E h t c ht hc heven ho hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
      hl0 hl1 hl2 hl3 hl4 hl5 hl6

/-- Genuine First228 form with source inlet4 and terminal inlet7 free. -/
theorem first228_no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤c)
    (hw0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hw1 : SpatialFourRigidity.column Q (t+1) (c-1)=8)
    (hw2 : SpatialFourRigidity.column Q (t+2) (c-1)=17)
    (hw3 : SpatialFourRigidity.column Q (t+3) (c-1)=16)
    (hw4 : SpatialFourRigidity.column Q (t+4) (c-1)=14)
    (hw5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hw6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hw7 : SpatialFourRigidity.column Q (t+7) (c-1)=0)
    (hl0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hl1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hl2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hl3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hl5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hl6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
    hl0 hl1 hl2 hl3 hl5 hl6

#print axioms no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero
#print axioms first228_no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero
#print axioms no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet
#print axioms first228_no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet
end UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn
