import P196.UniformSixRelaxationProbe.EvenSmallJumpTurn
import P196.UniformSixRelaxationProbe.EvenLargeGapTurn

/-! A local obstruction in the sixth returned relaxed cycle.
Only the actual fixed columns and four source inlets are prescribed.
The two branches reuse accepted SmallJump and LargeGap theorems.
No hidden periodicity, selected lift, or converse realization is assumed.
This new source is pending its own strict/replay/imported-audit gate. -/
namespace UniformSixRelaxationProbe.EvenTripleZeroSevenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/- Each arithmetic lemma has only the Nat facts it consumes. Closed index,
parity and depth side conditions below use decide, not the accumulated
physical context. The accepted three-transition mechanisms are not reproved. -/

private theorem small_high (a r q : Nat)
    (ha : a≤8) (hr : r≤1) (hq : q=(a+r)/10) : q=0 := by
  omega

private theorem large_high (a r q : Nat)
    (ha : 10≤a) (hb : a≤18) (hr : r≤1)
    (hq : q=(a+r)/10) : q=1 := by
  omega

private theorem zero_even_zero (v k l : Nat)
    (hv : v≤18) (hk : k≤1)
    (hq : l=(v+k)/10) (he : 0=l%10+v%10) :
    l=0 ∧ v=0 := by
  have hl : l≤1 := by omega
  have hl0 : l=0 := by omega
  have hs : v+k<10 := by omega
  constructor <;> omega

private theorem zero_odd_zero (l r : Nat)
    (hl : l≤1) (he : 0=l%10+r%10) : l=0 := by
  omega

private theorem zero_inlet_seven (v k : Nat)
    (hq : 0=(v+k)/10) (he : 7=v%10) : v=7 := by
  have hs : v+k<10 := by omega
  omega

private theorem fifteen_even_five (l v k : Nat)
    (hl : l≤1) (hq : l=(v+k)/10)
    (he : 5=(15+l)%10+(v+1)%10) :
    l=0 ∧ v=9 ∧ k=0 := by
  have hl0 : l=0 := by omega
  have hs : v+k<10 := by omega
  have hv : v=9 := by omega
  exact ⟨hl0,hv,by omega⟩

private theorem eleven_even_six (v k : Nat)
    (hq : 0=(v+k)/10)
    (he : 6=11%10+(v+1)%10) : v=4 := by
  have hs : v+k<10 := by omega
  omega

private theorem low_odd_seven (v k : Nat)
    (hk : k≤1) (hq : 0=(v+k)/10)
    (he : 7=(v+k)%10+v%10) : v=3 ∧ k=1 := by
  have hs : v+k<10 := by omega
  constructor <;> omega

private theorem high_odd_nine (v k : Nat)
    (hk : k≤1) (hq : 1=(v+k)/10)
    (he : 9=(v+k)%10+v%10) : (v=9 ∨ v=14) ∧ k=1 := by
  have hlo : 10≤v+k := by omega
  have hhi : v+k<20 := by omega
  by_cases hv : v<10
  · exact ⟨Or.inl (by omega),by omega⟩
  · exact ⟨Or.inr (by omega),by omega⟩

private theorem high_odd_four (v k : Nat)
    (hk : k≤1) (hq : 1=(v+k)/10)
    (he : 4=(v+k)%10+v%10) : v=12 ∧ k=0 := by
  have hlo : 10≤v+k := by omega
  have hhi : v+k<20 := by omega
  have hv : 10≤v := by omega
  constructor <;> omega

private theorem even_zero_three (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hq : k=(n+j)/10)
    (he : 3=k%10+n%10) : n=3 ∨ n=12 := by
  have hk : k≤1 := by omega
  have hm : (k)%10=k := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  by_cases hh : n<10
  · left
    have hnmod : n%10=n := Nat.mod_eq_of_lt hh
    rw [hnmod] at he
    omega
  · right
    have hk1 : k=1 := by omega
    have hnquot : n/10=1 := by omega
    omega

private theorem first_even_upper (n j r out : Nat)
    (hn : n=3 ∨ n=12) (hj : j≤1) (hr : r<10)
    (he : out=(n+j)%10+r) : out≤13 := by
  rcases hn with hn | hn <;> omega

private theorem first_even_thirteen (n j r : Nat)
    (hn : n=3 ∨ n=12) (hj : j≤1) (hr : r<10)
    (he : 13=(n+j)%10+r) : n=3 := by
  rcases hn with hn | hn
  · exact hn
  · omega

private theorem seven_even_nine (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hq : k=(n+j)/10)
    (he : 9=(7+k)%10+n%10) : n=2 ∨ n=11 := by
  have hk : k≤1 := by omega
  have hm : (7+k)%10=7+k := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  by_cases hh : n<10
  · left
    have hnmod : n%10=n := Nat.mod_eq_of_lt hh
    rw [hnmod] at he
    omega
  · right
    have hk1 : k=1 := by omega
    have hnquot : n/10=1 := by omega
    omega

private theorem seven_even_fourteen (n j k : Nat)
    (hn : n≤18) (hj : j≤1) (hq : k=(n+j)/10)
    (he : 14=(7+k)%10+n%10) : n=7 ∨ n=16 := by
  have hk : k≤1 := by omega
  have hm : (7+k)%10=7+k := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  by_cases hh : n<10
  · left
    have hnmod : n%10=n := Nat.mod_eq_of_lt hh
    rw [hnmod] at he
    omega
  · right
    have hk1 : k=1 := by omega
    have hnquot : n/10=1 := by omega
    omega

private theorem nine_even_twelve (n j : Nat)
    (hq : 0=(n+j)/10)
    (he : 12=9+(n+1)%10) : n=2 := by
  have hs : n+j<10 := by omega
  omega

private theorem zero_quotient_upper (n j : Nat)
    (hq : 0=(n+j)/10) : n≤9 := by
  omega

private theorem limited_odd_seven (n j out : Nat)
    (hn : n≤13) (hj : j≤1) (hq : 1=(n+j)/10)
    (he : out=(n+j)%10+n%10) (ho : out=7 ∨ out=16) :
    n=13 ∧ j=1 ∧ out=7 := by
  have hlo : 10≤n+j := by omega
  have hhi : n+j<20 := by omega
  have hn10 : 10≤n := by omega
  rcases ho with ho | ho <;> exact ⟨by omega,by omega,by omega⟩

private theorem high_odd_two_zero (n j : Nat)
    (hj : j≤1) (hq : 1=(n+j)/10)
    (he : 2=(n+j)%10+n%10) : n=11 ∧ j=0 := by
  have hlo : 10≤n+j := by omega
  have hhi : n+j<20 := by omega
  have hn10 : 10≤n := by omega
  constructor <;> omega

private theorem high_odd_two_one (n j : Nat)
    (_hn : n≤18) (hj : j≤1) (hq : 1=(n+j)/10)
    (he : 2=(n+j)%10+(n+1)%10) : n=10 ∧ j=1 := by
  have hlo : 10≤n+j := by omega
  have hhi : n+j<20 := by omega
  have hn10 : 10≤n := by omega
  constructor <;> omega

private structure ScalarRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i<7 → ∀ d, d≤4 →
    A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i<7 → ∀ d, 1≤d → d≤3 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i<7 → ∀ d, 1≤d → d≤3 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i<7 → i%2=0 → ∀ d, 1≤d → d≤3 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i<7 → i%2=1 → ∀ d, 1≤d → d≤3 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

private theorem actual_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c) :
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

/-- The scalar frame retains the same depth-two and depth-three columns.
The first branch has V3=14; the second has V3=9. -/
private theorem depth_branches (A L H : Nat → Nat → Nat)
    (r : ScalarRules A L H)
    (values : A 0 1=0 ∧ A 1 1=0 ∧ A 2 1=0 ∧ A 3 1=7 ∧
      A 4 1=15 ∧ A 5 1=5 ∧ A 6 1=11 ∧ A 7 1=6)
    (inlets : L 2 1=0 ∧ L 3 1=1 ∧ L 5 1=1 ∧ L 6 1=0) :
    (A 0 3=3 ∧ A 1 3=13 ∧ A 2 3=7 ∧ A 3 3=10 ∧ A 1 2=3) ∨
    ((A 2 3=2 ∨ A 2 3=11) ∧ A 3 3=11 ∧ A 4 3=2 ∧
      L 3 3=0 ∧ A 5 3≤9) := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  rcases inlets with ⟨b2,b3,b5,b6⟩
  have h0 : H 0 1=0 := small_high (A 0 1) (H 0 0) (H 0 1)
    (by rw [w0]; decide) (r.bounds 0 (by decide) 0 (by decide)).2.2
    (r.high 0 (by decide) 1 (by decide) (by decide))
  have h1 : H 1 1=0 := small_high (A 1 1) (H 1 0) (H 1 1)
    (by rw [w1]; decide) (r.bounds 1 (by decide) 0 (by decide)).2.2
    (r.high 1 (by decide) 1 (by decide) (by decide))
  have h2 : H 2 1=0 := small_high (A 2 1) (H 2 0) (H 2 1)
    (by rw [w2]; decide) (r.bounds 2 (by decide) 0 (by decide)).2.2
    (r.high 2 (by decide) 1 (by decide) (by decide))
  have h3 : H 3 1=0 := small_high (A 3 1) (H 3 0) (H 3 1)
    (by rw [w3]; decide) (r.bounds 3 (by decide) 0 (by decide)).2.2
    (r.high 3 (by decide) 1 (by decide) (by decide))
  have h4 : H 4 1=1 := large_high (A 4 1) (H 4 0) (H 4 1)
    (by rw [w4]; decide) (by rw [w4]; decide)
    (r.bounds 4 (by decide) 0 (by decide)).2.2
    (r.high 4 (by decide) 1 (by decide) (by decide))
  have h5 : H 5 1=0 := small_high (A 5 1) (H 5 0) (H 5 1)
    (by rw [w5]; decide) (r.bounds 5 (by decide) 0 (by decide)).2.2
    (r.high 5 (by decide) 1 (by decide) (by decide))
  have h6 : H 6 1=1 := large_high (A 6 1) (H 6 0) (H 6 1)
    (by rw [w6]; decide) (by rw [w6]; decide)
    (r.bounds 6 (by decide) 0 (by decide)).2.2
    (r.high 6 (by decide) 1 (by decide) (by decide))

  have e0 : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
    r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
  have q0 : L 0 1=(A 0 2+L 0 2)/10 :=
    r.low 0 (by decide) 1 (by decide) (by decide)
  have z0 := zero_even_zero (A 0 2) (L 0 2) (L 0 1)
    (r.bounds 0 (by decide) 2 (by decide)).1
    (r.bounds 0 (by decide) 2 (by decide)).2.1 q0
    (by simpa only [w0,w1,h0,Nat.zero_add,Nat.add_zero] using e0)
  have v0 : A 0 2=0 := z0.2
  have e1 : A 2 1=(A 1 1+L 1 1)%10+(A 1 1+H 1 0)%10 :=
    r.odd 1 (by decide) (by decide) 1 (by decide) (by decide)
  have b1 : L 1 1=0 := zero_odd_zero (L 1 1) (H 1 0)
    (r.bounds 1 (by decide) 1 (by decide)).2.1
    (by simpa only [w1,w2,Nat.zero_add] using e1)
  have e2 : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
    r.even 2 (by decide) (by decide) 1 (by decide) (by decide)
  have q2 : 0=(A 2 2+L 2 2)/10 := by
    simpa only [b2] using r.low 2 (by decide) 1 (by decide) (by decide)
  have v2 : A 2 2=7 := zero_inlet_seven (A 2 2) (L 2 2) q2
    (by simpa only [w2,w3,b2,h2,Nat.zero_add,Nat.add_zero,Nat.zero_mod] using e2)

  have e4 : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
    r.even 4 (by decide) (by decide) 1 (by decide) (by decide)
  have q4 : L 4 1=(A 4 2+L 4 2)/10 :=
    r.low 4 (by decide) 1 (by decide) (by decide)
  have z4 := fifteen_even_five (L 4 1) (A 4 2) (L 4 2)
    (r.bounds 4 (by decide) 1 (by decide)).2.1 q4
    (by simpa only [w4,w5,h4] using e4)
  have v4 : A 4 2=9 := z4.2.1
  have k4 : L 4 2=0 := z4.2.2
  have e6 : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
    r.even 6 (by decide) (by decide) 1 (by decide) (by decide)
  have q6 : 0=(A 6 2+L 6 2)/10 := by
    simpa only [b6] using r.low 6 (by decide) 1 (by decide) (by decide)
  have v6 : A 6 2=4 := eleven_even_six (A 6 2) (L 6 2) q6
    (by simpa only [w6,w7,b6,h6,Nat.add_zero] using e6)

  -- The same V column is constrained by its three odd transitions.
  have ev1 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
    r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)
  have q1 : 0=(A 1 2+L 1 2)/10 := by
    simpa only [b1] using r.low 1 (by decide) 1 (by decide) (by decide)
  have f1 := low_odd_seven (A 1 2) (L 1 2)
    (r.bounds 1 (by decide) 2 (by decide)).2.1 q1
    (by simpa only [v2,h1,Nat.add_zero] using ev1)
  have v1 : A 1 2=3 := f1.1
  have k1 : L 1 2=1 := f1.2
  have ev3 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
    r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)
  have q3 : 1=(A 3 2+L 3 2)/10 := by
    simpa only [b3] using r.low 3 (by decide) 1 (by decide) (by decide)
  have f3 := high_odd_nine (A 3 2) (L 3 2)
    (r.bounds 3 (by decide) 2 (by decide)).2.1 q3
    (by simpa only [v4,h3,Nat.add_zero] using ev3)
  have k3 : L 3 2=1 := f3.2
  have ev5 : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
    r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)
  have q5 : 1=(A 5 2+L 5 2)/10 := by
    simpa only [b5] using r.low 5 (by decide) 1 (by decide) (by decide)
  have f5 := high_odd_four (A 5 2) (L 5 2)
    (r.bounds 5 (by decide) 2 (by decide)).2.1 q5
    (by simpa only [v6,h5,Nat.add_zero] using ev5)
  have v5 : A 5 2=12 := f5.1
  have k5 : L 5 2=0 := f5.2

  have hv0 : H 0 2=0 := by
    have he : H 0 2=(A 0 2+H 0 1)/10 :=
      r.high 0 (by decide) 2 (by decide) (by decide)
    simpa only [v0,h0] using he
  have hv1 : H 1 2=0 := by
    have he : H 1 2=(A 1 2+H 1 1)/10 :=
      r.high 1 (by decide) 2 (by decide) (by decide)
    simpa only [v1,h1] using he
  have hv2 : H 2 2=0 := by
    have he : H 2 2=(A 2 2+H 2 1)/10 :=
      r.high 2 (by decide) 2 (by decide) (by decide)
    simpa only [v2,h2] using he
  have hv4 : H 4 2=1 := by
    have he : H 4 2=(A 4 2+H 4 1)/10 :=
      r.high 4 (by decide) 2 (by decide) (by decide)
    simpa only [v4,h4] using he

  -- N is one actual column, shared by both branches.
  have ev0 : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
    r.even 0 (by decide) (by decide) 2 (by decide) (by decide)
  have qk0 : L 0 2=(A 0 3+L 0 3)/10 :=
    r.low 0 (by decide) 2 (by decide) (by decide)
  have n0cases : A 0 3=3 ∨ A 0 3=12 :=
    even_zero_three (A 0 3) (L 0 3) (L 0 2)
      (r.bounds 0 (by decide) 3 (by decide)).1
      (r.bounds 0 (by decide) 3 (by decide)).2.1 qk0
      (by simpa only [v0,v1,hv0,Nat.zero_add,Nat.add_zero] using ev0)
  have en0 : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
    r.even 0 (by decide) (by decide) 3 (by decide) (by decide)
  have n1upper : A 1 3≤13 := first_even_upper
    (A 0 3) (L 0 3) ((A 0 4+H 0 3)%10) (A 1 3)
    n0cases (r.bounds 0 (by decide) 3 (by decide)).2.1
    (Nat.mod_lt _ (by decide)) en0
  have ev4 : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
    r.even 4 (by decide) (by decide) 2 (by decide) (by decide)
  have qk4 : 0=(A 4 3+L 4 3)/10 := by
    simpa only [k4] using r.low 4 (by decide) 2 (by decide) (by decide)
  have n4 : A 4 3=2 := nine_even_twelve (A 4 3) (L 4 3) qk4
    (by simpa only [v4,v5,k4,hv4,Nat.add_zero] using ev4)
  have qk5 : 0=(A 5 3+L 5 3)/10 := by
    simpa only [k5] using r.low 5 (by decide) 2 (by decide) (by decide)
  have n5upper : A 5 3≤9 := zero_quotient_upper (A 5 3) (L 5 3) qk5

  have ev2 : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
    r.even 2 (by decide) (by decide) 2 (by decide) (by decide)
  have qk2 : L 2 2=(A 2 3+L 2 3)/10 :=
    r.low 2 (by decide) 2 (by decide) (by decide)
  have qk1 : 1=(A 1 3+L 1 3)/10 := by
    simpa only [k1] using r.low 1 (by decide) 2 (by decide) (by decide)
  have en1 : A 2 3=(A 1 3+L 1 3)%10+A 1 3%10 := by
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    simpa only [hv1,Nat.add_zero] using he
  have qk3 : 1=(A 3 3+L 3 3)/10 := by
    simpa only [k3] using r.low 3 (by decide) 2 (by decide) (by decide)
  have en3 : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
    r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
  have hv3eq : H 3 2=(A 3 2+H 3 1)/10 :=
    r.high 3 (by decide) 2 (by decide) (by decide)

  rcases f3.1 with v3 | v3
  · -- V3=9: the accepted large-gap lemma will use this N window.
    have hv3 : H 3 2=0 := by simpa only [v3,h3] using hv3eq
    have n2cases : A 2 3=2 ∨ A 2 3=11 :=
      seven_even_nine (A 2 3) (L 2 3) (L 2 2)
        (r.bounds 2 (by decide) 3 (by decide)).1
        (r.bounds 2 (by decide) 3 (by decide)).2.1 qk2
        (by simpa only [v2,v3,hv2,Nat.add_zero] using ev2)
    have nf := high_odd_two_zero (A 3 3) (L 3 3)
      (r.bounds 3 (by decide) 3 (by decide)).2.1 qk3
      (by simpa only [n4,hv3,Nat.add_zero] using en3)
    exact Or.inr ⟨n2cases,nf.1,n4,nf.2,n5upper⟩
  · -- V3=14: the accepted small-jump lemma will use N0,N1,N2.
    have hv3 : H 3 2=1 := by simpa only [v3,h3] using hv3eq
    have n2cases : A 2 3=7 ∨ A 2 3=16 :=
      seven_even_fourteen (A 2 3) (L 2 3) (L 2 2)
        (r.bounds 2 (by decide) 3 (by decide)).1
        (r.bounds 2 (by decide) 3 (by decide)).2.1 qk2
        (by simpa only [v2,v3,hv2,Nat.add_zero] using ev2)
    have nf := limited_odd_seven (A 1 3) (L 1 3) (A 2 3)
      n1upper (r.bounds 1 (by decide) 3 (by decide)).2.1 qk1 en1 n2cases
    have n0 : A 0 3=3 := first_even_thirteen
      (A 0 3) (L 0 3) ((A 0 4+H 0 3)%10)
      n0cases (r.bounds 0 (by decide) 3 (by decide)).2.1
      (Nat.mod_lt _ (by decide))
      (by simpa only [nf.1] using en0)
    have ng := high_odd_two_one (A 3 3) (L 3 3)
      (r.bounds 3 (by decide) 3 (by decide)).1
      (r.bounds 3 (by decide) 3 (by decide)).2.1 qk3
      (by simpa only [n4,hv3] using en3)
    exact Or.inl ⟨n0,nf.1,nf.2.2,ng.1,v1⟩

/-- The eight actual observations are incompatible. Only source inlets
2,3,5,6 are hypotheses; source inlets0,1,4 follow from the equations.
The last row may be T and its inlet is unrestricted. -/
theorem no_even_zero_zero_zero_seven_fifteen_five_eleven_six {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hw0 : Fields.column E t (c-1)=0)
    (hw1 : Fields.column E (t+1) (c-1)=0)
    (hw2 : Fields.column E (t+2) (c-1)=0)
    (hw3 : Fields.column E (t+3) (c-1)=7)
    (hw4 : Fields.column E (t+4) (c-1)=15)
    (hw5 : Fields.column E (t+5) (c-1)=5)
    (hw6 : Fields.column E (t+6) (c-1)=11)
    (hw7 : Fields.column E (t+7) (c-1)=6)
    (hl2 : Fields.inlet E (t+2) (c-1)=0)
    (hl3 : Fields.inlet E (t+3) (c-1)=1)
    (hl5 : Fields.inlet E (t+5) (c-1)=1)
    (hl6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  have frame := depth_branches
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (actual_rules E h t c ht hc heven ho)
    ⟨hw0,hw1,hw2,hw3,hw4,hw5,hw6,hw7⟩ ⟨hl2,hl3,hl5,hl6⟩
  have hsub : c-2-1=c-3 := by omega
  rcases frame with ⟨n0,n1,n2,n3,v1⟩ | ⟨n2,n3,n4,j3,n5⟩
  · -- The SAME N column at c-3 is the small-jump column.
    have hv1eq : Fields.column E (t+1) (c-2)=3 := v1
    have hv1 : Fields.column E (t+1) (c-2)≤8 := by
      rw [hv1eq]
      decide
    have hs := EvenSmallJumpTurn.even_small_jump_forces_repeat
      E h t (c-2) 3 (by omega) (by omega) heven
      (by
        intro u hu hU
        have hou := ho u hu (by omega)
        omega)
      (by decide)
      (by simpa only [hsub] using n0)
      (by simpa only [hsub] using n1)
      (by simpa only [hsub] using n2) hv1
    have hs7 : Fields.column E (t+3) (c-3)=7 := by
      simpa only [hsub] using hs
    exact (by decide : (7:Nat)≠10) (hs7.symm.trans n3)
  · -- The SAME N column at c-3 is the large-gap column, two rows later.
    have h23 : t+2+1=t+3 := by omega
    have h24 : t+2+2=t+4 := by omega
    have h25 : t+2+3=t+5 := by omega
    have hs := EvenLargeGapTurn.even_gap_zero_inlet_bounds
      E h (t+2) (c-2) 2 9 (by omega) (by omega) (by omega)
      (by
        intro u hu hU
        have hou := ho u (by omega) (by omega)
        omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simpa only [hsub] using n2)
      (by simpa only [hsub,h23] using n3)
      (by simpa only [hsub,h23] using j3)
    have lower : Fields.column E (t+4) (c-3)+8≤
        Fields.column E (t+5) (c-3) := by
      simpa only [hsub,h24,h25] using hs.1
    have hn4eq : Fields.column E (t+4) (c-3)=2 := n4
    rw [hn4eq] at lower
    exact (by decide : ¬(10≤9)) (Nat.le_trans lower n5)

/-- Genuine First228 form. Laws are derived at t+7; no independent field,
transition, inlet-bound, return or periodicity premise is added. -/
theorem first228_no_even_zero_zero_zero_seven_fifteen_five_eleven_six
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hw0 : SpatialFourRigidity.column Q t (c-1)=0)
    (hw1 : SpatialFourRigidity.column Q (t+1) (c-1)=0)
    (hw2 : SpatialFourRigidity.column Q (t+2) (c-1)=0)
    (hw3 : SpatialFourRigidity.column Q (t+3) (c-1)=7)
    (hw4 : SpatialFourRigidity.column Q (t+4) (c-1)=15)
    (hw5 : SpatialFourRigidity.column Q (t+5) (c-1)=5)
    (hw6 : SpatialFourRigidity.column Q (t+6) (c-1)=11)
    (hw7 : SpatialFourRigidity.column Q (t+7) (c-1)=6)
    (hl2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hl3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hl5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hl6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_zero_zero_zero_seven_fifteen_five_eleven_six
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7
    hl2 hl3 hl5 hl6

#print axioms no_even_zero_zero_zero_seven_fifteen_five_eleven_six
#print axioms first228_no_even_zero_zero_zero_seven_fifteen_five_eleven_six
end UniformSixRelaxationProbe.EvenTripleZeroSevenTurn
