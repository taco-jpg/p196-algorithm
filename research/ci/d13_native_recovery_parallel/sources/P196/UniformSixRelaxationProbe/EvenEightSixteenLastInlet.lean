import P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets

/-! Complementary final-source-inlet branch for one actual eight-row field.
The first six source inlets and final target inlet are unrestricted.
The actual low6=1 branch has output6..8; the old low6=0 bound is reused.
All inward coefficients and carries belong to the SAME finite physical field.
No periodic hidden stream, realization, or sharpness witness is asserted. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenLastInlet
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option profiler true
set_option profiler.threshold 0

/-! Small scalar interfaces isolate arithmetic from unrelated quotients. -/
private theorem last_prefix_middle_cases
    (n j u : Nat) (hn : n≤18) (hj : j≤1)
    (hu : u=5 ∨ u=14) (hl : 1=(n+j)/10)
    (hs : u=(n+j)%10+(n+1)%10) :
    (n=12 ∧ j=0 ∧ u=5) ∨ (n=16 ∧ j=1 ∧ u=14) := by
  have hq : (n+1)/10=1 := by omega
  have hm0 := Nat.mod_add_div (n+j) 10
  have hm1 := Nat.mod_add_div (n+1) 10
  rw [← hl] at hm0
  rw [hq] at hm1
  have hf : u+19=2*n+j := by omega
  rcases hu with h5 | h14
  · left
    omega
  · right
    omega

private theorem last_prefix_first_upper
    (n j v r : Nat) (hn : n=3 ∨ n=12)
    (hj : j≤1) (hr : r<10) (hs : v=(n+j)%10+r) :
    v≤13 := by
  rcases hn with h3 | h12
  · rw [h3] at hs
    have hm : (3+j)%10=3+j := by omega
    rw [hm] at hs
    omega
  · rw [h12] at hs
    have hm : (12+j)%10=2+j := by omega
    rw [hm] at hs
    omega

private theorem last_frame_seven
    (n3 j3 n4 k4 : Nat) (hj3 : j3≤1)
    (hn4 : 7≤n4) (hv : 7=k4+n4)
    (hf : n4+19=2*n3+j3) :
    n4=7 ∧ k4=0 ∧ n3=13 ∧ j3=0 := by
  omega

private theorem last_frame_nine
    (n3 j3 n4 j4 k4 : Nat) (hj3 : j3≤1) (hj4 : j4≤1)
    (hk4 : k4≤1) (_hn4 : n4<10)
    (hv : 9=k4+n4) (hl : k4=(n4+j4)/10)
    (hf : n4+19=2*n3+j3) :
    n4=9 ∧ k4=0 ∧ j4=0 ∧ n3=14 ∧ j3=0 := by
  have hk : k4=0 := by
    by_cases hz : k4=0
    · exact hz
    · have hone : k4=1 := by omega
      rw [hone] at hl
      omega
  rw [hk] at hv hl
  omega

private theorem last_n4_below_ten
    (n4 j4 k4 v5 k5 v6 : Nat)
    (hn4 : n4≤12) (hj4 : j4≤1) (hk5 : k5≤1)
    (hv : v5=k4+n4%10) (hl : k4=(n4+j4)/10)
    (hout : v6=2*v5+k5) (hlo : 9≤v6) :
    n4<10 := by
  apply Decidable.byContradiction
  intro hn
  have hq : n4/10=1 := by omega
  have hk : k4=1 := by omega
  have hm := Nat.mod_add_div n4 10
  rw [hq] at hm
  omega

private theorem last_p2_thirteen
    (p e j : Nat) (hp : p≤18) (he : e≤1) (hj : j≤1)
    (hform : 13=5+j+p%10) (hlow : j=(p+e)/10) :
    p=8 ∨ p=17 := by
  have hbin : j=0 ∨ j=1 := by omega
  rcases hbin with hz | ho
  · left
    rw [hz] at hform hlow
    omega
  · right
    rw [ho] at hform hlow
    omega

private theorem last_p2_fourteen
    (p e j : Nat) (hp : p≤18) (he : e≤1) (hj : j≤1)
    (hform : 14=5+j+p%10) (hlow : j=(p+e)/10) :
    (p=9 ∧ e=0) ∨ p=18 := by
  have hbin : j=0 ∨ j=1 := by omega
  rcases hbin with hz | ho
  · left
    rw [hz] at hform hlow
    constructor <;> omega
  · right
    rw [ho] at hform hlow
    omega

private theorem last_p3_at_least_seven
    (p e q r : Nat) (he : e≤1)
    (hp : p=8 ∨ p=17) (hstep : q=(p+e)%10+r) :
    7≤q := by
  rcases hp with h8 | h17
  · rw [h8] at hstep
    have hm : (8+e)%10=8+e := by omega
    rw [hm] at hstep
    omega
  · rw [h17] at hstep
    have hm : (17+e)%10=7+e := by omega
    rw [hm] at hstep
    omega

private theorem last_p3_at_least_eight
    (p e q r : Nat) (he : e≤1)
    (hp : (p=9 ∧ e=0) ∨ p=18) (hstep : q=(p+e)%10+r) :
    8≤q := by
  rcases hp with h9 | h18
  · rw [h9.1,h9.2] at hstep
    omega
  · rw [h18] at hstep
    have hm : (18+e)%10=8+e := by omega
    rw [hm] at hstep
    omega

private theorem last_p4_large_residue
    (p e q : Nat) (he : e≤1) (hp : 7≤p) (hs : p+e<10)
    (hstep : q=(p+e)%10+(p+1)%10) :
    5≤q%10 := by
  by_cases hlast : p=9
  · have hz : e=0 := by omega
    rw [hlast,hz] at hstep
    have hq : q=9 := by omega
    rw [hq]
    decide
  · have hlt : p+1<10 := by omega
    rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hlt] at hstep
    have hqbounds : 15≤q ∧ q≤18 := by omega
    have hq : q/10=1 := by omega
    have hm := Nat.mod_add_div q 10
    rw [hq] at hm
    omega

private theorem last_p4_small_forces_nine
    (p e q f : Nat) (he : e≤1) (hp : 8≤p)
    (hs : p+e<10) (hq : q+f<10)
    (hstep : q=(p+e)%10+(p+1)%10) :
    p=9 ∧ e=0 ∧ q=9 := by
  have hp9 : p=9 := by
    apply Decidable.byContradiction
    intro hn
    have hp8 : p=8 := by omega
    rw [hp8] at hstep
    have hm : (8+e)%10=8+e := by omega
    rw [hm] at hstep
    omega
  have he0 : e=0 := by omega
  rw [hp9,he0] at hstep
  exact ⟨hp9,he0,by omega⟩

private theorem last_output_middle
    (v k out : Nat) (hk : k≤1) (hv : v=16+k)
    (hout : out=1+v%10) :
    6≤out ∧ out≤8 := by
  have hq : v/10=1 := by omega
  have hm := Nat.mod_add_div v 10
  rw [hq] at hm
  constructor <;> omega

private theorem last_zero_quotient
    (p e : Nat) (h : 0=(p+e)/10) : p+e<10 := by
  omega

private theorem last_n5_from_seven
    (j p n : Nat) (hj : j≤1) (hp : 5≤p%10)
    (hs : n=(7+j)%10+p%10) : 12≤n := by
  have hm : (7+j)%10=7+j := by omega
  rw [hm] at hs
  omega

private theorem last_positive_quotient_bit
    (n j k : Nat) (hn : 10≤n) (hk : k≤1)
    (hl : k=(n+j)/10) : k=1 := by
  omega

private theorem last_nine_sum
    (k : Nat) (h : 9+k<10) : k=0 := by
  omega

private theorem last_eighteen_quotient_ne_zero
    (j : Nat) : (18+j)/10≠0 := by
  omega

private theorem last_v5_cases
    (n k v e : Nat) (hn : 7≤n) (hv : v=k+n) (hs : v+e<10) :
    v=7 ∨ v=8 ∨ v=9 := by
  omega

private theorem last_n4_bounds
    (n j m : Nat) (hn : 13≤n ∧ n≤15) (hj : j≤1)
    (hf : m+19=2*n+j) : 7≤m ∧ m≤12 := by
  omega

private theorem last_odd_high_form
    (n j m : Nat) (hn : 13≤n ∧ n≤15) (hj : j≤1)
    (hs : m=(n+j)%10+(n+1)%10) : m+19=2*n+j := by
  have q0 : (n+j)/10=1 := by omega
  have q1 : (n+1)/10=1 := by omega
  have hm0 := Nat.mod_add_div (n+j) 10
  have hm1 := Nat.mod_add_div (n+1) 10
  rw [q0] at hm0
  rw [q1] at hm1
  omega

private theorem last_one_quotient_lower
    (n k : Nat) (hk : k≤1) (hl : 1=(n+k)/10) : 9≤n := by
  omega

/-- Common actual prefix, independent of the first and last source inlets.
The private prefix calculation of accepted LowOne is reused with its
first-inlet alternatives exposed; the general gap theorem is imported. -/
private structure CommonPrefix (A L : Nat → Nat → Nat) : Prop where
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  n0 : A 0 3=3 ∨ A 0 3=12
  n1 : A 1 3=12
  j1 : L 1 3=0
  n2 : A 2 3=5

private theorem depth_common_prefix
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0)
    (inlets : L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧ L 4 1=0) :
    CommonPrefix A L := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,_w6⟩
  rcases inlets with ⟨b1,b2,b3,b4⟩
  have hw0 : H 0 1=0 := by
    have hs : H 0 1=(A 0 1+H 0 0)/10 :=
      high 0 (by decide) 1 (by decide) (by decide)
    have hb := bounds 0 (by decide) 0
    rw [w0] at hs
    omega
  have hw1 : H 1 1=1 := by
    have hs : H 1 1=(A 1 1+H 1 0)/10 :=
      high 1 (by decide) 1 (by decide) (by decide)
    have hb := bounds 1 (by decide) 0
    rw [w1] at hs
    omega
  have hw2 : H 2 1=1 := by
    have hs : H 2 1=(A 2 1+H 2 0)/10 :=
      high 2 (by decide) 1 (by decide) (by decide)
    have hb := bounds 2 (by decide) 0
    rw [w2] at hs
    omega
  have hw4 : H 4 1=0 := by
    have hs : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by decide) 1 (by decide) (by decide)
    have hb := bounds 4 (by decide) 0
    rw [w4] at hs
    omega
  have hw3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      odd 3 (by decide) (by decide) 1 (by decide) (by decide)
    have hs : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by decide) 1 (by decide) (by decide)
    have hb := bounds 3 (by decide) 0
    rw [w4,w3,b3] at he
    rw [w3] at hs
    omega
  have v0 : (A 0 2=8 ∧ H 0 2=0) ∨ (A 0 2=17 ∧ H 0 2=1) := by
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by decide) 1 (by decide) (by decide)
    have hh : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by decide) 2 (by decide) (by decide)
    have hb := bounds 0 (by decide) 1
    have hv := bounds 0 (by decide) 2
    rw [w1,w0,hw0,Nat.add_zero] at he
    rw [hw0,Nat.add_zero] at hh
    have hbin : L 0 1=0 ∨ L 0 1=1 := by omega
    rcases hbin with hz | ho
    · left
      rw [hz] at he hl
      have hval : A 0 2=8 := by omega
      exact ⟨hval,by rw [hval] at hh; omega⟩
    · right
      rw [ho] at he hl
      have hval : A 0 2=17 := by omega
      exact ⟨hval,by rw [hval] at hh; omega⟩
  have v2 : A 2 2=4 := by
    have he : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
      even 2 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 2 1=(A 2 2+L 2 2)/10 :=
      low 2 (by decide) 1 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [w3,w2,b2,hw2] at he
    rw [b2] at hl
    omega
  have v4 : A 4 2=0 := by
    have he : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      even 4 (by decide) (by decide) 1 (by decide) (by decide)
    have hl : L 4 1=(A 4 2+L 4 2)/10 :=
      low 4 (by decide) 1 (by decide) (by decide)
    have hb := bounds 4 (by decide) 2
    rw [w5,w4,b4,hw4] at he
    rw [b4] at hl
    omega
  have vk1 : A 1 2=11 ∧ L 1 2=1 := by
    have he : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      odd 1 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 1 1=(A 1 2+L 1 2)/10 :=
      low 1 (by decide) 1 (by decide) (by decide)
    have hb := bounds 1 (by decide) 2
    rw [v2,hw1] at he
    rw [b1] at hl
    have hq : (A 1 2+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 1 2+L 1 2) 10
    have hm1 := Nat.mod_add_div (A 1 2+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    omega
  have vk3 : A 3 2=9 ∧ L 3 2=1 := by
    have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 3 1=(A 3 2+L 3 2)/10 :=
      low 3 (by decide) 1 (by decide) (by decide)
    have hb := bounds 3 (by decide) 2
    rw [v4,hw3] at he
    rw [b3] at hl
    have hq : (A 3 2+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 2+L 3 2) 10
    have hm1 := Nat.mod_add_div (A 3 2+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    omega
  have hv1 : H 1 2=1 := by
    have hs : H 1 2=(A 1 2+H 1 1)/10 :=
      high 1 (by decide) 2 (by decide) (by decide)
    rw [vk1.1,hw1] at hs
    omega
  have hv2 : H 2 2=0 := by
    have hs : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by decide) 2 (by decide) (by decide)
    rw [v2,hw2] at hs
    omega
  have n0 : A 0 3=3 ∨ A 0 3=12 := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by decide) 2 (by decide) (by decide)
    have hb := bounds 0 (by decide) 2
    have hn := bounds 0 (by decide) 3
    rw [vk1.1] at he
    have hk : L 0 2=0 ∨ L 0 2=1 := by omega
    rcases v0 with hv | hv
    · rw [hv.1,hv.2,Nat.add_zero] at he
      have hm : (8+L 0 2)%10=8+L 0 2 := by omega
      rw [hm] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        omega
      · right
        rw [hk] at he hl
        omega
    · rw [hv.1,hv.2] at he
      have hm : (17+L 0 2)%10=7+L 0 2 := by omega
      rw [hm] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        omega
      · right
        rw [hk] at he hl
        omega
  have n2 : A 2 3=5 ∨ A 2 3=14 := by
    have he : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      even 2 (by decide) (by decide) 2 (by decide) (by decide)
    have hl : L 2 2=(A 2 3+L 2 3)/10 :=
      low 2 (by decide) 2 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    have hn := bounds 2 (by decide) 3
    rw [vk3.1,v2,hv2] at he
    have hm : (4+L 2 2)%10=4+L 2 2 := by omega
    rw [hm] at he
    have hk : L 2 2=0 ∨ L 2 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
      omega
  have n12 :
      (A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5) ∨
      (A 1 3=16 ∧ L 1 3=1 ∧ A 2 3=14) := by
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      odd 1 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by decide) 2 (by decide) (by decide)
    have hb := bounds 1 (by decide) 3
    rw [hv1] at he
    rw [vk1.2] at hl
    exact last_prefix_middle_cases (A 1 3) (L 1 3) (A 2 3)
      hb.1 hb.2.1 n2 hl he
  have n1upper : A 1 3≤13 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 0 (by decide) 3
    have hr : (A 0 4+H 0 3)%10<10 := Nat.mod_lt _ (by decide)
    exact last_prefix_first_upper (A 0 3) (L 0 3) (A 1 3)
      ((A 0 4+H 0 3)%10) n0 hb.2.1 hr he
  have nk12 : A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5 := by
    rcases n12 with hn | hn
    · exact hn
    · omega
  exact ⟨vk3.1,vk3.2,v4,n0,nk12.1,nk12.2.1,nk12.2.2⟩

private theorem depth_common_gap
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (hp : CommonPrefix A L) :
    A 2 3+8≤A 3 3 ∧ A 3 3≤A 2 3+10 := by
  have hx0 : (A 0 3=3 ∧ H 0 3=0) ∨ (A 0 3=3+9 ∧ H 0 3=1) := by
    have hh : H 0 3=(A 0 3+H 0 2)/10 :=
      high 0 (by decide) 3 (by decide) (by decide)
    have hb := bounds 0 (by decide) 2
    rcases hp.n0 with hn | hn
    · left
      constructor
      · exact hn
      · rw [hn] at hh
        omega
    · right
      constructor
      · omega
      · rw [hn] at hh
        omega
  have hn1 : H 1 3=1 := by
    have hh : H 1 3=(A 1 3+H 1 2)/10 :=
      high 1 (by decide) 3 (by decide) (by decide)
    have hb := bounds 1 (by decide) 2
    rw [hp.n1] at hh
    omega
  have hn2 : H 2 3=0 := by
    have hh : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by decide) 3 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [hp.n2] at hh
    omega
  have hb0 := bounds 0 (by decide) 4
  have hb1 := bounds 1 (by decide) 4
  have hb2 := bounds 2 (by decide) 4
  have hg := EvenLargeGapTurn.scalar_gap_bounds
    3 9 (A 0 3) (A 2 3) (A 3 3) (L 0 3) (L 2 3) (H 0 3)
    (A 0 4) (L 0 4) (A 1 4) (L 1 4) (A 2 4) (L 2 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hx0 (by have h := hp.n2; omega)
    ⟨hb0.1,hb0.2.1,hb1.1,hb1.2.1,hb2.1,hb2.2.1⟩
    (low 0 (by decide) 3 (by decide) (by decide))
    (by
      have hl := low 1 (by decide) 3 (by decide) (by decide)
      rw [hp.j1] at hl
      exact hl.symm)
    (low 2 (by decide) 3 (by decide) (by decide))
    (by
      have he := even 0 (by decide) (by decide) 3 (by decide) (by decide)
      simpa only [hp.n1] using he)
    (by
      have he := even 2 (by decide) (by decide) 3 (by decide) (by decide)
      simpa only [hn2,Nat.add_zero] using he)
    (by
      have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
        even 0 (by decide) (by decide) 4 (by decide) (by decide)
      omega)
    (by
      have he := odd 1 (by decide) (by decide) 4 (by decide) (by decide)
      simpa only [hn1] using he)
  exact hg

private theorem depth_high_last_bounds
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (hp : CommonPrefix A L)
    (w5 : A 5 1=0) (w6 : A 6 1=0)
    (b5 : L 5 1=0) (b6 : L 6 1=1)
    (gap : A 2 3+8≤A 3 3 ∧ A 3 3≤A 2 3+10) :
    6≤A 7 1 ∧ A 7 1≤8 := by
  have hw5 : H 5 1=0 := by
    have hs : H 5 1=(A 5 1+H 5 0)/10 :=
      high 5 (by decide) 1 (by decide) (by decide)
    have hb := bounds 5 (by decide) 0
    rw [w5] at hs
    omega
  have hw6 : H 6 1=0 := by
    have hs : H 6 1=(A 6 1+H 6 0)/10 :=
      high 6 (by decide) 1 (by decide) (by decide)
    have hb := bounds 6 (by decide) 0
    rw [w6] at hs
    omega
  have out6 : A 7 1=1+A 6 2%10 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by decide) (by decide) 1 (by decide) (by decide)
    simpa only [w6,b6,hw6,Nat.zero_add,Nat.add_zero] using he
  have sum5 : A 5 2+L 5 2<10 := by
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by decide) 1 (by decide) (by decide)
    rw [b5] at hl
    exact last_zero_quotient (A 5 2) (L 5 2) hl
  have v5lt : A 5 2<10 := by omega
  have out5 : A 6 2=2*A 5 2+L 5 2 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    simp only [hw5,Nat.add_zero,Nat.mod_eq_of_lt sum5,
      Nat.mod_eq_of_lt v5lt] at he
    omega
  have v6lo : 9≤A 6 2 := by
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by decide) 1 (by decide) (by decide)
    have hb := bounds 6 (by decide) 2
    rw [b6] at hl
    exact last_one_quotient_lower (A 6 2) (L 6 2) hb.2.1 hl
  have n3bounds : 13≤A 3 3 ∧ A 3 3≤15 := by
    rw [hp.n2] at gap
    exact gap
  have hw3 : H 3 1=1 := by
    have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      odd 3 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := bounds 3 (by decide) 1
    rw [hp.v4,hp.v3,hp.k3] at he
    omega
  have hv3 : H 3 2=1 := by
    have hs : H 3 2=(A 3 2+H 3 1)/10 :=
      high 3 (by decide) 2 (by decide) (by decide)
    rw [hp.v3,hw3] at hs
    omega
  have hv4 : H 4 2=0 := by
    have hs : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by decide) 2 (by decide) (by decide)
    have hb := bounds 4 (by decide) 1
    rw [hp.v4] at hs
    omega
  have n4form : A 4 3+19=2*A 3 3+L 3 3 := by
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 3 (by decide) 3
    rw [hv3] at he
    exact last_odd_high_form (A 3 3) (L 3 3) (A 4 3)
      n3bounds hb.2.1 he
  have n4bounds : 7≤A 4 3 ∧ A 4 3≤12 :=
    last_n4_bounds (A 3 3) (L 3 3) (A 4 3) n3bounds
      (bounds 3 (by decide) 3).2.1 n4form
  have v5eq : A 5 2=L 4 2+A 4 3%10 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := bounds 4 (by decide) 2
    have hlt : L 4 2<10 := by omega
    simpa only [hp.v4,hv4,Nat.zero_add,Nat.add_zero,
      Nat.mod_eq_of_lt hlt] using he
  have n4lt : A 4 3<10 := by
    have hl : L 4 2=(A 4 3+L 4 3)/10 :=
      low 4 (by decide) 2 (by decide) (by decide)
    exact last_n4_below_ten (A 4 3) (L 4 3) (L 4 2)
      (A 5 2) (L 5 2) (A 6 2) n4bounds.2
      (bounds 4 (by decide) 3).2.1 (bounds 5 (by decide) 2).2.1
      v5eq hl out5 v6lo
  rw [Nat.mod_eq_of_lt n4lt] at v5eq
  have v5cases : A 5 2=7 ∨ A 5 2=8 ∨ A 5 2=9 :=
    last_v5_cases (A 4 3) (L 4 2) (A 5 2) (L 5 2)
      n4bounds.1 v5eq sum5
  have hn2 : H 2 3=0 := by
    have hs : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by decide) 3 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [hp.n2] at hs
    omega
  have hn3 : H 3 3=1 := by
    have hs : H 3 3=(A 3 3+H 3 2)/10 :=
      high 3 (by decide) 3 (by decide) (by decide)
    rw [hv3] at hs
    omega
  have hn4 : H 4 3=0 := by
    have hs : H 4 3=(A 4 3+H 4 2)/10 :=
      high 4 (by decide) 3 (by decide) (by decide)
    rw [hv4,Nat.add_zero] at hs
    omega
  have p2form : A 3 3=5+L 2 3+A 2 4%10 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 2 (by decide) 3
    have hm : (5+L 2 3)%10=5+L 2 3 := by omega
    simpa only [hp.n2,hn2,Nat.add_zero,hm] using he
  have p2low : L 2 3=(A 2 4+L 2 4)/10 :=
    low 2 (by decide) 3 (by decide) (by decide)
  have p3even : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
    even 2 (by decide) (by decide) 4 (by decide) (by decide)
  have p3low : L 3 3=(A 3 4+L 3 4)/10 :=
    low 3 (by decide) 3 (by decide) (by decide)
  have p4odd : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+1)%10 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    simpa only [hn3] using he
  have k4low : L 4 2=(A 4 3+L 4 3)/10 :=
    low 4 (by decide) 2 (by decide) (by decide)
  have p4low : L 4 3=(A 4 4+L 4 4)/10 :=
    low 4 (by decide) 3 (by decide) (by decide)
  have n5even : A 5 3=(A 4 3+L 4 3)%10+A 4 4%10 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by decide) (by decide) 3 (by decide) (by decide)
    simpa only [hn4,Nat.add_zero] using he
  have k5low : L 5 2=(A 5 3+L 5 3)/10 :=
    low 5 (by decide) 2 (by decide) (by decide)
  rcases v5cases with h7 | h8 | h9
  · have nf : A 4 3=7 ∧ L 4 2=0 ∧ A 3 3=13 ∧ L 3 3=0 :=
      last_frame_seven (A 3 3) (L 3 3) (A 4 3) (L 4 2)
        (bounds 3 (by decide) 3).2.1 n4bounds.1
        (by simpa only [h7] using v5eq) n4form
    have p2cases : A 2 4=8 ∨ A 2 4=17 := by
      have hb := bounds 2 (by decide) 3
      have hp2 := bounds 2 (by decide) 4
      have he := p2form
      rw [nf.2.2.1] at he
      exact last_p2_thirteen (A 2 4) (L 2 4) (L 2 3)
        hp2.1 hp2.2.1 hb.2.1 he p2low
    have p3lo : 7≤A 3 4 :=
      last_p3_at_least_seven (A 2 4) (L 2 4) (A 3 4)
        ((A 2 5+H 2 4)%10) (bounds 2 (by decide) 4).2.1
        p2cases p3even
    have p3sum : A 3 4+L 3 4<10 := by
      have hl := p3low
      rw [nf.2.2.2] at hl
      exact last_zero_quotient (A 3 4) (L 3 4) hl
    have p4rem : 5≤A 4 4%10 :=
      last_p4_large_residue (A 3 4) (L 3 4) (A 4 4)
        (bounds 3 (by decide) 4).2.1 p3lo p3sum p4odd
    have n5lo : 12≤A 5 3 :=
      last_n5_from_seven (L 4 3) (A 4 4) (A 5 3)
        (bounds 4 (by decide) 3).2.1 p4rem
        (by simpa only [nf.1] using n5even)
    have k5one : L 5 2=1 :=
      last_positive_quotient_bit (A 5 3) (L 5 3) (L 5 2)
        (Nat.le_trans (by decide : 10≤12) n5lo)
        (bounds 5 (by decide) 2).2.1 k5low
    have v6 : A 6 2=15 := by
      simpa only [h7,k5one] using out5
    rw [v6] at out6
    exact ⟨Nat.le_of_eq out6.symm,
      Nat.le_trans (Nat.le_of_eq out6) (by decide)⟩
  · exact last_output_middle (A 6 2) (L 5 2) (A 7 1)
      (bounds 5 (by decide) 2).2.1
      (by simpa only [h8] using out5) out6
  · have k5zero : L 5 2=0 :=
      last_nine_sum (L 5 2) (by simpa only [h9] using sum5)
    have nf : A 4 3=9 ∧ L 4 2=0 ∧ L 4 3=0 ∧
        A 3 3=14 ∧ L 3 3=0 :=
      last_frame_nine (A 3 3) (L 3 3) (A 4 3) (L 4 3) (L 4 2)
        (bounds 3 (by decide) 3).2.1
        (bounds 4 (by decide) 3).2.1 (bounds 4 (by decide) 2).2.1
        n4lt (by simpa only [h9] using v5eq) k4low n4form
    have p2cases : (A 2 4=9 ∧ L 2 4=0) ∨ A 2 4=18 := by
      have hb := bounds 2 (by decide) 3
      have hp2 := bounds 2 (by decide) 4
      have he := p2form
      rw [nf.2.2.2.1] at he
      exact last_p2_fourteen (A 2 4) (L 2 4) (L 2 3)
        hp2.1 hp2.2.1 hb.2.1 he p2low
    have p3lo : 8≤A 3 4 :=
      last_p3_at_least_eight (A 2 4) (L 2 4) (A 3 4)
        ((A 2 5+H 2 4)%10) (bounds 2 (by decide) 4).2.1
        p2cases p3even
    have p3sum : A 3 4+L 3 4<10 := by
      have hl := p3low
      rw [nf.2.2.2.2] at hl
      exact last_zero_quotient (A 3 4) (L 3 4) hl
    have p4sum : A 4 4+L 4 4<10 := by
      have hl := p4low
      rw [nf.2.2.1] at hl
      exact last_zero_quotient (A 4 4) (L 4 4) hl
    have pd := last_p4_small_forces_nine (A 3 4) (L 3 4)
      (A 4 4) (L 4 4) (bounds 3 (by decide) 4).2.1
      p3lo p3sum p4sum p4odd
    have n5eighteen : A 5 3=18 := by
      have he := n5even
      rw [nf.1,nf.2.2.1,pd.2.2] at he
      exact he
    rw [k5zero,n5eighteen] at k5low
    exact False.elim (last_eighteen_quotient_ne_zero (L 5 3) k5low.symm)

private theorem depth_last_high_interval
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0)
    (inlets : L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=1) :
    6≤A 7 1 ∧ A 7 1≤8 := by
  rcases inlets with ⟨b1,b2,b3,b4,b5,b6⟩
  have hp := depth_common_prefix A L H bounds low high even odd values
    ⟨b1,b2,b3,b4⟩
  have hg := depth_common_gap A L H bounds low high even odd hp
  exact depth_high_last_bounds A L H bounds low high even odd hp
    values.2.2.2.2.2.1 values.2.2.2.2.2.2 b5 b6 hg

/-- The actual last-source-inlet-one branch; all earlier inlet premises are derived. -/
theorem coefficient_prefix_high_last_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=1) :
    6≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤8 := by
  have hcol : c-1+1=c := by
    have hh := ho t (by omega) (by omega)
    omega
  have odd_step (i : Nat) (hi : i≤5) (hp : i%2=1) :
      Fields.column E (t+i+1) (c-1)=
        (Fields.column E (t+i) (c-1)+Fields.inlet E (t+i) (c-1))%10+
        (Fields.column E (t+i) (c-1)+Fields.high E (t+i) c)%10 := by
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [hg,Nat.sub_zero,hcol] using hs
  have hlow1 : Fields.inlet E (t+1) (c-1)=1 := by
    have he : Fields.column E (t+2) (c-1)=
        (Fields.column E (t+1) (c-1)+Fields.inlet E (t+1) (c-1))%10+
        (Fields.column E (t+1) (c-1)+Fields.high E (t+1) c)%10 := by
      simpa only [show t+1+1=t+2 by omega] using odd_step 1 (by omega) (by omega)
    have hb := Physical.inlet_bound E h (t+1) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+1) c (by omega)
    rw [hz2,hz1] at he
    omega
  have hlow3 : Fields.inlet E (t+3) (c-1)=1 := by
    have he : Fields.column E (t+4) (c-1)=
        (Fields.column E (t+3) (c-1)+Fields.inlet E (t+3) (c-1))%10+
        (Fields.column E (t+3) (c-1)+Fields.high E (t+3) c)%10 := by
      simpa only [show t+3+1=t+4 by omega] using odd_step 3 (by omega) (by omega)
    have hb := Physical.inlet_bound E h (t+3) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+3) c (by omega)
    rw [hz4,hz3] at he
    omega
  have hlow5 : Fields.inlet E (t+5) (c-1)=0 := by
    have he : Fields.column E (t+6) (c-1)=
        (Fields.column E (t+5) (c-1)+Fields.inlet E (t+5) (c-1))%10+
        (Fields.column E (t+5) (c-1)+Fields.high E (t+5) c)%10 := by
      simpa only [show t+5+1=t+6 by omega] using odd_step 5 (by omega) (by omega)
    have hb := Physical.inlet_bound E h (t+5) (c-1) (by omega)
    have hh := Physical.high_bound E h (t+5) c (by omega)
    rw [hz6,hz5] at he
    omega
  have hlow4 : Fields.inlet E (t+4) (c-1)=0 := by
    have hou := ho (t+4) (by omega) (by omega)
    have hov := ho (t+4+1) (by omega) (by omega)
    have hg : growth (t+4)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+4) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    have he : Fields.column E (t+5) (c-1)=
        (Fields.column E (t+4) (c-1)+Fields.inlet E (t+4) (c-1))%10+
        (Fields.column E (t+4) (c-1-1)+Fields.high E (t+4) (c-1-1+1))%10 := by
      simpa only [hg,show t+4+1=t+5 by omega] using hs
    have hb := Physical.inlet_bound E h (t+4) (c-1) (by omega)
    rw [hz5,hz4] at he
    omega
  have hlow2 : Fields.inlet E (t+2) (c-1)=0 := by
    apply Decidable.byContradiction
    intro hn
    have hb := Physical.inlet_bound E h (t+2) (c-1) (by omega)
    have hone : Fields.inlet E (t+2) (c-1)=1 := by omega
    exact EvenEightSixteenFreeInlets.no_high_third_any_first E h t c
      (by omega) hc heven
      (by intro u hu hU; have hou := ho u hu (by omega); omega)
      hz0 hz1 hz2 hz3 hz4 hz5 hlow1 hone hlow3 hlow4
  apply depth_last_high_interval
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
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
  · exact ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6⟩
  · exact ⟨hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩

/-- The high-last-inlet bound on the genuine original First228 field. -/
theorem first228_coefficient_prefix_high_last_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=1) :
    6≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤8 := by
  exact coefficient_prefix_high_last_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow6

/-- A necessary bound depending on the actual binary inlet, with no inlet premise. -/
theorem coefficient_prefix_binary_last_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0) :
    2+4*Fields.inlet E (t+6) (c-1)≤Fields.column E (t+7) (c-1) ∧
      Fields.column E (t+7) (c-1)≤6+2*Fields.inlet E (t+6) (c-1) := by
  have hb := Physical.inlet_bound E h (t+6) (c-1) (by omega)
  have hcases : Fields.inlet E (t+6) (c-1)=0 ∨
      Fields.inlet E (t+6) (c-1)=1 := by omega
  rcases hcases with hlow6 | hlow6
  · have h0 := EvenEightSixteenFreeInlets.coefficient_prefix_next_bounds
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow6
    simpa only [hlow6,Nat.mul_zero,Nat.add_zero] using h0
  · have h1 := coefficient_prefix_high_last_bounds
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow6
    simpa only [hlow6,Nat.mul_one] using h1

/-- The binary-dependent bound requires only First228 and the stated local margins/prefix. -/
theorem first228_coefficient_prefix_binary_last_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0) :
    2+4*Fields.inlet (edge228 Q) (t+6) (c-1)≤
        SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤
        6+2*Fields.inlet (edge228 Q) (t+6) (c-1) := by
  exact coefficient_prefix_binary_last_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6

#print axioms coefficient_prefix_high_last_bounds
#print axioms first228_coefficient_prefix_high_last_bounds
#print axioms coefficient_prefix_binary_last_bounds
#print axioms first228_coefficient_prefix_binary_last_bounds
end UniformSixRelaxationProbe.EvenEightSixteenLastInlet
