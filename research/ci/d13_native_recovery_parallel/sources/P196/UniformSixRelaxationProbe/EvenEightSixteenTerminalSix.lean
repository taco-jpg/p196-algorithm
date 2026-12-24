import P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets

/-! A forced next inlet after the actual prefix8,16,14,9,0,0,0,6
when source inlet6 is zero. All deeper coefficients/carries are from
the same actual field. The common prefix uses isolated Nat helpers;
the accepted general gap theorem is reused. No accepted interval is reproved.
No hidden periodicity, realization, or attainable endpoint is asserted. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenTerminalSix
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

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

private theorem depth_terminal_six_predecessor_bounds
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
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=6)
    (inlets : L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) :
    12≤A 7 2 ∧ A 7 2≤13 := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  rcases inlets with ⟨b1,b2,b3,b4,b5,b6⟩
  have bounds6 : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1 := by
    intro i hi d
    exact bounds i (by omega) d
  have low6 : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10 := by
    intro i hi d hd1 hd3
    exact low i (by omega) d hd1 hd3
  have hp := depth_common_prefix A L H bounds6 low6 high even odd
    ⟨w0,w1,w2,w3,w4,w5,w6⟩ ⟨b1,b2,b3,b4⟩
  have gap := depth_common_gap A L H bounds6 low6 high even odd hp
  have hw4 : H 4 1=0 := by
    have hs : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by decide) 1 (by decide) (by decide)
    have hb := bounds 4 (by decide) 0
    rw [w4] at hs
    omega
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
  have v6 : A 6 2=6 := by
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by decide) 1 (by decide) (by decide)
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b6] at hl
    have hvlt : A 6 2<10 := by omega
    simp only [w7,w6,b6,hw6,Nat.zero_add,Nat.add_zero,Nat.mod_eq_of_lt hvlt] at he
    omega
  have sum5 : A 5 2+L 5 2<10 := by
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by decide) 1 (by decide) (by decide)
    rw [b5] at hl
    omega
  have v5 : A 5 2=3 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := bounds 5 (by decide) 2
    have hvlt : A 5 2<10 := by omega
    rw [v6,hw5,Nat.add_zero,Nat.mod_eq_of_lt sum5,
      Nat.mod_eq_of_lt hvlt] at he
    omega
  have n3bounds : 13≤A 3 3 ∧ A 3 3≤15 := by
    rw [hp.n2] at gap
    omega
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
    rw [hp.v4,hw4] at hs
    omega
  have n4form : A 4 3+19=2*A 3 3+L 3 3 := by
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 3 (by decide) 3
    have q0 : (A 3 3+L 3 3)/10=1 := by omega
    have q1 : (A 3 3+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 3+L 3 3) 10
    have hm1 := Nat.mod_add_div (A 3 3+1) 10
    rw [q0] at hm0
    rw [q1] at hm1
    rw [hv3] at he
    omega
  have n4bounds : 7≤A 4 3 ∧ A 4 3≤12 := by
    have hb := bounds 3 (by decide) 3
    omega
  have v5eq : A 5 2=L 4 2+A 4 3%10 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by decide) (by decide) 2 (by decide) (by decide)
    have hb := bounds 4 (by decide) 2
    have hlt : L 4 2<10 := by omega
    simpa only [hp.v4,hv4,Nat.zero_add,Nat.add_zero,
      Nat.mod_eq_of_lt hlt] using he
  have n4 : A 4 3=12 := by
    have hb := bounds 4 (by decide) 2
    rw [v5] at v5eq
    by_cases hlt : A 4 3<10
    · rw [Nat.mod_eq_of_lt hlt] at v5eq
      omega
    · have hq : A 4 3/10=1 := by omega
      have hm := Nat.mod_add_div (A 4 3) 10
      rw [hq] at hm
      omega
  have n3 : A 3 3=15 := by
    have hb := bounds 3 (by decide) 3
    rw [n4] at n4form
    omega
  have j3 : L 3 3=1 := by
    rw [n3] at n4form
    omega
  have hn2 : H 2 3=0 := by
    have hs : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by decide) 3 (by decide) (by decide)
    have hb := bounds 2 (by decide) 2
    rw [hp.n2] at hs
    omega
  have p2data : A 2 4=9 ∧ L 2 3=1 ∧ L 2 4=1 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hl : L 2 3=(A 2 4+L 2 4)/10 :=
      low 2 (by decide) 3 (by decide) (by decide)
    have hj := bounds 2 (by decide) 3
    have hp2 := bounds 2 (by decide) 4
    have hlt : 5+L 2 3<10 := by omega
    simp only [n3,hp.n2,hn2,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he
    have hrem : A 2 4%10<10 := Nat.mod_lt _ (by omega)
    have hj2 : L 2 3=1 := by omega
    have hprem : A 2 4%10=9 := by omega
    have hm := Nat.mod_add_div (A 2 4) 10
    have hq : A 2 4/10≤1 := by omega
    have hpval : A 2 4=9 := by omega
    rw [hj2,hpval] at hl
    exact ⟨hpval,hj2,by omega⟩
  have p3lohi : A 3 4≤9 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hm : (A 2 5+H 2 4)%10<10 := Nat.mod_lt _ (by omega)
    rw [p2data.1,p2data.2.2] at he
    omega
  have p3data : A 3 4=9 ∧ L 3 4=1 := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 :=
      low 3 (by decide) 3 (by decide) (by decide)
    have hb := bounds 3 (by decide) 4
    rw [j3] at hl
    constructor <;> omega
  have hn3 : H 3 3=1 := by
    have hs : H 3 3=(A 3 3+H 3 2)/10 :=
      high 3 (by decide) 3 (by decide) (by decide)
    rw [n3,hv3] at hs
    omega
  have p4 : A 4 4=0 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by decide) (by decide) 4 (by decide) (by decide)
    rw [p3data.1,p3data.2,hn3] at he
    omega
  have j4 : L 4 3=0 := by
    have hl : L 4 3=(A 4 4+L 4 4)/10 :=
      low 4 (by decide) 3 (by decide) (by decide)
    have hb := bounds 4 (by decide) 4
    rw [p4] at hl
    omega
  have hn4 : H 4 3=1 := by
    have hs : H 4 3=(A 4 3+H 4 2)/10 :=
      high 4 (by decide) 3 (by decide) (by decide)
    rw [n4,hv4] at hs
    omega
  have n5 : A 5 3=3 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by decide) (by decide) 3 (by decide) (by decide)
    rw [n4,j4,p4,hn4] at he
    omega
  have hv5 : H 5 2=0 := by
    have hs : H 5 2=(A 5 2+H 5 1)/10 :=
      high 5 (by decide) 2 (by decide) (by decide)
    rw [v5,hw5] at hs
    omega
  have n6 : 6≤A 6 3 ∧ A 6 3≤7 := by
    have he : A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 :=
      odd 5 (by decide) (by decide) 3 (by decide) (by decide)
    have hb := bounds 5 (by decide) 3
    have hlt : 3+L 5 3<10 := by omega
    simp only [n5,hv5,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he
    constructor <;> omega
  have k6 : L 6 2=0 := by
    have hl : L 6 2=(A 6 3+L 6 3)/10 :=
      low 6 (by decide) 2 (by decide) (by decide)
    have hb := bounds 6 (by decide) 3
    omega
  have hv6 : H 6 2=0 := by
    have hs : H 6 2=(A 6 2+H 6 1)/10 :=
      high 6 (by decide) 2 (by decide) (by decide)
    rw [v6,hw6] at hs
    omega
  have v7 : 12≤A 7 2 ∧ A 7 2≤13 := by
    have he : A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 :=
      even 6 (by decide) (by decide) 2 (by decide) (by decide)
    have hlt : A 6 3<10 := by omega
    simp only [v6,k6,hv6,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he
    constructor <;> omega
  exact v7

/-- The actual preceding column at row7 lies in12..13. This coefficient
uses only source updates through row6, so row7 may be the final target. -/
theorem coefficient_prefix_six_predecessor_bounds {M T : Nat}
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
    (hz7 : Fields.column E (t+7) (c-1)=6)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    12≤Fields.column E (t+7) (c-2) ∧
      Fields.column E (t+7) (c-2)≤13 := by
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
  apply depth_terminal_six_predecessor_bounds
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
  · exact ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7⟩
  · exact ⟨hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩

/-- The next observed inlet is forced. Row7 is a source row here: the
strict t+7<T premise is required by inlet_step/inlet_bound in Fields.Laws. -/
theorem coefficient_prefix_six_forces_next_inlet {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7<T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=6)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    Fields.inlet E (t+7) (c-1)=1 := by
  have hv := coefficient_prefix_six_predecessor_bounds E h t c
    (by omega) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hl := Physical.inlet_step E h (t+7) (c-2)
    (by omega) (by omega) (by omega)
  have hb := Physical.inlet_bound E h (t+7) (c-2) (by omega)
  have hcol : c-2+1=c-1 := by omega
  rw [hcol] at hl
  omega

/-- The same original First228 field supplies a source contract through row7.
The generic terminal inlet requires strict source time, so Laws is requested
at horizon t+8 rather than treating row7 as an unconstrained final target. -/
theorem first228_coefficient_prefix_six_forces_next_inlet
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
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=6)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    Fields.inlet (edge228 Q) (t+7) (c-1)=1 := by
  exact coefficient_prefix_six_forces_next_inlet (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t c
    (by omega) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

/-- The same predecessor at row7 has next value4..7, so the actual
row8 quotient is zero. Row8 is a source; t+8<T is retained. -/
theorem coefficient_prefix_six_forces_second_inlet_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+8<T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=6)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    Fields.inlet E (t+8) (c-1)=0 := by
  have hv7 := coefficient_prefix_six_predecessor_bounds E h t c
    (by omega) hc heven
    (by intro u hu hU; exact ho u hu (by omega))
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hov := ho (t+7+1) (by omega) (by omega)
  have hcol1 : c-1+1=c := by omega
  have hcol2 : c-2+1=c-1 := by omega
  have hw7 : Fields.high E (t+7) (c-1)=0 := by
    have hs := Physical.high_step E h (t+7) (c-1)
      (by omega) (by omega) (by omega)
    have hb := Physical.high_bound E h (t+7) c (by omega)
    rw [hcol1,hz7] at hs
    omega
  have hv8 : 4≤Fields.column E (t+8) (c-2) ∧
      Fields.column E (t+8) (c-2)≤7 := by
    have hg : growth (t+7)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+7) (c-2)
      (by omega) (by omega) (by omega) (by omega)
    have he : Fields.column E (t+8) (c-2)=
        (Fields.column E (t+7) (c-2)+Fields.inlet E (t+7) (c-2))%10+
        Fields.column E (t+7) (c-2)%10 := by
      simpa only [hg,Nat.sub_zero,hcol2,hw7,Nat.add_zero,
        show t+7+1=t+8 by omega] using hs
    have hb := Physical.inlet_bound E h (t+7) (c-2) (by omega)
    have hq0 : (Fields.column E (t+7) (c-2)+
        Fields.inlet E (t+7) (c-2))/10=1 := by omega
    have hq1 : Fields.column E (t+7) (c-2)/10=1 := by omega
    have hm0 := Nat.mod_add_div (Fields.column E (t+7) (c-2)+
      Fields.inlet E (t+7) (c-2)) 10
    have hm1 := Nat.mod_add_div (Fields.column E (t+7) (c-2)) 10
    rw [hq0] at hm0
    rw [hq1] at hm1
    constructor <;> omega
  have hou8 := ho (t+8) (by omega) (by omega)
  have hl := Physical.inlet_step E h (t+8) (c-2)
    ht (by omega) (by omega)
  have hb := Physical.inlet_bound E h (t+8) (c-2) ht
  rw [hcol2] at hl
  omega

/-- Genuine First228 supplies the row8 source contract by taking horizon t+9. -/
theorem first228_coefficient_prefix_six_forces_second_inlet_zero
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=6)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    Fields.inlet (edge228 Q) (t+8) (c-1)=0 := by
  exact coefficient_prefix_six_forces_second_inlet_zero (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+9)) t c
    (by omega) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

/-- The forced actual inlet sharpens the following odd update. -/
theorem coefficient_prefix_six_next_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+8≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=6)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    13≤Fields.column E (t+8) (c-1) ∧
      Fields.column E (t+8) (c-1)≤14 := by
  have hlow7 := coefficient_prefix_six_forces_next_inlet E h t c
    (by omega) hc heven
    (by intro u hu hU; exact ho u hu (by omega))
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6
  have hou := ho (t+7) (by omega) (by omega)
  have hov := ho (t+7+1) (by omega) (by omega)
  have hcol : c-1+1=c := by omega
  have hg : growth (t+7)=0 := by unfold growth; omega
  have hs := Physical.column_step E h (t+7) (c-1)
    (by omega) (by omega) (by omega) (by omega)
  have he : Fields.column E (t+8) (c-1)=
      (6+1)%10+(6+Fields.high E (t+7) c)%10 := by
    simpa only [hg,Nat.sub_zero,hcol,show t+7+1=t+8 by omega,hz7,hlow7] using hs
  have hb := Physical.high_bound E h (t+7) c (by omega)
  constructor <;> omega

/-- Original First228 corollary; no replacement or periodic hidden witness. -/
theorem first228_coefficient_prefix_six_next_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=6)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    13≤SpatialFourRigidity.column Q (t+8) (c-1) ∧
      SpatialFourRigidity.column Q (t+8) (c-1)≤14 := by
  exact coefficient_prefix_six_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hlow6

#print axioms coefficient_prefix_six_predecessor_bounds
#print axioms coefficient_prefix_six_forces_next_inlet
#print axioms first228_coefficient_prefix_six_forces_next_inlet
#print axioms coefficient_prefix_six_forces_second_inlet_zero
#print axioms first228_coefficient_prefix_six_forces_second_inlet_zero
#print axioms coefficient_prefix_six_next_bounds
#print axioms first228_coefficient_prefix_six_next_bounds
end UniformSixRelaxationProbe.EvenEightSixteenTerminalSix
