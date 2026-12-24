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
      high 0 (by omega) 1 (by omega) (by omega)
    have hb := bounds 0 (by omega) 0
    rw [w0] at hs
    omega
  have hw1 : H 1 1=1 := by
    have hs : H 1 1=(A 1 1+H 1 0)/10 :=
      high 1 (by omega) 1 (by omega) (by omega)
    have hb := bounds 1 (by omega) 0
    rw [w1] at hs
    omega
  have hw2 : H 2 1=1 := by
    have hs : H 2 1=(A 2 1+H 2 0)/10 :=
      high 2 (by omega) 1 (by omega) (by omega)
    have hb := bounds 2 (by omega) 0
    rw [w2] at hs
    omega
  have hw4 : H 4 1=0 := by
    have hs : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by omega) 1 (by omega) (by omega)
    have hb := bounds 4 (by omega) 0
    rw [w4] at hs
    omega
  have hw3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      odd 3 (by omega) (by omega) 1 (by omega) (by omega)
    have hs : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by omega) 1 (by omega) (by omega)
    have hb := bounds 3 (by omega) 0
    rw [w4,w3,b3] at he
    rw [w3] at hs
    omega
  have v0 : (A 0 2=8 ∧ H 0 2=0) ∨ (A 0 2=17 ∧ H 0 2=1) := by
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by omega) 1 (by omega) (by omega)
    have hh : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by omega) 2 (by omega) (by omega)
    have hb := bounds 0 (by omega) 1
    have hv := bounds 0 (by omega) 2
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
      even 2 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 2 1=(A 2 2+L 2 2)/10 :=
      low 2 (by omega) 1 (by omega) (by omega)
    have hb := bounds 2 (by omega) 2
    rw [w3,w2,b2,hw2] at he
    rw [b2] at hl
    omega
  have v4 : A 4 2=0 := by
    have he : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      even 4 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 4 1=(A 4 2+L 4 2)/10 :=
      low 4 (by omega) 1 (by omega) (by omega)
    have hb := bounds 4 (by omega) 2
    rw [w5,w4,b4,hw4] at he
    rw [b4] at hl
    omega
  have vk1 : A 1 2=11 ∧ L 1 2=1 := by
    have he : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      odd 1 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 1 1=(A 1 2+L 1 2)/10 :=
      low 1 (by omega) 1 (by omega) (by omega)
    have hb := bounds 1 (by omega) 2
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
      odd 3 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 3 1=(A 3 2+L 3 2)/10 :=
      low 3 (by omega) 1 (by omega) (by omega)
    have hb := bounds 3 (by omega) 2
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
      high 1 (by omega) 2 (by omega) (by omega)
    rw [vk1.1,hw1] at hs
    omega
  have hv2 : H 2 2=0 := by
    have hs : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by omega) 2 (by omega) (by omega)
    rw [v2,hw2] at hs
    omega
  have n0 : A 0 3=3 ∨ A 0 3=12 := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by omega) 2 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    have hn := bounds 0 (by omega) 3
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
      even 2 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 2 2=(A 2 3+L 2 3)/10 :=
      low 2 (by omega) 2 (by omega) (by omega)
    have hb := bounds 2 (by omega) 2
    have hn := bounds 2 (by omega) 3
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
      odd 1 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by omega) 2 (by omega) (by omega)
    have hb := bounds 1 (by omega) 3
    rw [hv1] at he
    rw [vk1.2] at hl
    have hq : (A 1 3+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 1 3+L 1 3) 10
    have hm1 := Nat.mod_add_div (A 1 3+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    rcases n2 with hn | hn
    · left
      omega
    · right
      omega
  have n1upper : A 1 3≤13 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 0 (by omega) 3
    have hr : (A 0 4+H 0 3)%10<10 := Nat.mod_lt _ (by decide)
    rcases n0 with hn | hn
    · rw [hn] at he
      have hm : (3+L 0 3)%10=3+L 0 3 := by omega
      rw [hm] at he
      omega
    · rw [hn] at he
      have hm : (12+L 0 3)%10=2+L 0 3 := by omega
      rw [hm] at he
      omega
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
      high 0 (by omega) 3 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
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
      high 1 (by omega) 3 (by omega) (by omega)
    have hb := bounds 1 (by omega) 2
    rw [hp.n1] at hh
    omega
  have hn2 : H 2 3=0 := by
    have hh : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by omega) 3 (by omega) (by omega)
    have hb := bounds 2 (by omega) 2
    rw [hp.n2] at hh
    omega
  have hb0 := bounds 0 (by omega) 4
  have hb1 := bounds 1 (by omega) 4
  have hb2 := bounds 2 (by omega) 4
  have hg := EvenLargeGapTurn.scalar_gap_bounds
    3 9 (A 0 3) (A 2 3) (A 3 3) (L 0 3) (L 2 3) (H 0 3)
    (A 0 4) (L 0 4) (A 1 4) (L 1 4) (A 2 4) (L 2 4)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hx0 (by have h := hp.n2; omega)
    ⟨hb0.1,hb0.2.1,hb1.1,hb1.2.1,hb2.1,hb2.2.1⟩
    (low 0 (by omega) 3 (by omega) (by omega))
    (by
      have hl := low 1 (by omega) 3 (by omega) (by omega)
      rw [hp.j1] at hl
      exact hl.symm)
    (low 2 (by omega) 3 (by omega) (by omega))
    (by
      have he := even 0 (by omega) (by omega) 3 (by omega) (by omega)
      simpa only [hp.n1] using he)
    (by
      have he := even 2 (by omega) (by omega) 3 (by omega) (by omega)
      simpa only [hn2,Nat.add_zero] using he)
    (by
      have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
        even 0 (by omega) (by omega) 4 (by omega) (by omega)
      omega)
    (by
      have he := odd 1 (by omega) (by omega) 4 (by omega) (by omega)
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
      high 5 (by omega) 1 (by omega) (by omega)
    have hb := bounds 5 (by omega) 0
    rw [w5] at hs
    omega
  have hw6 : H 6 1=0 := by
    have hs : H 6 1=(A 6 1+H 6 0)/10 :=
      high 6 (by omega) 1 (by omega) (by omega)
    have hb := bounds 6 (by omega) 0
    rw [w6] at hs
    omega
  have out6 : A 7 1=1+A 6 2%10 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
    simpa only [w6,b6,hw6,Nat.zero_add,Nat.add_zero] using he
  have sum5 : A 5 2+L 5 2<10 := by
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by omega) 1 (by omega) (by omega)
    rw [b5] at hl
    omega
  have v5lt : A 5 2<10 := by omega
  have out5 : A 6 2=2*A 5 2+L 5 2 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by omega) (by omega) 2 (by omega) (by omega)
    simp only [hw5,Nat.add_zero,Nat.mod_eq_of_lt sum5,
      Nat.mod_eq_of_lt v5lt] at he
    omega
  have v6lo : 9≤A 6 2 := by
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
    have hb := bounds 6 (by omega) 2
    rw [b6] at hl
    omega
  have n3bounds : 13≤A 3 3 ∧ A 3 3≤15 := by
    rw [hp.n2] at gap
    omega
  have hw3 : H 3 1=1 := by
    have he : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      odd 3 (by omega) (by omega) 2 (by omega) (by omega)
    have hb := bounds 3 (by omega) 1
    rw [hp.v4,hp.v3,hp.k3] at he
    omega
  have hv3 : H 3 2=1 := by
    have hs : H 3 2=(A 3 2+H 3 1)/10 :=
      high 3 (by omega) 2 (by omega) (by omega)
    rw [hp.v3,hw3] at hs
    omega
  have hv4 : H 4 2=0 := by
    have hs : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 1
    rw [hp.v4] at hs
    omega
  have n4form : A 4 3+19=2*A 3 3+L 3 3 := by
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 3 (by omega) 3
    have q0 : (A 3 3+L 3 3)/10=1 := by omega
    have q1 : (A 3 3+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 3+L 3 3) 10
    have hm1 := Nat.mod_add_div (A 3 3+1) 10
    rw [q0] at hm0
    rw [q1] at hm1
    rw [hv3] at he
    omega
  have n4bounds : 7≤A 4 3 ∧ A 4 3≤12 := by
    have hb := bounds 3 (by omega) 3
    omega
  have v5eq : A 5 2=L 4 2+A 4 3%10 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by omega) (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 2
    have hlt : L 4 2<10 := by omega
    simpa only [hp.v4,hv4,Nat.zero_add,Nat.add_zero,
      Nat.mod_eq_of_lt hlt] using he
  have n4lt : A 4 3<10 := by
    apply Decidable.byContradiction
    intro hn
    have hl : L 4 2=(A 4 3+L 4 3)/10 :=
      low 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 3
    have hk5 := bounds 5 (by omega) 2
    have hq : A 4 3/10=1 := by omega
    have hk : L 4 2=1 := by omega
    have hm := Nat.mod_add_div (A 4 3) 10
    rw [hq] at hm
    omega
  rw [Nat.mod_eq_of_lt n4lt] at v5eq
  have v5cases : A 5 2=7 ∨ A 5 2=8 ∨ A 5 2=9 := by omega
  have hn2 : H 2 3=0 := by
    have hs : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by omega) 3 (by omega) (by omega)
    have hb := bounds 2 (by omega) 2
    rw [hp.n2] at hs
    omega
  have hn3 : H 3 3=1 := by
    have hs : H 3 3=(A 3 3+H 3 2)/10 :=
      high 3 (by omega) 3 (by omega) (by omega)
    rw [hv3] at hs
    omega
  have hn4 : H 4 3=0 := by
    have hs : H 4 3=(A 4 3+H 4 2)/10 :=
      high 4 (by omega) 3 (by omega) (by omega)
    rw [hv4,Nat.add_zero] at hs
    omega
  have p2form : A 3 3=5+L 2 3+A 2 4%10 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 2 (by omega) 3
    have hm : (5+L 2 3)%10=5+L 2 3 := by omega
    simpa only [hp.n2,hn2,Nat.add_zero,hm] using he
  have p2low : L 2 3=(A 2 4+L 2 4)/10 :=
    low 2 (by omega) 3 (by omega) (by omega)
  have p3even : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
    even 2 (by omega) (by omega) 4 (by omega) (by omega)
  have p3low : L 3 3=(A 3 4+L 3 4)/10 :=
    low 3 (by omega) 3 (by omega) (by omega)
  have p4odd : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+1)%10 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by omega) (by omega) 4 (by omega) (by omega)
    simpa only [hn3] using he
  have k4low : L 4 2=(A 4 3+L 4 3)/10 :=
    low 4 (by omega) 2 (by omega) (by omega)
  have p4low : L 4 3=(A 4 4+L 4 4)/10 :=
    low 4 (by omega) 3 (by omega) (by omega)
  have n5even : A 5 3=(A 4 3+L 4 3)%10+A 4 4%10 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by omega) (by omega) 3 (by omega) (by omega)
    simpa only [hn4,Nat.add_zero] using he
  have k5low : L 5 2=(A 5 3+L 5 3)/10 :=
    low 5 (by omega) 2 (by omega) (by omega)
  rcases v5cases with h7 | h8 | h9
  · have nf : A 4 3=7 ∧ L 4 2=0 ∧ A 3 3=13 ∧ L 3 3=0 := by
      have hb := bounds 3 (by omega) 3
      omega
    have p2cases : A 2 4=8 ∨ A 2 4=17 := by
      have hb := bounds 2 (by omega) 3
      have hp2 := bounds 2 (by omega) 4
      have hk : L 2 3=0 ∨ L 2 3=1 := by omega
      have he := p2form
      have hl := p2low
      rw [nf.2.2.1] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        omega
      · right
        rw [hk] at he hl
        omega
    have p3lo : 7≤A 3 4 := by
      have hb := bounds 2 (by omega) 4
      have he := p3even
      rcases p2cases with hp2 | hp2
      · rw [hp2] at he
        have hm : (8+L 2 4)%10=8+L 2 4 := by omega
        rw [hm] at he
        omega
      · rw [hp2] at he
        have hm : (17+L 2 4)%10=7+L 2 4 := by omega
        rw [hm] at he
        omega
    have p3sum : A 3 4+L 3 4<10 := by
      have hl := p3low
      rw [nf.2.2.2] at hl
      omega
    have p4rem : 5≤A 4 4%10 := by
      have hb := bounds 3 (by omega) 4
      have he := p4odd
      by_cases hlast : A 3 4=9
      · have hk : L 3 4=0 := by omega
        rw [hlast,hk] at he
        have hv : A 4 4=9 := by omega
        omega
      · have hlt : A 3 4+1<10 := by omega
        rw [Nat.mod_eq_of_lt p3sum,Nat.mod_eq_of_lt hlt] at he
        have hv : 15≤A 4 4 ∧ A 4 4≤18 := by omega
        have hq : A 4 4/10=1 := by omega
        have hm := Nat.mod_add_div (A 4 4) 10
        rw [hq] at hm
        omega
    have n5lo : 12≤A 5 3 := by
      have hb := bounds 4 (by omega) 3
      have he := n5even
      have hm : (7+L 4 3)%10=7+L 4 3 := by omega
      rw [nf.1,hm] at he
      omega
    have k5one : L 5 2=1 := by
      have hb := bounds 5 (by omega) 2
      omega
    have v6 : A 6 2=15 := by omega
    rw [v6] at out6
    constructor <;> omega
  · have hb := bounds 5 (by omega) 2
    have v6bounds : 16≤A 6 2 ∧ A 6 2≤17 := by omega
    have hq : A 6 2/10=1 := by omega
    have hm := Nat.mod_add_div (A 6 2) 10
    rw [hq] at hm
    constructor <;> omega
  · have k5zero : L 5 2=0 := by omega
    have nf : A 4 3=9 ∧ L 4 2=0 ∧ L 4 3=0 ∧
        A 3 3=14 ∧ L 3 3=0 := by
      have hb3 := bounds 3 (by omega) 3
      have hb4 := bounds 4 (by omega) 3
      have hk4 := bounds 4 (by omega) 2
      omega
    have p2cases : (A 2 4=9 ∧ L 2 4=0) ∨ A 2 4=18 := by
      have hb := bounds 2 (by omega) 3
      have hp2 := bounds 2 (by omega) 4
      have hk : L 2 3=0 ∨ L 2 3=1 := by omega
      have he := p2form
      have hl := p2low
      rw [nf.2.2.2.1] at he
      rcases hk with hk | hk
      · left
        rw [hk] at he hl
        constructor <;> omega
      · right
        rw [hk] at he hl
        omega
    have p3lo : 8≤A 3 4 := by
      have hb := bounds 2 (by omega) 4
      have he := p3even
      rcases p2cases with hp2 | hp2
      · rw [hp2.1,hp2.2] at he
        omega
      · rw [hp2] at he
        have hm : (18+L 2 4)%10=8+L 2 4 := by omega
        rw [hm] at he
        omega
    have p3sum : A 3 4+L 3 4<10 := by
      have hl := p3low
      rw [nf.2.2.2.2] at hl
      omega
    have p4sum : A 4 4+L 4 4<10 := by
      have hl := p4low
      rw [nf.2.2.1] at hl
      omega
    have p3nine : A 3 4=9 := by
      apply Decidable.byContradiction
      intro hn
      have hp3 : A 3 4=8 := by omega
      have hb := bounds 3 (by omega) 4
      have he := p4odd
      rw [hp3] at he
      have hm : (8+L 3 4)%10=8+L 3 4 := by omega
      rw [hm] at he
      omega
    have e3zero : L 3 4=0 := by omega
    have p4nine : A 4 4=9 := by
      have he := p4odd
      rw [p3nine,e3zero] at he
      omega
    have n5eighteen : A 5 3=18 := by
      have he := n5even
      rw [nf.1,nf.2.2.1,p4nine] at he
      omega
    rw [k5zero,n5eighteen] at k5low
    omega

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
