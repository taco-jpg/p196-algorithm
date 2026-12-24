import P196.UniformSixRelaxationProbe.EvenLargeGapTurn
import P196.UniformSixRelaxationProbe.EvenEightSixteenTurn

/-! A first-low-independent eight-row interval for actual fixed columns.
The low-one proof uses the same shared deeper columns and the general
large-gap bound. The low-zero branch reuses the accepted interval theorem.
The first and final observed inlets are unrestricted in the merged result.
No hidden-period or graph-coverage hypothesis is introduced. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenLowOne
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private structure EarlyLowOnePrefix (A L : Nat → Nat → Nat) : Prop where
  v0 : A 0 2=17
  v1 : A 1 2=11
  k1 : L 1 2=1
  v2 : A 2 2=4
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  n0 : A 0 3=3 ∨ A 0 3=12
  n1 : A 1 3=12
  j1 : L 1 3=0
  n2 : A 2 3=5

private structure LowOnePrefix (A L : Nat → Nat → Nat) : Prop where
  v0 : A 0 2=17
  v1 : A 1 2=11
  k1 : L 1 2=1
  v2 : A 2 2=4
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  v5 : A 5 2=3
  k5 : L 5 2=1
  v6 : A 6 2=7
  n0 : A 0 3=3 ∨ A 0 3=12
  n1 : A 1 3=12
  j1 : L 1 3=0
  n2 : A 2 3=5
  n34 : (A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3) ∨
    (A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12)

private theorem depth_low_one_early_prefix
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
    (inlets : L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) : EarlyLowOnePrefix A L := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6⟩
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
  have hw3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      odd 3 (by omega) (by omega) 1 (by omega) (by omega)
    have hs : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by omega) 1 (by omega) (by omega)
    have hb := bounds 3 (by omega) 0
    rw [w4,w3,b3] at he
    rw [w3] at hs
    omega
  have v0 : A 0 2=17 := by
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by omega) 1 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    rw [w1,w0,b0,hw0] at he
    rw [b0] at hl
    omega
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
  have hv0 : H 0 2=1 := by
    have hs : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by omega) 2 (by omega) (by omega)
    rw [v0,hw0] at hs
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
  have hv3 : H 3 2=1 := by
    have hs : H 3 2=(A 3 2+H 3 1)/10 :=
      high 3 (by omega) 2 (by omega) (by omega)
    rw [vk3.1,hw3] at hs
    omega
  have hv4 : H 4 2=0 := by
    have hs : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by omega) 2 (by omega) (by omega)
    rw [v4,hw4] at hs
    omega
  have n0 : A 0 3=3 ∨ A 0 3=12 := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by omega) 2 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    have hn := bounds 0 (by omega) 3
    rw [vk1.1,v0,hv0] at he
    have hm : (17+L 0 2)%10=7+L 0 2 := by omega
    rw [hm] at he
    have hk : L 0 2=0 ∨ L 0 2=1 := by omega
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
  exact ⟨v0,vk1.1,vk1.2,v2,vk3.1,vk3.2,v4,n0,nk12.1,nk12.2.1,nk12.2.2⟩

private theorem depth_low_one_late_prefix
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
    (early : EarlyLowOnePrefix A L)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7)
    (inlets : L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) : LowOnePrefix A L := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6⟩
  have v4 : A 4 2=0 := early.v4
  have vk3 : A 3 2=9 ∧ L 3 2=1 := ⟨early.v3,early.k3⟩
  have hw4 : H 4 1=0 := by
    have hs : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by omega) 1 (by omega) (by omega)
    have hb := bounds 4 (by omega) 0
    rw [w4] at hs
    omega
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
  have hw3 : H 3 1=1 := by
    have he : A 4 1=(A 3 1+L 3 1)%10+(A 3 1+H 3 0)%10 :=
      odd 3 (by omega) (by omega) 1 (by omega) (by omega)
    have hs : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by omega) 1 (by omega) (by omega)
    have hb := bounds 3 (by omega) 0
    rw [w4,w3,b3] at he
    rw [w3] at hs
    omega
  have v6 : A 6 2=7 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
    have hb := bounds 6 (by omega) 2
    rw [w7,w6,b6,hw6] at he
    rw [b6] at hl
    omega
  have vk5 : A 5 2=3 ∧ L 5 2=1 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by omega) 1 (by omega) (by omega)
    have hb := bounds 5 (by omega) 2
    rw [v6,hw5,Nat.add_zero] at he
    rw [b5] at hl
    have hsum : A 5 2+L 5 2<10 := by omega
    have hlt : A 5 2<10 := by omega
    rw [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hlt] at he
    omega
  have hv3 : H 3 2=1 := by
    have hs : H 3 2=(A 3 2+H 3 1)/10 :=
      high 3 (by omega) 2 (by omega) (by omega)
    rw [vk3.1,hw3] at hs
    omega
  have hv4 : H 4 2=0 := by
    have hs : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by omega) 2 (by omega) (by omega)
    rw [v4,hw4] at hs
    omega
  have n4 : A 4 3=3 ∨ A 4 3=12 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 4 2=(A 4 3+L 4 3)/10 :=
      low 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 2
    have hn := bounds 4 (by omega) 3
    rw [vk5.1,v4,hv4,Nat.zero_add,Nat.add_zero] at he
    have hm : L 4 2<10 := by omega
    rw [Nat.mod_eq_of_lt hm] at he
    have hk : L 4 2=0 ∨ L 4 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
      omega
  have n34 :
      (A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3) ∨
      (A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12) := by
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 3 2=(A 3 3+L 3 3)/10 :=
      low 3 (by omega) 2 (by omega) (by omega)
    have hb := bounds 3 (by omega) 3
    rw [hv3] at he
    rw [vk3.2] at hl
    have hq : (A 3 3+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 3+L 3 3) 10
    have hm1 := Nat.mod_add_div (A 3 3+1) 10
    rw [← hl] at hm0
    rw [hq] at hm1
    rcases n4 with hn | hn
    · left
      omega
    · right
      omega
  exact ⟨early.v0,early.v1,early.k1,early.v2,early.v3,early.k3,early.v4,
    vk5.1,vk5.2,v6,early.n0,early.n1,early.j1,early.n2,n34⟩

private theorem depth_low_one_gap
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
    (hp : EarlyLowOnePrefix A L) :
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

private theorem depth_low_one_weak_interval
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
    (hp : EarlyLowOnePrefix A L)
    (w5 : A 5 1=0) (w6 : A 6 1=0)
    (b5 : L 5 1=0) (b6 : L 6 1=0)
    (gap : A 2 3+8≤A 3 3 ∧ A 3 3≤A 2 3+10) :
    2≤A 7 1 ∧ A 7 1≤7 := by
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
  have sum6 : A 6 2+L 6 2<10 := by
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
    rw [b6] at hl
    omega
  have v6lt : A 6 2<10 := by omega
  have out6 : A 7 1=A 6 2 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
    simpa only [w6,b6,hw6,Nat.zero_add,Nat.add_zero,Nat.zero_mod,
      Nat.mod_eq_of_lt v6lt] using he
  have sum5 : A 5 2+L 5 2<10 := by
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by omega) 1 (by omega) (by omega)
    rw [b5] at hl
    omega
  have v5lt : A 5 2<10 := by omega
  have out5 : A 7 1=2*A 5 2+L 5 2 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by omega) (by omega) 2 (by omega) (by omega)
    simp only [hw5,Nat.add_zero,Nat.mod_eq_of_lt sum5,
      Nat.mod_eq_of_lt v5lt] at he
    omega
  have v5upper : A 5 2≤4 := by omega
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
  have n4bounds : 7≤A 4 3 ∧ A 4 3≤12 := by
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 3 (by omega) 3
    rw [hv3] at he
    have hq0 : (A 3 3+L 3 3)/10=1 := by omega
    have hq1 : (A 3 3+1)/10=1 := by omega
    have hm0 := Nat.mod_add_div (A 3 3+L 3 3) 10
    have hm1 := Nat.mod_add_div (A 3 3+1) 10
    rw [hq0] at hm0
    rw [hq1] at hm1
    omega
  have hv4 : H 4 2=0 := by
    have hs : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 1
    rw [hp.v4] at hs
    omega
  have he4 : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
    even 4 (by omega) (by omega) 2 (by omega) (by omega)
  have hk4lt : L 4 2<10 := by
    have hb := bounds 4 (by omega) 2
    omega
  simp only [hp.v4,hv4,Nat.zero_add,Nat.add_zero,
    Nat.mod_eq_of_lt hk4lt] at he4
  have n4high : 10≤A 4 3 := by
    by_cases hlt : A 4 3<10
    · rw [Nat.mod_eq_of_lt hlt] at he4
      omega
    · omega
  have k4one : L 4 2=1 := by
    have hl : L 4 2=(A 4 3+L 4 3)/10 :=
      low 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 3
    omega
  have hq4 : A 4 3/10=1 := by omega
  have hm4 := Nat.mod_add_div (A 4 3) 10
  rw [hq4] at hm4
  have v5range : 1≤A 5 2 ∧ A 5 2≤3 := by omega
  have hb5 := bounds 5 (by omega) 2
  omega

private theorem depth_low_one_tail_impossible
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
    (hp : LowOnePrefix A L) (hgap : A 2 3+8≤A 3 3) : False := by
  have hn : A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12 := by
    rcases hp.n34 with hn | hn
    · have hn2 := hp.n2
      omega
    · exact hn
  have hv2 : H 2 2=0 := by
    have he : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by omega) 2 (by omega) (by omega)
    have hb := bounds 2 (by omega) 1
    rw [hp.v2] at he
    omega
  have hn2 : H 2 3=0 := by
    have he : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by omega) 3 (by omega) (by omega)
    rw [hp.n2,hv2] at he
    omega
  have p2 : A 2 4=9 ∧ L 2 4=1 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 2 3=(A 2 4+L 2 4)/10 :=
      low 2 (by omega) 3 (by omega) (by omega)
    have hb3 := bounds 2 (by omega) 3
    have hb4 := bounds 2 (by omega) 4
    rw [hn.1,hp.n2,hn2,Nat.add_zero] at he
    have hm : (5+L 2 3)%10=5+L 2 3 := by omega
    rw [hm] at he
    have hj : L 2 3=0 ∨ L 2 3=1 := by omega
    rcases hj with hj | hj
    · rw [hj] at he
      have hr : A 2 4%10<10 := Nat.mod_lt _ (by decide)
      omega
    · rw [hj] at he hl
      omega
  have p3upper : A 3 4≤9 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      even 2 (by omega) (by omega) 4 (by omega) (by omega)
    have hr : (A 2 5+H 2 4)%10<10 := Nat.mod_lt _ (by decide)
    rw [p2.1,p2.2] at he
    omega
  have p3 : A 3 4=9 ∧ L 3 4=1 := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 :=
      low 3 (by omega) 3 (by omega) (by omega)
    have hb := bounds 3 (by omega) 4
    rw [hn.2.1] at hl
    omega
  have hn3 : H 3 3=1 := by
    have he : H 3 3=(A 3 3+H 3 2)/10 :=
      high 3 (by omega) 3 (by omega) (by omega)
    have hb := bounds 3 (by omega) 2
    rw [hn.1] at he
    omega
  have p4 : A 4 4=0 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by omega) (by omega) 4 (by omega) (by omega)
    rw [p3.1,p3.2,hn3] at he
    omega
  have j4 : L 4 3=0 := by
    have hl : L 4 3=(A 4 4+L 4 4)/10 :=
      low 4 (by omega) 3 (by omega) (by omega)
    have hb := bounds 4 (by omega) 4
    rw [p4] at hl
    omega
  have hn4 : H 4 3=1 := by
    have he : H 4 3=(A 4 3+H 4 2)/10 :=
      high 4 (by omega) 3 (by omega) (by omega)
    have hb := bounds 4 (by omega) 2
    rw [hn.2.2] at he
    omega
  have n5 : A 5 3=3 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by omega) (by omega) 3 (by omega) (by omega)
    rw [hn.2.2,j4,p4,hn4] at he
    omega
  have hl : L 5 2=(A 5 3+L 5 3)/10 :=
    low 5 (by omega) 2 (by omega) (by omega)
  have hb := bounds 5 (by omega) 3
  rw [hp.k5,n5] at hl
  omega

private theorem depth_low_one_interval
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
    (inlets : L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) :
    2≤A 7 1 ∧ A 7 1≤6 := by
  have early := depth_low_one_early_prefix A L H bounds low high even odd values inlets
  have gap := depth_low_one_gap A L H bounds low high even odd early
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6⟩
  have weak := depth_low_one_weak_interval A L H bounds low high even odd
    early w5 w6 b5 b6 gap
  have no7 : A 7 1≠7 := by
    intro h7
    have late := depth_low_one_late_prefix A L H bounds low high even odd early
      ⟨w0,w1,w2,w3,w4,w5,w6,h7⟩ ⟨b0,b1,b2,b3,b4,b5,b6⟩
    exact depth_low_one_tail_impossible A L H bounds low high even odd late gap.1
  omega

/-- The first-low-one interval; the last inlet is unrestricted. -/
theorem even_eight_sixteen_low_one_next_bounds {M T : Nat}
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
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    2≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤6 := by
  apply depth_low_one_interval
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
  · exact ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6⟩


/-- The identical interval with the FIRST inlet unrestricted, using the accepted low-zero branch. -/
theorem even_eight_sixteen_next_bounds {M T : Nat}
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
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    2≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤6 := by
  have hb := Physical.inlet_bound E h t (c-1) (by omega)
  have hcases : Fields.inlet E t (c-1)=0 ∨ Fields.inlet E t (c-1)=1 := by omega
  rcases hcases with hlow0 | hlow0
  · exact EvenEightSixteenTurn.even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6
  · exact even_eight_sixteen_low_one_next_bounds
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6


/-- The returned literal's seven ending is impossible for either first inlet. -/
theorem no_even_eight_sixteen_seven {M T : Nat}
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
    (hz7 : Fields.column E (t+7) (c-1)=7)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  have hb := even_eight_sixteen_next_bounds
    E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6
  omega


/-- The merged interval on the original First228 field. -/
theorem first228_even_eight_sixteen_next_bounds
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
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    2≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤6 := by
  exact even_eight_sixteen_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow1 hlow2 hlow3 hlow4 hlow5 hlow6


/-- The merged finite exclusion on the original First228 field. -/
theorem first228_no_even_eight_sixteen_seven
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
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=7)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_eight_sixteen_seven (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    hlow1 hlow2 hlow3 hlow4 hlow5 hlow6

#print axioms even_eight_sixteen_low_one_next_bounds
#print axioms even_eight_sixteen_next_bounds
#print axioms no_even_eight_sixteen_seven
#print axioms first228_even_eight_sixteen_next_bounds
#print axioms first228_no_even_eight_sixteen_seven
end UniformSixRelaxationProbe.EvenEightSixteenLowOne
