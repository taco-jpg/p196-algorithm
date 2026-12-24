import P196.UniformSixRelaxationProbe.EvenEightSixteenTurn

/-! A finite same-column obstruction for the successor twelve-row relaxation.
No periodicity of the hidden columns is assumed. -/
namespace UniformSixRelaxationProbe.EvenEightTwelveHidden
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private structure ForcedPrefix (A L : Nat → Nat → Nat) : Prop where
  v0 : A 0 2=13
  v1 : A 1 2=6
  k1 : L 1 2=0
  v2 : A 2 2=13
  v3 : A 3 2=9
  k3 : L 3 2=1
  v4 : A 4 2=0
  v5 : A 5 2=3
  k5 : L 5 2=1
  v6 : A 6 2=7
  n0 : A 0 3=2 ∨ A 0 3=11
  n1 : A 1 3=7
  j1 : L 1 3=0
  n2 : A 2 3=14
  n3 : A 3 3=11
  j3 : L 3 3=0
  n4 : A 4 3=3

private theorem depth_forced_prefix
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
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7)
    (inlets : L 0 1=1 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) : ForcedPrefix A L := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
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
  have hw2 : H 2 1=0 := by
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
  have v0 : A 0 2=13 := by
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by omega) 1 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    rw [w1,w0,b0,hw0] at he
    rw [b0] at hl
    omega
  have v2 : A 2 2=13 := by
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
  have v6 : A 6 2=7 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
    have hb := bounds 6 (by omega) 2
    rw [w7,w6,b6,hw6] at he
    rw [b6] at hl
    omega
  have vk1 : A 1 2=6 ∧ L 1 2=0 := by
    have he : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      odd 1 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 1 1=(A 1 2+L 1 2)/10 :=
      low 1 (by omega) 1 (by omega) (by omega)
    have hb := bounds 1 (by omega) 2
    rw [v2,hw1] at he
    rw [b1] at hl
    have hsum : A 1 2+L 1 2<10 := by omega
    rw [Nat.mod_eq_of_lt hsum] at he
    by_cases hv : A 1 2=9
    · rw [hv] at he
      omega
    · have hlt : A 1 2+1<10 := by omega
      rw [Nat.mod_eq_of_lt hlt] at he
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
  have hv0 : H 0 2=1 := by
    have hs : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by omega) 2 (by omega) (by omega)
    rw [v0,hw0] at hs
    omega
  have hv1 : H 1 2=0 := by
    have hs : H 1 2=(A 1 2+H 1 1)/10 :=
      high 1 (by omega) 2 (by omega) (by omega)
    rw [vk1.1,hw1] at hs
    omega
  have hv2 : H 2 2=1 := by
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
  have n0 : A 0 3=2 ∨ A 0 3=11 := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by omega) 2 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    have hn := bounds 0 (by omega) 3
    rw [vk1.1,v0,hv0] at he
    have hm : (13+L 0 2)%10=3+L 0 2 := by omega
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
    have hm : (13+L 2 2)%10=3+L 2 2 := by omega
    rw [hm] at he
    have hk : L 2 2=0 ∨ L 2 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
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
  have n12 :
      (A 1 3=2 ∧ L 1 3=1 ∧ A 2 3=5) ∨
      (A 1 3=7 ∧ L 1 3=0 ∧ A 2 3=14) := by
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      odd 1 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by omega) 2 (by omega) (by omega)
    have hb := bounds 1 (by omega) 3
    rw [hv1,Nat.add_zero] at he
    rw [vk1.2] at hl
    have hsum : A 1 3+L 1 3<10 := by omega
    have hlt : A 1 3<10 := by omega
    rw [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hlt] at he
    rcases n2 with hn | hn
    · left
      omega
    · right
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
  have no_first_branch
      (hn1 : A 1 3=2) (hj1 : L 1 3=1) (hn2 : A 2 3=5) : False := by
    have hh1 : H 1 3=0 := by
      have hs : H 1 3=(A 1 3+H 1 2)/10 :=
        high 1 (by omega) 3 (by omega) (by omega)
      rw [hn1,hv1] at hs
      omega
    have hh2 : H 2 3=0 := by
      have hs : H 2 3=(A 2 3+H 2 2)/10 :=
        high 2 (by omega) 3 (by omega) (by omega)
      rw [hn2,hv2] at hs
      omega
    have p0 : A 0 4=0 ∨ (A 0 4=9 ∧ L 0 4=1) := by
      have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
        even 0 (by omega) (by omega) 3 (by omega) (by omega)
      have hl : L 0 3=(A 0 4+L 0 4)/10 :=
        low 0 (by omega) 3 (by omega) (by omega)
      have hh : H 0 3=(A 0 3+H 0 2)/10 :=
        high 0 (by omega) 3 (by omega) (by omega)
      have hb := bounds 0 (by omega) 3
      have hp := bounds 0 (by omega) 4
      have hj : L 0 3=0 ∨ L 0 3=1 := by omega
      rcases n0 with hn | hn
      · have hg : H 0 3=0 := by
          rw [hn,hv0] at hh
          omega
        rw [hn1,hn,hg,Nat.add_zero] at he
        have hm : 2+L 0 3<10 := by omega
        rw [Nat.mod_eq_of_lt hm] at he
        left
        omega
      · have hg : H 0 3=1 := by
          rw [hn,hv0] at hh
          omega
        rw [hn1,hn,hg] at he
        rcases hj with hj | hj
        · left
          rw [hj] at he hl
          omega
        · right
          rw [hj] at he hl
          omega
    have p1upper : A 1 4≤10 := by
      have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
        even 0 (by omega) (by omega) 4 (by omega) (by omega)
      have hb := bounds 0 (by omega) 4
      have hr : (A 0 5+H 0 4)%10<10 := Nat.mod_lt _ (by decide)
      rcases p0 with hp | hp
      · rw [hp,Nat.zero_add] at he
        have hm : L 0 4<10 := by omega
        rw [Nat.mod_eq_of_lt hm] at he
        omega
      · rw [hp.1,hp.2] at he
        omega
    have p2lower : 5≤A 2 4 := by
      have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
        even 2 (by omega) (by omega) 3 (by omega) (by omega)
      have hb := bounds 2 (by omega) 3
      rw [hn2,hh2,Nat.add_zero] at he
      have hm : 5+L 2 3<10 := by omega
      rw [Nat.mod_eq_of_lt hm] at he
      have hp := Nat.mod_add_div (A 2 4) 10
      rcases n34 with hn | hn
      · omega
      · omega
    have pp12 : A 1 4=9 ∧ L 1 4=1 ∧ A 2 4=9 := by
      have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
        odd 1 (by omega) (by omega) 4 (by omega) (by omega)
      have hl : L 1 3=(A 1 4+L 1 4)/10 :=
        low 1 (by omega) 3 (by omega) (by omega)
      have hb := bounds 1 (by omega) 4
      rw [hh1,Nat.add_zero] at he
      rw [hj1] at hl
      have hp : A 1 4=9 ∨ A 1 4=10 := by omega
      rcases hp with hp | hp
      · rw [hp] at he hl
        omega
      · rw [hp] at he hl
        omega
    have np23 : A 3 3=15 ∧ L 3 3=1 ∧ A 4 3=12 ∧ L 2 4=1 := by
      have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
        even 2 (by omega) (by omega) 3 (by omega) (by omega)
      have hl : L 2 3=(A 2 4+L 2 4)/10 :=
        low 2 (by omega) 3 (by omega) (by omega)
      have hb := bounds 2 (by omega) 3
      have hp := bounds 2 (by omega) 4
      rw [hn2,pp12.2.2,hh2] at he
      rw [pp12.2.2] at hl
      have hm : 5+L 2 3<10 := by omega
      rw [Nat.mod_eq_of_lt hm] at he
      rcases n34 with hn | hn
      · omega
      · omega
    have p3 : A 3 4=9 ∧ L 3 4=1 := by
      have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
        even 2 (by omega) (by omega) 4 (by omega) (by omega)
      have hl : L 3 3=(A 3 4+L 3 4)/10 :=
        low 3 (by omega) 3 (by omega) (by omega)
      have hb := bounds 3 (by omega) 4
      have hr : (A 2 5+H 2 4)%10<10 := Nat.mod_lt _ (by decide)
      rw [pp12.2.2,np23.2.2.2] at he
      rw [np23.2.1] at hl
      omega
    have hh3 : H 3 3=1 := by
      have hs : H 3 3=(A 3 3+H 3 2)/10 :=
        high 3 (by omega) 3 (by omega) (by omega)
      rw [np23.1,hv3] at hs
      omega
    have p4 : A 4 4=0 := by
      have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
        odd 3 (by omega) (by omega) 4 (by omega) (by omega)
      rw [p3.1,p3.2,hh3] at he
      omega
    have j4 : L 4 3=0 := by
      have hl : L 4 3=(A 4 4+L 4 4)/10 :=
        low 4 (by omega) 3 (by omega) (by omega)
      have hb := bounds 4 (by omega) 4
      rw [p4] at hl
      omega
    have hh4 : H 4 3=1 := by
      have hs : H 4 3=(A 4 3+H 4 2)/10 :=
        high 4 (by omega) 3 (by omega) (by omega)
      rw [np23.2.2.1,hv4] at hs
      omega
    have n5 : A 5 3=3 := by
      have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
        even 4 (by omega) (by omega) 3 (by omega) (by omega)
      rw [np23.2.2.1,j4,p4,hh4] at he
      omega
    have hl : L 5 2=(A 5 3+L 5 3)/10 :=
      low 5 (by omega) 2 (by omega) (by omega)
    have hb := bounds 5 (by omega) 3
    rw [vk5.2,n5] at hl
    omega
  have nf : A 1 3=7 ∧ L 1 3=0 ∧ A 2 3=14 := by
    rcases n12 with hn | hn
    · exact False.elim (no_first_branch hn.1 hn.2.1 hn.2.2)
    · exact hn
  have n3upper : A 3 3≤14 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 2 (by omega) 3
    have hr : (A 2 4+H 2 3)%10<10 := Nat.mod_lt _ (by decide)
    rw [nf.2.2] at he
    have hm : (14+L 2 3)%10≤5 := by omega
    omega
  have nf34 : A 3 3=11 ∧ L 3 3=0 ∧ A 4 3=3 := by
    rcases n34 with hn | hn
    · exact hn
    · omega
  exact ⟨v0,vk1.1,vk1.2,v2,vk3.1,vk3.2,v4,vk5.1,vk5.2,v6,
    n0,nf.1,nf.2.1,nf.2.2,nf34.1,nf34.2.1,nf34.2.2⟩

/-! Complementary branch of the twelve-row physical obstruction.
This fragment belongs inside namespace
UniformSixRelaxationProbe.EvenEightTwelveHidden. -/

private theorem complementary_prefix_impossible
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤10 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤10 → ∀ d, 1≤d → d≤5 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤10 → ∀ d, 1≤d → d≤5 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤10 → i%2=0 → ∀ d, 1≤d → d≤6 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤9 → i%2=1 → ∀ d, 1≤d → d≤6 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧
      A 8 1=15 ∧ A 9 1=5 ∧ A 10 1=11 ∧ A 11 1=4)
    (inlets : L 0 1=1 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧
      L 8 1=0 ∧ L 9 1=1 ∧ L 10 1=0)
    (n0 : A 0 3=2 ∨ A 0 3=11)
    (n1 : A 1 3=7) (j1 : L 1 3=0)
    (n2 : A 2 3=14) (n3 : A 3 3=11) (j3 : L 3 3=0)
    (n4 : A 4 3=3)
    (v5 : A 5 2=3) (k5 : L 5 2=1) (v6 : A 6 2=7) :
    False := by
  rcases values with
    ⟨_w0,_w1,_w2,_w3,_w4,_w5,_w6,w7,w8,w9,w10,w11⟩
  rcases inlets with
    ⟨_b0,_b1,_b2,_b3,_b4,_b5,_b6,b7,b8,b9,b10⟩
  have hz (i d : Nat) (hi : i≤10) (hd : 1≤d) (hd5 : d≤5)
      (ha : A i d≤8) : H i d=0 := by
    have hs := high i hi d hd hd5
    have hb := (bounds i hi (d-1)).2.2
    omega
  have hu (i d : Nat) (hi : i≤10) (hd : 1≤d) (hd5 : d≤5)
      (ha : 10≤A i d) : H i d=1 := by
    have hs := high i hi d hd hd5
    have hb := bounds i hi d
    have hc := (bounds i hi (d-1)).2.2
    omega
  have hn1 : H 1 3=0 := hz 1 3 (by omega) (by omega) (by omega) (by omega)
  have hn2 : H 2 3=1 := hu 2 3 (by omega) (by omega) (by omega) (by omega)
  have hn3 : H 3 3=1 := hu 3 3 (by omega) (by omega) (by omega) (by omega)
  have hn4 : H 4 3=0 := hz 4 3 (by omega) (by omega) (by omega) (by omega)
  have hv5 : H 5 2=0 := hz 5 2 (by omega) (by omega) (by omega) (by omega)
  have hv6 : H 6 2=0 := hz 6 2 (by omega) (by omega) (by omega) (by omega)

  have p0 : A 0 4=5 ∨ A 0 4=14 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 0 3=(A 0 4+L 0 4)/10 :=
      low 0 (by omega) 3 (by omega) (by omega)
    have hb3 := bounds 0 (by omega) 3
    have hb4 := bounds 0 (by omega) 4
    have hj : L 0 3=0 ∨ L 0 3=1 := by omega
    rcases n0 with hn | hn
    · have hh : H 0 3=0 := hz 0 3 (by omega) (by omega) (by omega) (by omega)
      rw [n1,hn,hh,Nat.add_zero] at he
      rcases hj with hj | hj
      · rw [hj] at he hl
        omega
      · rw [hj] at he hl
        omega
    · have hh : H 0 3=1 := hu 0 3 (by omega) (by omega) (by omega) (by omega)
      rw [n1,hn,hh] at he
      rcases hj with hj | hj
      · rw [hj] at he hl
        omega
      · rw [hj] at he hl
        omega

  have p1lower : 4≤A 1 4 := by
    have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
      even 0 (by omega) (by omega) 4 (by omega) (by omega)
    have hb := bounds 0 (by omega) 4
    rcases p0 with hp | hp
    · rw [hp] at he
      omega
    · rw [hp] at he
      omega
  have p1sum : A 1 4+L 1 4<10 := by
    have hl : L 1 3=(A 1 4+L 1 4)/10 :=
      low 1 (by omega) 3 (by omega) (by omega)
    rw [j1] at hl
    omega
  have p12eq : A 2 4=2*A 1 4+L 1 4 := by
    have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
      odd 1 (by omega) (by omega) 4 (by omega) (by omega)
    have hp : A 1 4<10 := by omega
    rw [hn1,Nat.add_zero,Nat.mod_eq_of_lt p1sum,Nat.mod_eq_of_lt hp] at he
    omega
  have p2 : A 2 4=15 := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 2 3=(A 2 4+L 2 4)/10 :=
      low 2 (by omega) 3 (by omega) (by omega)
    have hb3 := bounds 2 (by omega) 3
    have hb4 := bounds 2 (by omega) 4
    have hj : L 2 3=0 ∨ L 2 3=1 := by omega
    rw [n3,n2,hn2] at he
    rcases hj with hj | hj
    · rw [hj] at he hl
      omega
    · rw [hj] at he hl
      omega
  have p1 : A 1 4=7 ∧ L 1 4=1 := by
    have hb := bounds 1 (by omega) 4
    omega
  have hp1 : H 1 4=0 := hz 1 4 (by omega) (by omega) (by omega) (by omega)
  have hp2 : H 2 4=1 := hu 2 4 (by omega) (by omega) (by omega) (by omega)

  have q0 : A 0 5=2 ∨ A 0 5=11 := by
    have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
      even 0 (by omega) (by omega) 4 (by omega) (by omega)
    have hl : L 0 4=(A 0 5+L 0 5)/10 :=
      low 0 (by omega) 4 (by omega) (by omega)
    have hb4 := bounds 0 (by omega) 4
    have hb5 := bounds 0 (by omega) 5
    have hj : L 0 4=0 ∨ L 0 4=1 := by omega
    rcases p0 with hp | hp
    · have hh : H 0 4=0 := hz 0 4 (by omega) (by omega) (by omega) (by omega)
      rw [p1.1,hp,hh,Nat.add_zero] at he
      rcases hj with hj | hj
      · rw [hj] at he hl
        omega
      · rw [hj] at he hl
        omega
    · have hh : H 0 4=1 := hu 0 4 (by omega) (by omega) (by omega) (by omega)
      rw [p1.1,hp,hh] at he
      rcases hj with hj | hj
      · rw [hj] at he hl
        omega
      · rw [hj] at he hl
        omega
  have q1bounds : 9≤A 1 5 ∧ A 1 5≤12 := by
    have he : A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 :=
      even 0 (by omega) (by omega) 5 (by omega) (by omega)
    have hl : L 1 4=(A 1 5+L 1 5)/10 :=
      low 1 (by omega) 4 (by omega) (by omega)
    have hb0 := bounds 0 (by omega) 5
    have hb1 := bounds 1 (by omega) 5
    have hr : (A 0 6+H 0 5)%10<10 := Nat.mod_lt _ (by decide)
    rw [p1.2] at hl
    rcases q0 with hq | hq
    · rw [hq] at he
      omega
    · rw [hq] at he
      omega
  have q1quot : (A 1 5+L 1 5)/10=1 := by
    have hl : L 1 4=(A 1 5+L 1 5)/10 :=
      low 1 (by omega) 4 (by omega) (by omega)
    rw [p1.2] at hl
    omega
  have q12odd : A 2 5=(A 1 5+L 1 5)%10+A 1 5%10 := by
    have he : A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 :=
      odd 1 (by omega) (by omega) 5 (by omega) (by omega)
    simpa only [hp1,Nat.add_zero] using he
  have q1cases : A 1 5=9 ∨ A 1 5=10 ∨ A 1 5=11 ∨ A 1 5=12 := by omega
  have q2cases : A 2 5≤5 ∨ A 2 5=9 := by
    have hb := bounds 1 (by omega) 5
    rcases q1cases with hq | hq | hq | hq <;>
      rw [hq] at q12odd q1quot <;> omega
  have q2two (hq : A 2 5=2) : A 1 5=11 ∧ L 1 5=0 := by
    have hb := bounds 1 (by omega) 5
    rcases q1cases with hq1 | hq1 | hq1 | hq1 <;>
      rw [hq1] at q12odd q1quot <;> omega

  have p3sum : A 3 4+L 3 4<10 := by
    have hl : L 3 3=(A 3 4+L 3 4)/10 :=
      low 3 (by omega) 3 (by omega) (by omega)
    rw [j3] at hl
    omega
  have p23even : A 3 4=(15+L 2 4)%10+(A 2 5+1)%10 := by
    have he : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      even 2 (by omega) (by omega) 4 (by omega) (by omega)
    simpa only [p2,hp2] using he
  have ell2quot : L 2 4=(A 2 5+L 2 5)/10 :=
    low 2 (by omega) 4 (by omega) (by omega)
  have p3lower : 5≤A 3 4 := by
    have hb4 := bounds 2 (by omega) 4
    have hb5 := bounds 2 (by omega) 5
    rcases q2cases with hq | hq
    · have hl : L 2 4=0 := by omega
      have hlt : A 2 5+1<10 := by omega
      rw [hl,Nat.mod_eq_of_lt hlt] at p23even
      omega
    · rw [hq] at p23even
      omega
  have p34odd : A 4 4=A 3 4+L 3 4+(A 3 4+1)%10 := by
    have he : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by omega) (by omega) 4 (by omega) (by omega)
    simpa only [hn3,Nat.mod_eq_of_lt p3sum] using he
  have n45even : A 5 3=3+L 4 3+A 4 4%10 := by
    have he : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 4 (by omega) 3
    have hlt : 3+L 4 3<10 := by omega
    simpa only [n4,hn4,Nat.add_zero,Nat.mod_eq_of_lt hlt] using he
  have j4quot : L 4 3=(A 4 4+L 4 4)/10 :=
    low 4 (by omega) 3 (by omega) (by omega)
  have n5quot : (A 5 3+L 5 3)/10=1 := by
    have hl : L 5 2=(A 5 3+L 5 3)/10 :=
      low 5 (by omega) 2 (by omega) (by omega)
    rw [k5] at hl
    omega
  have n5lower : 9≤A 5 3 := by
    have hb := bounds 5 (by omega) 3
    omega
  have p3ge : 7≤A 3 4 := by
    have hb3 := bounds 3 (by omega) 4
    have hb4 := bounds 4 (by omega) 4
    have hj4 := bounds 4 (by omega) 3
    by_cases hp : 7≤A 3 4
    · exact hp
    · have hcases : A 3 4=5 ∨ A 3 4=6 := by omega
      have hlcases : L 3 4=0 ∨ L 3 4=1 := by omega
      rcases hcases with hp3 | hp3 <;>
        rcases hlcases with hl3 | hl3 <;>
        rw [hp3,hl3] at p34odd <;> omega
  have q2p3 : 1≤A 2 5 ∧ A 2 5≤3 ∧ L 2 4=0 ∧ A 3 4=6+A 2 5 := by
    have hb4 := bounds 2 (by omega) 4
    have hb5 := bounds 2 (by omega) 5
    rcases q2cases with hq | hq
    · have hl : L 2 4=0 := by omega
      have hlt : A 2 5+1<10 := by omega
      rw [hl,Nat.mod_eq_of_lt hlt] at p23even
      omega
    · rw [hq] at p23even
      omega

  have hw7 : H 7 1=0 := hz 7 1 (by omega) (by omega) (by omega) (by omega)
  have hw8 : H 8 1=1 := hu 8 1 (by omega) (by omega) (by omega) (by omega)
  have hw9 : H 9 1=0 := hz 9 1 (by omega) (by omega) (by omega) (by omega)
  have hw10 : H 10 1=1 := hu 10 1 (by omega) (by omega) (by omega) (by omega)
  have vk8 : A 8 2=9 ∧ L 8 2=0 := by
    have he : A 9 1=(A 8 1+L 8 1)%10+(A 8 2+H 8 1)%10 :=
      even 8 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 8 1=(A 8 2+L 8 2)/10 :=
      low 8 (by omega) 1 (by omega) (by omega)
    have hb := bounds 8 (by omega) 2
    rw [w9,w8,b8,hw8] at he
    rw [b8] at hl
    omega
  have v10 : A 10 2=2 := by
    have he : A 11 1=(A 10 1+L 10 1)%10+(A 10 2+H 10 1)%10 :=
      even 10 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 10 1=(A 10 2+L 10 2)/10 :=
      low 10 (by omega) 1 (by omega) (by omega)
    have hb := bounds 10 (by omega) 2
    rw [w11,w10,b10,hw10] at he
    rw [b10] at hl
    omega
  have vk9 : A 9 2=11 ∧ L 9 2=0 := by
    have he : A 10 2=(A 9 2+L 9 2)%10+(A 9 2+H 9 1)%10 :=
      odd 9 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 9 1=(A 9 2+L 9 2)/10 :=
      low 9 (by omega) 1 (by omega) (by omega)
    have hb := bounds 9 (by omega) 2
    rw [v10,hw9,Nat.add_zero] at he
    rw [b9] at hl
    by_cases h9 : A 9 2=9
    · rw [h9] at he hl
      omega
    · have hq : A 9 2/10=1 := by omega
      have hq' : (A 9 2+L 9 2)/10=1 := by omega
      have hm := Nat.mod_add_div (A 9 2) 10
      have hm' := Nat.mod_add_div (A 9 2+L 9 2) 10
      rw [hq] at hm
      rw [hq'] at hm'
      omega
  have hv8 : H 8 2=1 := by
    have hs : H 8 2=(A 8 2+H 8 1)/10 :=
      high 8 (by omega) 2 (by omega) (by omega)
    rw [vk8.1,hw8] at hs
    omega
  have n8 : A 8 3=1 := by
    have he : A 9 2=(A 8 2+L 8 2)%10+(A 8 3+H 8 2)%10 :=
      even 8 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 8 2=(A 8 3+L 8 3)/10 :=
      low 8 (by omega) 2 (by omega) (by omega)
    have hb := bounds 8 (by omega) 3
    rw [vk9.1,vk8.1,vk8.2,hv8] at he
    rw [vk8.2] at hl
    omega

  have vk7 : (A 7 2=9 ∧ L 7 2=1) ∨ (A 7 2=14 ∧ L 7 2=1) := by
    have he : A 8 2=(A 7 2+L 7 2)%10+(A 7 2+H 7 1)%10 :=
      odd 7 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 7 1=(A 7 2+L 7 2)/10 :=
      low 7 (by omega) 1 (by omega) (by omega)
    have hb := bounds 7 (by omega) 2
    rw [vk8.1,hw7,Nat.add_zero] at he
    rw [b7] at hl
    by_cases h9 : A 7 2=9
    · left
      rw [h9] at he hl
      omega
    · right
      have hq : A 7 2/10=1 := by omega
      have hq' : (A 7 2+L 7 2)/10=1 := by omega
      have hm := Nat.mod_add_div (A 7 2) 10
      have hm' := Nat.mod_add_div (A 7 2+L 7 2) 10
      rw [hq] at hm
      rw [hq'] at hm'
      omega
  have n7 : A 7 3=10 := by
    have he : A 8 3=(A 7 3+L 7 3)%10+(A 7 3+H 7 2)%10 :=
      odd 7 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 7 2=(A 7 3+L 7 3)/10 :=
      low 7 (by omega) 2 (by omega) (by omega)
    have hh : H 7 2=(A 7 2+H 7 1)/10 :=
      high 7 (by omega) 2 (by omega) (by omega)
    have hb := bounds 7 (by omega) 3
    rcases vk7 with hv | hv
    · have hg : H 7 2=0 := by
        rw [hv.1,hw7] at hh
        omega
      rw [n8,hg,Nat.add_zero] at he
      rw [hv.2] at hl
      omega
    · have hg : H 7 2=1 := by
        rw [hv.1,hw7] at hh
        omega
      rw [n8,hg] at he
      rw [hv.2] at hl
      omega

  have p3cases : A 3 4=7 ∨ A 3 4=8 ∨ A 3 4=9 := by omega
  have ell3cases : L 3 4=0 ∨ L 3 4=1 := by
    have hb := bounds 3 (by omega) 4
    omega
  have n5upper : A 5 3≤13 := by
    have hb4 := bounds 4 (by omega) 4
    have hj4 := bounds 4 (by omega) 3
    rcases p3cases with hp3 | hp3 | hp3 <;>
      rcases ell3cases with hl3 | hl3 <;>
      rw [hp3,hl3] at p34odd <;> omega
  have shapeA (hn : A 5 3=11) :
      A 3 4=8 ∧ L 3 4=0 ∧ A 4 4=17 := by
    have hb4 := bounds 4 (by omega) 4
    have hj4 := bounds 4 (by omega) 3
    rcases p3cases with hp3 | hp3 | hp3 <;>
      rcases ell3cases with hl3 | hl3 <;>
      rw [hp3,hl3] at p34odd <;> omega
  have shapeB (hn : A 5 3=13) :
      A 3 4=9 ∧ L 3 4=0 ∧ A 4 4=9 ∧ L 4 4=1 := by
    have hb4 := bounds 4 (by omega) 4
    have hj4 := bounds 4 (by omega) 3
    rcases p3cases with hp3 | hp3 | hp3 <;>
      rcases ell3cases with hl3 | hl3 <;>
      rw [hp3,hl3] at p34odd <;> omega

  have n5branches :
      (A 5 3=11 ∧ L 5 3=0 ∧ A 6 3=2) ∨
      (A 5 3=13 ∧ L 5 3=1 ∧ A 6 3=7) := by
    have he5 : A 6 3=(A 5 3+L 5 3)%10+(A 5 3+H 5 2)%10 :=
      odd 5 (by omega) (by omega) 3 (by omega) (by omega)
    have he6 : A 7 2=(A 6 2+L 6 2)%10+(A 6 3+H 6 2)%10 :=
      even 6 (by omega) (by omega) 2 (by omega) (by omega)
    have hl6 : L 6 2=(A 6 3+L 6 3)/10 :=
      low 6 (by omega) 2 (by omega) (by omega)
    have hb5 := bounds 5 (by omega) 3
    have hb62 := bounds 6 (by omega) 2
    have hb63 := bounds 6 (by omega) 3
    have hlt : 7+L 6 2<10 := by omega
    rw [hv5,Nat.add_zero] at he5
    rw [v6,hv6,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he6
    have hns : A 5 3=9 ∨ A 5 3=10 ∨ A 5 3=11 ∨ A 5 3=12 ∨ A 5 3=13 := by omega
    have hjs : L 5 3=0 ∨ L 5 3=1 := by omega
    rcases hns with hn | hn | hn | hn | hn <;>
      rcases hjs with hj | hj <;>
      rcases vk7 with hv | hv <;>
      rw [hn,hj] at he5 <;> omega

  have abranch : A 5 3=11 ∧ L 5 3=0 ∧ A 6 3=2 := by
    rcases n5branches with ha | hb
    · exact ha
    · have hs := shapeB hb.1
      have hp4 : H 4 4=0 := by
        have hh : H 4 4=(A 4 4+H 4 3)/10 :=
          high 4 (by omega) 4 (by omega) (by omega)
        rw [hs.2.2.1,hn4] at hh
        omega
      have he4 : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
        even 4 (by omega) (by omega) 4 (by omega) (by omega)
      rw [hs.2.2.1,hs.2.2.2,hp4,Nat.add_zero] at he4
      have hr : A 4 5%10<10 := Nat.mod_lt _ (by decide)
      have hl5 : L 5 3=(A 5 4+L 5 4)/10 :=
        low 5 (by omega) 3 (by omega) (by omega)
      have hbound5 := bounds 5 (by omega) 4
      rw [hb.2.1] at hl5
      have hp5 : A 5 4=9 ∧ L 5 4=1 := by omega
      have hn5 : H 5 3=1 :=
        hu 5 3 (by omega) (by omega) (by omega) (by omega)
      have he5 : A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 :=
        odd 5 (by omega) (by omega) 4 (by omega) (by omega)
      rw [hp5.1,hp5.2,hn5] at he5
      have hp6 : A 6 4=0 := by omega
      have hl6 : L 6 3=(A 6 4+L 6 4)/10 :=
        low 6 (by omega) 3 (by omega) (by omega)
      have hbound6 := bounds 6 (by omega) 4
      rw [hp6] at hl6
      have hj6 : L 6 3=0 := by omega
      have hn6 : H 6 3=0 :=
        hz 6 3 (by omega) (by omega) (by omega) (by omega)
      have he6 : A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 :=
        even 6 (by omega) (by omega) 3 (by omega) (by omega)
      rw [n7,hb.2.2,hj6,hp6,hn6] at he6
      omega
  have ashape := shapeA abranch.1

  have hn5 : H 5 3=1 :=
    hu 5 3 (by omega) (by omega) (by omega) (by omega)
  have hn6 : H 6 3=0 :=
    hz 6 3 (by omega) (by omega) (by omega) (by omega)
  have hp4 : H 4 4=1 :=
    hu 4 4 (by omega) (by omega) (by omega) (by omega)
  have p6cases : A 6 4=8 ∨ A 6 4=17 := by
    have he : A 7 3=(A 6 3+L 6 3)%10+(A 6 4+H 6 3)%10 :=
      even 6 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 6 3=(A 6 4+L 6 4)/10 :=
      low 6 (by omega) 3 (by omega) (by omega)
    have hb3 := bounds 6 (by omega) 3
    have hb4 := bounds 6 (by omega) 4
    have hj : L 6 3=0 ∨ L 6 3=1 := by omega
    rw [n7,abranch.2.2,hn6,Nat.add_zero] at he
    rcases hj with hj | hj
    · rw [hj] at he hl
      omega
    · rw [hj] at he hl
      omega
  have p5lower : 7≤A 5 4 := by
    have he : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
      even 4 (by omega) (by omega) 4 (by omega) (by omega)
    have hb := bounds 4 (by omega) 4
    rw [ashape.2.2,hp4] at he
    omega
  have p5sum : A 5 4+L 5 4<10 := by
    have hl : L 5 3=(A 5 4+L 5 4)/10 :=
      low 5 (by omega) 3 (by omega) (by omega)
    rw [abranch.2.1] at hl
    omega
  have p5data : A 5 4=8 ∧ L 5 4=0 ∧ A 6 4=17 := by
    have he : A 6 4=(A 5 4+L 5 4)%10+(A 5 4+H 5 3)%10 :=
      odd 5 (by omega) (by omega) 4 (by omega) (by omega)
    have hb := bounds 5 (by omega) 4
    have hps : A 5 4=7 ∨ A 5 4=8 ∨ A 5 4=9 := by omega
    have hls : L 5 4=0 ∨ L 5 4=1 := by omega
    rcases hps with hp | hp | hp <;>
      rcases hls with hl | hl <;>
      rcases p6cases with hp6 | hp6 <;>
      rw [hp,hl,hn5] at he <;> omega
  have q4cases : A 4 5=0 ∨ A 4 5=9 := by
    have he : A 5 4=(A 4 4+L 4 4)%10+(A 4 5+H 4 4)%10 :=
      even 4 (by omega) (by omega) 4 (by omega) (by omega)
    have hl : L 4 4=(A 4 5+L 4 5)/10 :=
      low 4 (by omega) 4 (by omega) (by omega)
    have hb4 := bounds 4 (by omega) 4
    have hb5 := bounds 4 (by omega) 5
    have hls : L 4 4=0 ∨ L 4 4=1 := by omega
    rw [p5data.1,ashape.2.2,hp4] at he
    rcases hls with hl4 | hl4
    · rw [hl4] at he hl
      omega
    · rw [hl4] at he hl
      omega
  have q2 : A 2 5=2 := by omega
  have q1data : A 1 5=11 ∧ L 1 5=0 := q2two q2
  have hq2 : H 2 5=0 :=
    hz 2 5 (by omega) (by omega) (by omega) (by omega)
  have hp3 : H 3 4=0 :=
    hz 3 4 (by omega) (by omega) (by omega) (by omega)
  have q3lower : 2≤A 3 5 := by
    have he : A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 :=
      even 2 (by omega) (by omega) 5 (by omega) (by omega)
    have hb := bounds 2 (by omega) 5
    have hlt : 2+L 2 5<10 := by omega
    rw [q2,hq2,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he
    omega
  have q3sum : A 3 5+L 3 5<10 := by
    have hl : L 3 4=(A 3 5+L 3 5)/10 :=
      low 3 (by omega) 4 (by omega) (by omega)
    rw [ashape.2.1] at hl
    omega
  have q34eq : A 4 5=2*A 3 5+L 3 5 := by
    have he : A 4 5=(A 3 5+L 3 5)%10+(A 3 5+H 3 4)%10 :=
      odd 3 (by omega) (by omega) 5 (by omega) (by omega)
    have hlt : A 3 5<10 := by omega
    rw [hp3,Nat.add_zero,Nat.mod_eq_of_lt q3sum,Nat.mod_eq_of_lt hlt] at he
    omega
  have q3 : A 3 5=4 := by
    have hb := bounds 3 (by omega) 5
    rcases q4cases with hq | hq <;> omega

  have r0 : (A 0 6=9 ∧ L 0 6=0) ∨ A 0 6=18 := by
    have he : A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 :=
      even 0 (by omega) (by omega) 5 (by omega) (by omega)
    have hl : L 0 5=(A 0 6+L 0 6)/10 :=
      low 0 (by omega) 5 (by omega) (by omega)
    have hb5 := bounds 0 (by omega) 5
    have hb6 := bounds 0 (by omega) 6
    have hls : L 0 5=0 ∨ L 0 5=1 := by omega
    rcases q0 with hq0 | hq0
    · have hq0h : H 0 5=0 :=
        hz 0 5 (by omega) (by omega) (by omega) (by omega)
      rw [q1data.1,hq0,hq0h,Nat.add_zero] at he
      rcases hls with hl0 | hl0
      · rw [hl0] at he hl
        omega
      · rw [hl0] at he hl
        omega
    · have hq0h : H 0 5=1 :=
        hu 0 5 (by omega) (by omega) (by omega) (by omega)
      rw [q1data.1,hq0,hq0h] at he
      rcases hls with hl0 | hl0
      · rw [hl0] at he hl
        omega
      · rw [hl0] at he hl
        omega
  have r1lower : 8≤A 1 6 := by
    have he : A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10 :=
      even 0 (by omega) (by omega) 6 (by omega) (by omega)
    have hb := bounds 0 (by omega) 6
    rcases r0 with hr | hr
    · rw [hr.1,hr.2] at he
      omega
    · rw [hr] at he
      omega
  have r1sum : A 1 6+L 1 6<10 := by
    have hl : L 1 5=(A 1 6+L 1 6)/10 :=
      low 1 (by omega) 5 (by omega) (by omega)
    rw [q1data.2] at hl
    omega
  have hq1 : H 1 5=1 :=
    hu 1 5 (by omega) (by omega) (by omega) (by omega)
  have r2 : A 2 6=9 ∨ A 2 6=17 ∨ A 2 6=18 := by
    have he : A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10 :=
      odd 1 (by omega) (by omega) 6 (by omega) (by omega)
    have hb := bounds 1 (by omega) 6
    have hrs : A 1 6=8 ∨ A 1 6=9 := by omega
    have hls : L 1 6=0 ∨ L 1 6=1 := by omega
    rcases hrs with hr | hr <;>
      rcases hls with hl | hl <;>
      rw [hr,hl,hq1] at he <;> omega
  have he : A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 :=
    even 2 (by omega) (by omega) 5 (by omega) (by omega)
  have hl : L 2 5=(A 2 6+L 2 6)/10 :=
    low 2 (by omega) 5 (by omega) (by omega)
  have hb5 := bounds 2 (by omega) 5
  have hb6 := bounds 2 (by omega) 6
  have hlt : 2+L 2 5<10 := by omega
  rw [q3,q2,hq2,Nat.add_zero,Nat.mod_eq_of_lt hlt] at he
  rcases r2 with hr | hr | hr <;>
    rw [hr] at he hl <;> omega

private theorem depth_successor_trace_impossible
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤10 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤10 → ∀ d, 1≤d → d≤5 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤10 → ∀ d, 1≤d → d≤5 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤10 → i%2=0 → ∀ d, 1≤d → d≤6 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤9 → i%2=1 → ∀ d, 1≤d → d≤6 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧ A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧ A 8 1=15 ∧ A 9 1=5 ∧ A 10 1=11 ∧ A 11 1=4)
    (inlets : L 0 1=1 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧ L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0 ∧ L 9 1=1 ∧ L 10 1=0) : False := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
  have hp : ForcedPrefix A L := depth_forced_prefix A L H
    (by intro i hi d; exact bounds i (by omega) d)
    (by intro i hi d hd1 hd3; exact low i (by omega) d hd1 (by omega))
    (by intro i hi d hd1 hd3; exact high i (by omega) d hd1 (by omega))
    (by intro i hi he d hd1 hd4; exact even i (by omega) he d hd1 (by omega))
    (by intro i hi he d hd1 hd4; exact odd i (by omega) he d hd1 (by omega))
    ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩ ⟨b0,b1,b2,b3,b4,b5,b6⟩
  exact complementary_prefix_impossible A L H bounds low high even odd
    ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩
    ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩
    hp.n0 hp.n1 hp.j1 hp.n2 hp.n3 hp.j3 hp.n4 hp.v5 hp.k5 hp.v6

/-- The successor twelve-row literal cannot occur in an actual interior field.
The last low port is unrestricted and all inward columns are the same columns. -/
theorem no_even_eight_twelve_successor_trace {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+11≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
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
    (hz10 : Fields.column E (t+10) (c-1)=11)
    (hz11 : Fields.column E (t+11) (c-1)=4)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0)
    (hlow7 : Fields.inlet E (t+7) (c-1)=1)
    (hlow8 : Fields.inlet E (t+8) (c-1)=0)
    (hlow9 : Fields.inlet E (t+9) (c-1)=1)
    (hlow10 : Fields.inlet E (t+10) (c-1)=0) : False := by
  apply depth_successor_trace_impossible
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd1 hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd1 hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd1 hd6
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd1 hd6
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs
  · exact ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9,hz10,hz11⟩
  · exact ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8,hlow9,hlow10⟩

/-- The identical exclusion on the original First228 field, with no hidden period. -/
theorem first228_no_even_eight_twelve_successor_trace
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+11 → origin u+7≤c)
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
    (hz10 : SpatialFourRigidity.column Q (t+10) (c-1)=11)
    (hz11 : SpatialFourRigidity.column Q (t+11) (c-1)=4)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=1)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=1)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0)
    (hlow9 : Fields.inlet (edge228 Q) (t+9) (c-1)=1)
    (hlow10 : Fields.inlet (edge228 Q) (t+10) (c-1)=0) : False := by
  exact no_even_eight_twelve_successor_trace (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+11)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8 hlow9 hlow10

#print axioms no_even_eight_twelve_successor_trace
#print axioms first228_no_even_eight_twelve_successor_trace
end UniformSixRelaxationProbe.EvenEightTwelveHidden
