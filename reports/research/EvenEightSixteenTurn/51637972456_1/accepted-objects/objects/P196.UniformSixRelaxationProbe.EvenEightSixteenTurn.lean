import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! Eight actual rows with three shared inward columns. The last inlet is
unrestricted. No hidden period or graph-realization converse is assumed. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem depth_next_interval
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤6 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤6 → ∀ d, 1≤d → d≤3 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤6 → ∀ d, 1≤d → d≤4 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤6 → i%2=0 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤5 → i%2=1 → ∀ d, 1≤d → d≤4 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0)
    (inlets : L 0 1=0 ∧ L 1 1=1 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0) : 2≤A 7 1 ∧ A 7 1≤6 := by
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
  have v0 : A 0 2=8 := by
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
  have last : A 7 1=A 6 2 ∧ A 6 2≤9 := by
    have he : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
    have hl : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
    have hb := bounds 6 (by omega) 2
    rw [w6,b6,hw6] at he
    rw [b6] at hl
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
  have v5eq : A 7 1=2*A 5 2+L 5 2 ∧ A 5 2≤4 := by
    have he : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 5 1=(A 5 2+L 5 2)/10 :=
      low 5 (by omega) 1 (by omega) (by omega)
    have hb := bounds 5 (by omega) 2
    rw [hw5] at he
    rw [b5] at hl
    have hsum : A 5 2+L 5 2<10 := by omega
    have hlt : A 5 2<10 := by omega
    rw [Nat.add_zero,Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hlt] at he
    omega
  have hv0 : H 0 2=0 := by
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
  have n0 : (A 0 3=3 ∧ L 0 2=0) ∨
      (A 0 3=12 ∧ L 0 2=1) := by
    have he : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by omega) 2 (by omega) (by omega)
    have hb := bounds 0 (by omega) 2
    have hn := bounds 0 (by omega) 3
    rw [vk1.1,v0,hv0,Nat.add_zero] at he
    have hm : 8+L 0 2<10 := by omega
    rw [Nat.mod_eq_of_lt hm] at he
    have hk : L 0 2=0 ∨ L 0 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
      omega
  have n2 : (A 2 3=5 ∧ L 2 2=0) ∨
      (A 2 3=14 ∧ L 2 2=1) := by
    have he : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      even 2 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 2 2=(A 2 3+L 2 3)/10 :=
      low 2 (by omega) 2 (by omega) (by omega)
    have hb := bounds 2 (by omega) 2
    have hn := bounds 2 (by omega) 3
    rw [vk3.1,v2,hv2,Nat.add_zero] at he
    have hm : 4+L 2 2<10 := by omega
    rw [Nat.mod_eq_of_lt hm] at he
    have hk : L 2 2=0 ∨ L 2 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at he hl
      omega
    · right
      rw [hk] at he hl
      omega
  have n1cases :
      (A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5 ∧ L 2 2=0) ∨
      (A 1 3=16 ∧ L 1 3=1 ∧ A 2 3=14 ∧ L 2 2=1) := by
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
    · rw [hn.1] at he
      have hm : 3+L 0 3<10 := by omega
      rw [Nat.mod_eq_of_lt hm] at he
      omega
    · rw [hn.1] at he
      have hm : (12+L 0 3)%10≤3 := by omega
      omega
  have nf : A 1 3=12 ∧ L 1 3=0 ∧ A 2 3=5 ∧ L 2 2=0 := by
    rcases n1cases with hn | hn
    · exact hn
    · omega
  have hn1 : H 1 3=1 := by
    have hs : H 1 3=(A 1 3+H 1 2)/10 :=
      high 1 (by omega) 3 (by omega) (by omega)
    rw [nf.1,hv1] at hs
    omega
  have hn2 : H 2 3=0 := by
    have hs : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by omega) 3 (by omega) (by omega)
    rw [nf.2.2.1,hv2] at hs
    omega
  have p0 : (A 0 4=9 ∧ L 0 4=0) ∨ A 0 4=18 := by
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
        rw [hn.1,hv0] at hh
        omega
      rw [nf.1,hn.1,hg,Nat.add_zero] at he
      rcases hj with hj | hj
      · left
        rw [hj] at he hl
        omega
      · right
        rw [hj] at he hl
        omega
    · have hg : H 0 3=1 := by
        rw [hn.1,hv0] at hh
        omega
      rw [nf.1,hn.1,hg] at he
      have hr : (A 0 4+1)%10<10 := Nat.mod_lt _ (by decide)
      rcases hj with hj | hj
      · rw [hj] at he hl
        omega
      · right
        rw [hj] at he hl
        omega
  have p1lower : 8≤A 1 4 := by
    have he : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
      even 0 (by omega) (by omega) 4 (by omega) (by omega)
    have hb := bounds 0 (by omega) 4
    rcases p0 with hp | hp
    · rw [hp.1,hp.2] at he
      omega
    · rw [hp] at he
      have hl : L 0 4=0 ∨ L 0 4=1 := by omega
      rcases hl with hl | hl
      · rw [hl] at he
        omega
      · rw [hl] at he
        omega
  have p1upper : A 1 4≤9 := by
    have hl : L 1 3=(A 1 4+L 1 4)/10 :=
      low 1 (by omega) 3 (by omega) (by omega)
    have hb := bounds 1 (by omega) 4
    rw [nf.2.1] at hl
    omega
  have p2 : A 2 4=9 ∨ A 2 4=17 ∨ A 2 4=18 := by
    have he : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
      odd 1 (by omega) (by omega) 4 (by omega) (by omega)
    have hl : L 1 3=(A 1 4+L 1 4)/10 :=
      low 1 (by omega) 3 (by omega) (by omega)
    have hb := bounds 1 (by omega) 4
    rw [hn1] at he
    rw [nf.2.1] at hl
    have hp : A 1 4=8 ∨ A 1 4=9 := by omega
    rcases hp with hp | hp
    · rw [hp] at he hl
      right
      omega
    · rw [hp] at he hl
      left
      omega
  have n3data :
      (A 3 3=13 ∨ A 3 3=14 ∨ A 3 3=15) ∧
      (A 3 3=15 → A 2 4=9 ∧ L 2 4=1) := by
    have he : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 2 3=(A 2 4+L 2 4)/10 :=
      low 2 (by omega) 3 (by omega) (by omega)
    have hb := bounds 2 (by omega) 3
    have hp := bounds 2 (by omega) 4
    rw [nf.2.2.1,hn2,Nat.add_zero] at he
    have hm : 5+L 2 3<10 := by omega
    rw [Nat.mod_eq_of_lt hm] at he
    rcases p2 with hp2 | hp2 | hp2
    · rw [hp2] at he hl
      constructor
      · omega
      · intro hn3
        omega
    · rw [hp2] at he hl
      constructor
      · omega
      · intro hn3
        omega
    · rw [hp2] at he hl
      constructor
      · omega
      · intro hn3
        omega
  have n3bounds : 13≤A 3 3 ∧ A 3 3≤15 := by omega
  have hn3 : H 3 3=1 := by
    have hs : H 3 3=(A 3 3+H 3 2)/10 :=
      high 3 (by omega) 3 (by omega) (by omega)
    rw [hv3] at hs
    omega
  have n4eq : A 4 3+19=2*A 3 3+L 3 3 := by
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
  have n4bounds : 7≤A 4 3 ∧ A 4 3≤12 := by
    have hb := bounds 3 (by omega) 3
    omega
  have v5n4 : 1≤A 5 2 ∧ A 5 2≤3 ∧ A 5 2+9=A 4 3 := by
    have he : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by omega) (by omega) 2 (by omega) (by omega)
    have hl : L 4 2=(A 4 3+L 4 3)/10 :=
      low 4 (by omega) 2 (by omega) (by omega)
    have hb := bounds 4 (by omega) 2
    have hn := bounds 4 (by omega) 3
    rw [v4,hv4,Nat.zero_add,Nat.add_zero] at he
    have hm : L 4 2<10 := by omega
    rw [Nat.mod_eq_of_lt hm] at he
    have hge : 10≤A 4 3 := by
      by_cases hh : 10≤A 4 3
      · exact hh
      · have hlt : A 4 3<10 := by omega
        rw [Nat.mod_eq_of_lt hlt] at he
        omega
    have hk : L 4 2=1 := by omega
    have hq : A 4 3/10=1 := by omega
    have hmN := Nat.mod_add_div (A 4 3) 10
    rw [hq] at hmN
    rw [hk] at he
    omega
  have top_inlet (hv : A 5 2=3) : L 5 2=0 := by
    have hn4 : A 4 3=12 := by omega
    have hb3 := bounds 3 (by omega) 3
    have hn3v : A 3 3=15 ∧ L 3 3=1 := by omega
    have hp2 := n3data.2 hn3v.1
    have hp2high : H 2 4=0 := by
      have hs : H 2 4=(A 2 4+H 2 3)/10 :=
        high 2 (by omega) 4 (by omega) (by omega)
      rw [hp2.1,hn2] at hs
      omega
    have he2 : A 3 4=(A 2 4+L 2 4)%10+(A 2 5+H 2 4)%10 :=
      even 2 (by omega) (by omega) 4 (by omega) (by omega)
    rw [hp2.1,hp2.2,hp2high,Nat.add_zero] at he2
    have hr : A 2 5%10<10 := Nat.mod_lt _ (by decide)
    have hp3upper : A 3 4≤9 := by omega
    have hl3 : L 3 3=(A 3 4+L 3 4)/10 :=
      low 3 (by omega) 3 (by omega) (by omega)
    have hb4 := bounds 3 (by omega) 4
    rw [hn3v.2] at hl3
    have hp3 : A 3 4=9 ∧ L 3 4=1 := by omega
    have he3 : A 4 4=(A 3 4+L 3 4)%10+(A 3 4+H 3 3)%10 :=
      odd 3 (by omega) (by omega) 4 (by omega) (by omega)
    rw [hp3.1,hp3.2,hn3] at he3
    have hp4 : A 4 4=0 := by omega
    have hl4 : L 4 3=(A 4 4+L 4 4)/10 :=
      low 4 (by omega) 3 (by omega) (by omega)
    have hp4b := bounds 4 (by omega) 4
    rw [hp4] at hl4
    have hj4 : L 4 3=0 := by omega
    have hn4high : H 4 3=1 := by
      have hs : H 4 3=(A 4 3+H 4 2)/10 :=
        high 4 (by omega) 3 (by omega) (by omega)
      rw [hn4,hv4] at hs
      omega
    have he4 : A 5 3=(A 4 3+L 4 3)%10+(A 4 4+H 4 3)%10 :=
      even 4 (by omega) (by omega) 3 (by omega) (by omega)
    rw [hn4,hj4,hp4,hn4high] at he4
    have hn5 : A 5 3=3 := by omega
    have hl5 : L 5 2=(A 5 3+L 5 3)/10 :=
      low 5 (by omega) 2 (by omega) (by omega)
    have hn5b := bounds 5 (by omega) 3
    rw [hn5] at hl5
    omega
  have hk5 : L 5 2≤1 := (bounds 5 (by omega) 2).2.1
  constructor
  · omega
  · by_cases hv : A 5 2=3
    · have hk := top_inlet hv
      omega
    · omega

/-- The actual finite physical field interval; row t+7 is target-only. -/
theorem even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds {M T : Nat}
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
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    2≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤6 := by
  apply depth_next_interval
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

/-- The saved literal ending in seven is excluded by the interval. -/
theorem no_even_eight_sixteen_fourteen_nine_zero_zero_zero_seven {M T : Nat}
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
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  have hnext := even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds E h t c ht hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6
  omega

/-- The next-coefficient interval for a genuine First228 stream. -/
theorem first228_even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds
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
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    2≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤6 := by
  exact even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6

/-- The same seven-ending exclusion for a genuine First228 stream. -/
theorem first228_no_even_eight_sixteen_fourteen_nine_zero_zero_zero_seven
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
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_eight_sixteen_fourteen_nine_zero_zero_zero_seven (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6

#print axioms even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds
#print axioms first228_even_eight_sixteen_fourteen_nine_zero_zero_zero_next_bounds
#print axioms no_even_eight_sixteen_fourteen_nine_zero_zero_zero_seven
#print axioms first228_no_even_eight_sixteen_fourteen_nine_zero_zero_zero_seven
end UniformSixRelaxationProbe.EvenEightSixteenTurn
