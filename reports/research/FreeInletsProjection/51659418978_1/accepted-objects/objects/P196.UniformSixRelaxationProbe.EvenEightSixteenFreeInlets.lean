import P196.UniformSixRelaxationProbe.EvenEightSixteenHighInlet
import P196.UniformSixRelaxationProbe.EvenEightSixteenLowOne

/-! Remove the first and third inlet premises, then derive the remaining
interior inlets from the same observed coefficient prefix. The old
zero-first-inlet exclusion is reused directly; only its low-one alternative
is proved here. The final source inlet is retained, final target inlet free.
No hidden periodicity, graph coverage, or physical realization is asserted. -/
namespace UniformSixRelaxationProbe.EvenEightSixteenFreeInlets
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem depth_low_one_high_third_impossible
    (A L H : Nat → Nat → Nat)
    (bounds : ∀ i, i≤4 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1)
    (low : ∀ i, i≤4 → ∀ d, 1≤d → d≤2 →
      L i d=(A i (d+1)+L i (d+1))/10)
    (high : ∀ i, i≤4 → ∀ d, 1≤d → d≤2 →
      H i d=(A i d+H i (d-1))/10)
    (even : ∀ i, i≤4 → i%2=0 → ∀ d, 1≤d → d≤3 →
      A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10)
    (odd : ∀ i, i≤3 → i%2=1 → ∀ d, 1≤d → d≤3 →
      A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10)
    (values : A 0 1=8 ∧ A 1 1=16 ∧ A 2 1=14 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0)
    (inlets : L 0 1=1 ∧ L 1 1=1 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0) : False := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4⟩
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
  have v0 : A 0 2=17 := by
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
  have vk1 : A 1 2=16 ∧ L 1 2=0 := by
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
  have hv2 : H 2 2=1 := by
    have hs : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by omega) 2 (by omega) (by omega)
    rw [v2,hw2] at hs
    omega
  have n0 : (A 0 3=8 ∧ L 0 2=0) ∨
      (A 0 3=17 ∧ L 0 2=1) := by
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
  have n2 : (A 2 3=5 ∧ L 2 2=0) ∨
      (A 2 3=14 ∧ L 2 2=1) := by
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
  have n1upper : A 1 3≤6 := by
    have he : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      odd 1 (by omega) (by omega) 3 (by omega) (by omega)
    have hl : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by omega) 2 (by omega) (by omega)
    have hb := bounds 1 (by omega) 3
    rw [hv1] at he
    rw [vk1.2] at hl
    have hlt : A 1 3+L 1 3<10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at he
    rcases n2 with hn | hn
    · rw [hn.1] at he
      omega
    · rw [hn.1] at he
      omega
  have n1lower : 7≤A 1 3 := by
    have he : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by omega) (by omega) 3 (by omega) (by omega)
    have hb := bounds 0 (by omega) 3
    rcases n0 with hn | hn
    · rw [hn.1] at he
      have hm : 8+L 0 3<10 := by omega
      rw [Nat.mod_eq_of_lt hm] at he
      omega
    · rw [hn.1] at he
      have hm : 7≤(17+L 0 3)%10 := by omega
      omega
  omega


private theorem low_one_high_third_impossible {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0) : False := by
  apply depth_low_one_high_third_impossible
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
  · exact ⟨hz0,hz1,hz2,hz3,hz4,hz5⟩
  · exact ⟨hlow0,hlow1,hlow2,hlow3,hlow4⟩


theorem no_high_third_any_first {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c)
    (hz0 : Fields.column E t (c-1)=8)
    (hz1 : Fields.column E (t+1) (c-1)=16)
    (hz2 : Fields.column E (t+2) (c-1)=14)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0) : False := by
  have hb := Physical.inlet_bound E h t (c-1) (by omega)
  by_cases hz : Fields.inlet E t (c-1)=0
  · exact EvenEightSixteenHighInlet.no_even_eight_sixteen_fourteen_nine_zero_zero_high
      E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5
      hz hlow1 hlow2 hlow3 hlow4
  · have hone : Fields.inlet E t (c-1)=1 := by omega
    exact low_one_high_third_impossible E h t c ht hc heven ho
      hz0 hz1 hz2 hz3 hz4 hz5 hone hlow1 hlow2 hlow3 hlow4


theorem first228_no_high_third_any_first
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=8)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=16)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=14)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=1)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=1)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0) : False := by
  exact no_high_third_any_first (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5
    hlow1 hlow2 hlow3 hlow4


theorem next_bounds_first_and_third_free {M T : Nat}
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
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    2≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤6 := by
  have hlow2 : Fields.inlet E (t+2) (c-1)=0 := by
    have hb := Physical.inlet_bound E h (t+2) (c-1) (by omega)
    apply Decidable.byContradiction
    intro hn
    have hone : Fields.inlet E (t+2) (c-1)=1 := by omega
    exact no_high_third_any_first E h t c (by omega) hc heven
      (by
        intro u hu0 hu5
        have hou := ho u hu0 (by omega)
        omega)
      hz0 hz1 hz2 hz3 hz4 hz5 hlow1 hone hlow3 hlow4
  exact EvenEightSixteenLowOne.even_eight_sixteen_next_bounds
    E h t c ht hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow1 hlow2 hlow3 hlow4 hlow5 hlow6


theorem first228_next_bounds_first_and_third_free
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
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    2≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤6 := by
  exact next_bounds_first_and_third_free (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow1 hlow3 hlow4 hlow5 hlow6

theorem coefficient_prefix_next_bounds {M T : Nat}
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
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    2≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤6 := by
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
  exact next_bounds_first_and_third_free E h t c ht hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow1 hlow3 hlow4 hlow5 hlow6


theorem first228_coefficient_prefix_next_bounds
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
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    2≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤6 := by
  exact coefficient_prefix_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow6
#print axioms no_high_third_any_first
#print axioms first228_no_high_third_any_first
#print axioms next_bounds_first_and_third_free
#print axioms first228_next_bounds_first_and_third_free
#print axioms coefficient_prefix_next_bounds
#print axioms first228_coefficient_prefix_next_bounds
end UniformSixRelaxationProbe.EvenEightSixteenFreeInlets
