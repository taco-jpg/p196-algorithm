import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinked
import P196.UniformSixRelaxationProbe.First228Fields

/-! A stronger linked-prefix obstruction. The first two observed low ports
are free. The generic linked witness itself cannot end at inward value9
when the third low port is0 and the fourth is1. The physical eight-row
wrapper uses the SAME actual witness and derives its target9 from the tail.
This source is a draft pending strict compilation and imported audits. -/
namespace UniformSixRelaxationProbe.LinkedEightRowLowTwo
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem first_outer_options (v k l : Nat)
    (hv : v<19) (hk : k<2) (hl : l=(v+k)/10)
    (he : 8=(11+l)%10+(v+1)%10) : v=6 ∨ v=15 := by
  have hl01 : l=0 ∨ l=1 := by omega
  rcases hl01 with rfl | rfl <;> omega

private theorem third_outer_value (v k : Nat)
    (hl : 0=(v+k)/10)
    (he : 16=(17+0)%10+(v+1)%10) : v=8 := by
  omega

private theorem second_outer_value (v0 k0 v1 k1 : Nat)
    (hv0 : v0=6 ∨ v0=15) (hk0 : k0<2) (hk1 : k1<2)
    (hlo : (v0+k0)%10≤v1) (hhi : v1≤(v0+k0)%10+9)
    (he : 8=(v1+k1)%10+(v1+0)%10) : v1=14 ∧ k1=0 := by
  rcases hv0 with h6 | h15
  · rw [h6] at hlo hhi
    constructor <;> omega
  · rw [h15] at hlo hhi
    constructor <;> omega

private theorem fifth_outer_options (v k l : Nat)
    (hv : v<19) (hk : k<2) (hl : l=(v+k)/10)
    (he : 9=(14+l)%10+(v+1)%10) : v=4 ∨ v=13 := by
  have hl01 : l=0 ∨ l=1 := by omega
  rcases hl01 with rfl | rfl <;> omega

private theorem fourth_outer_options (v k z : Nat)
    (hk : k<2) (hl : 1=(v+k)/10) (hz : z=4 ∨ z=13)
    (he : z=(v+k)%10+(v+1)%10) :
    (z=4 ∧ v=11 ∧ k=1) ∨ (z=13 ∧ v=16 ∧ k=0) := by
  rcases hz with h4 | h13
  · left
    exact ⟨h4,by omega,by omega⟩
  · right
    exact ⟨h13,by omega,by omega⟩

private theorem first_inner_options (v n j k : Nat)
    (hv : v=6 ∨ v=15) (hn : n<19) (hj : j<2)
    (hk : k=(n+j)/10)
    (he : 14=(v+k)%10+(n+((v+1)/10))%10) :
    n=8 ∨ n=17 := by
  have hk01 : k=0 ∨ k=1 := by omega
  rcases hv with rfl | rfl <;>
    rcases hk01 with rfl | rfl <;> omega

private theorem odd_high_options (n j z : Nat)
    (hlo : 7≤n) (hj : j<2) (hl : 0=(n+j)/10)
    (he : z=(n+j)%10+(n+1)%10) :
    z=9 ∨ z=15 ∨ z=16 ∨ z=17 ∨ z=18 := by
  omega

private theorem inner_from_eight (n j k d : Nat)
    (hn : n<19) (hj : j<2) (hd : d≤8) (hk : k=(n+j)/10)
    (he : 8+d=(8+k)%10+(n+0)%10) : n=d ∨ n=d+9 := by
  have hk01 : k=0 ∨ k=1 := by omega
  rcases hk01 with rfl | rfl <;> omega

private theorem final_inner_not_nine (n j k : Nat)
    (hn : n=9 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18)
    (hj : j<2) (hk : k=(n+j)/10)
    (he : 9=(13+k)%10+(n+1)%10) : False := by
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

/-- A statement about the complete linked witness, with no fixed first,
second or fifth observed low port. The inward target is the same v5 in
the accepted two-layer WitnessBody, not a separately selected witness. -/
theorem linked_prefix_target_ne_nine
    (l0 l1 l4 v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 : Nat)
    (n0 j0 n1 j1 n2 j2 n3 j3 n4 j4 : Nat)
    (hb : SharedPredecessorSixLinked.WitnessBounds
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 n0 j0 n1 j1 n2 j2 n3 j3 n4 j4)
    (hr : SharedPredecessorSixLinked.WitnessBody
      11 8 17 16 14 9 l0 l1 0 1 l4 1 0 1 1 1
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 v5 n0 j0 n1 j1 n2 j2 n3 j3 n4 j4) :
    v5≠9 := by
  intro hv5eq
  rcases hb with ⟨⟨hv0,hk0,_hv1,hk1,_hv2,_hk2,_hv3,hk3,hv4,hk4⟩,
    _hv5,⟨hn0,hj0,_hn1,hj1,hn2,hj2,_hn3,hj3,_hn4,hj4⟩⟩
  rcases hr with ⟨ho,_hgap,hi,_hinnergap⟩
  rcases ho with ⟨hl0,_hl1,hl2,hl3,hl4,he0,he2,he4,
    h01lo,h01hi,hodd1,_h23lo,_h23hi,hodd3,_hrise,_hfall⟩
  rcases hi with ⟨hkl0,hkl1,hkl2,hkl3,hkl4,hve0,hve2,hve4,
    hn01lo,_hn01hi,hnodd1,hn23lo,_hn23hi,hnodd3,_hnrise,_hnfall⟩
  have hv0opts := first_outer_options v0 k0 l0 hv0 hk0 hl0 he0
  have hv2eq := third_outer_value v2 k2 hl2 he2
  have hodd1' : 8=(v1+k1)%10+(v1+0)%10 := by
    simpa only [hv2eq] using hodd1
  obtain ⟨hv1eq,hk1eq⟩ :=
    second_outer_value v0 k0 v1 k1 hv0opts hk0 hk1 h01lo h01hi hodd1'
  have hn0opts : n0=8 ∨ n0=17 :=
    first_inner_options v0 n0 j0 k0 hv0opts hn0 hj0 hkl0
      (by simpa only [hv1eq] using hve0)
  have hn1lo : 7≤n1 := by
    rcases hn0opts with h8 | h17
    · rw [h8] at hn01lo
      omega
    · rw [h17] at hn01lo
      omega
  have hnl1 : 0=(n1+j1)/10 := by simpa only [hk1eq] using hkl1
  have hno1 : n2=(n1+j1)%10+(n1+1)%10 := by
    simpa only [hv1eq] using hnodd1
  have hn2opts := odd_high_options n1 j1 n2 hn1lo hj1 hnl1 hno1
  have hv4opts := fifth_outer_options v4 k4 l4 hv4 hk4 hl4 he4
  rcases fourth_outer_options v3 k3 v4 hk3 hl3 hv4opts hodd3 with
    ⟨_hv4four,hv3eleven,_hk3one⟩ | ⟨hv4thirteen,hv3sixteen,hk3zero⟩
  · have hn2small : n2=3 ∨ n2=3+9 :=
      inner_from_eight n2 j2 k2 3 hn2 hj2 (by decide) hkl2
        (by simpa only [hv2eq,hv3eleven] using hve2)
    omega
  · have hn2high : n2=8 ∨ n2=8+9 :=
      inner_from_eight n2 j2 k2 8 hn2 hj2 (by decide) hkl2
        (by simpa only [hv2eq,hv3sixteen] using hve2)
    have hn2seventeen : n2=17 := by omega
    have hn3lo : 7≤n3 := by
      rw [hn2seventeen] at hn23lo
      omega
    have hnl3 : 0=(n3+j3)/10 := by simpa only [hk3zero] using hkl3
    have hno3 : n4=(n3+j3)%10+(n3+1)%10 := by
      simpa only [hv3sixteen] using hnodd3
    have hn4opts := odd_high_options n3 j3 n4 hn3lo hj3 hnl3 hno3
    exact final_inner_not_nine n4 j4 k4 hn4opts hj4 hkl4
      (by simpa only [hv5eq,hv4thirteen] using hve4)


private theorem final_zero_column (v k l : Nat)
    (hl : l≤1) (hq : l=(v+k)/10)
    (he : 0=(0+l)%10+(v+0)%10) : v=0 := by
  omega

private theorem odd_nine_zero_right (l r : Nat)
    (hr : r≤1) (he : 0=(9+l)%10+(9+r)%10) : r=1 := by
  omega

private theorem tail_hidden_nine (v k : Nat)
    (hv : v≤18) (he : 0=(v+k)%10+(v+1)%10) : v=9 := by
  omega

/-- Only the third observed low inlet is prescribed. Every other observed
inlet is free. The larger origin+5 margin is needed for the reused SAME
linked-witness collector; target row7 supplies only its coefficient. -/
theorem no_eight_row_low_two {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (values : Fields.column E t (c-1)=11 ∧
      Fields.column E (t+1) (c-1)=8 ∧
      Fields.column E (t+2) (c-1)=17 ∧
      Fields.column E (t+3) (c-1)=16 ∧
      Fields.column E (t+4) (c-1)=14 ∧
      Fields.column E (t+5) (c-1)=9 ∧
      Fields.column E (t+6) (c-1)=0 ∧
      Fields.column E (t+7) (c-1)=0)
    (low_two : Fields.inlet E (t+2) (c-1)=0) : False := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  have hot := ho t (Nat.le_refl _) (by omega)
  have hp1 : c-1+1=c := by omega
  have hp2 : c-2+1=c-1 := by omega
  have hsub : c-1-1=c-2 := by omega
  have high_rule (i : Nat) (hi : i<7) :
      Fields.high E (t+i) (c-1)=
        (Fields.column E (t+i) (c-1)+Fields.high E (t+i) c)/10 := by
    have hoi := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-1)
      (by omega) (by omega) (by omega)
    simpa only [hp1] using hs
  have high_one (i : Nat) (hi : i<7)
      (hlo : 10≤Fields.column E (t+i) (c-1))
      (hhi : Fields.column E (t+i) (c-1)≤18) :
      Fields.high E (t+i) (c-1)=1 := by
    have hr := high_rule i hi
    have hb := Physical.high_bound E h (t+i) c (by omega)
    omega
  have high_zero (i : Nat) (hi : i<7)
      (hhi : Fields.column E (t+i) (c-1)≤8) :
      Fields.high E (t+i) (c-1)=0 := by
    have hr := high_rule i hi
    have hb := Physical.high_bound E h (t+i) c (by omega)
    omega
  have h0 : Fields.high E t (c-1)=1 :=
    high_one 0 (by decide)
      (by simpa only [Nat.add_zero,w0] using (by decide : 10≤11))
      (by simpa only [Nat.add_zero,w0] using (by decide : 11≤18))
  have h1 : Fields.high E (t+1) (c-1)=0 :=
    high_zero 1 (by decide) (by omega)
  have h2 : Fields.high E (t+2) (c-1)=1 :=
    high_one 2 (by decide) (by omega) (by omega)
  have h3 : Fields.high E (t+3) (c-1)=1 :=
    high_one 3 (by decide) (by omega) (by omega)
  have h4 : Fields.high E (t+4) (c-1)=1 :=
    high_one 4 (by decide) (by omega) (by omega)
  have h6 : Fields.high E (t+6) (c-1)=0 :=
    high_zero 6 (by decide) (by omega)
  have odd_observed (i : Nat) (hi : i<7) (hip : i%2=1) :
      Fields.column E (t+(i+1)) (c-1)=
        (Fields.column E (t+i) (c-1)+Fields.inlet E (t+i) (c-1))%10+
        (Fields.column E (t+i) (c-1)+Fields.high E (t+i) c)%10 := by
    have hoi := ho (t+i) (by omega) (by omega)
    have hon := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [hg,Nat.sub_zero,hp1,Nat.add_assoc] using hs
  have e3 := odd_observed 3 (by decide) (by decide)
  have e3' : 14=(16+Fields.inlet E (t+3) (c-1))%10+
      (16+Fields.high E (t+3) c)%10 := by
    simpa only [w3,w4] using e3
  have b3 : Fields.inlet E (t+3) (c-1)=1 := by
    have hb := Physical.inlet_bound E h (t+3) (c-1) (by omega)
    have hr := Physical.high_bound E h (t+3) c (by omega)
    omega
  have e5 := odd_observed 5 (by decide) (by decide)
  have e5' : 0=(9+Fields.inlet E (t+5) (c-1))%10+
      (9+Fields.high E (t+5) c)%10 := by
    simpa only [w5,w6] using e5
  have right5 : Fields.high E (t+5) c=1 :=
    odd_nine_zero_right (Fields.inlet E (t+5) (c-1))
      (Fields.high E (t+5) c)
      (Physical.high_bound E h (t+5) c (by omega)) e5'
  have h5 : Fields.high E (t+5) (c-1)=1 := by
    have hr := high_rule 5 (by decide)
    simpa only [w5,right5] using hr

  have ho6 := ho (t+6) (by omega) (by omega)
  have ho7 := ho (t+7) (by omega) (by omega)
  have ho7step : origin (t+6+1)+5≤c := by
    simpa only [Nat.add_assoc] using ho7
  have il6 := Physical.inlet_step E h (t+6) (c-2)
    (by omega) (by omega) (by omega)
  have il6' : Fields.inlet E (t+6) (c-1)=
      (Fields.column E (t+6) (c-2)+Fields.inlet E (t+6) (c-2))/10 := by
    simpa only [hp2] using il6
  have hg6 : growth (t+6)=1 := by unfold growth; omega
  have ec6 := Physical.column_step E h (t+6) (c-1)
    (by omega) (by omega) (by omega) (by omega)
  have ec6' : 0=(0+Fields.inlet E (t+6) (c-1))%10+
      (Fields.column E (t+6) (c-2)+0)%10 := by
    simpa only [hg6,hsub,hp2,Nat.add_assoc,w6,w7,h6] using ec6
  have v6zero : Fields.column E (t+6) (c-2)=0 :=
    final_zero_column (Fields.column E (t+6) (c-2))
      (Fields.inlet E (t+6) (c-2)) (Fields.inlet E (t+6) (c-1))
      (Physical.inlet_bound E h (t+6) (c-1) (by omega)) il6' ec6'
  have ho5 := ho (t+5) (by omega) (by omega)
  have ho6step : origin (t+5+1)+5≤c := by
    simpa only [Nat.add_assoc] using ho6
  have hg5 : growth (t+5)=0 := by unfold growth; omega
  have ev5 := Physical.column_step E h (t+5) (c-2)
    (by omega) (by omega) (by omega) (by omega)
  have ev5' : 0=(Fields.column E (t+5) (c-2)+Fields.inlet E (t+5) (c-2))%10+
      (Fields.column E (t+5) (c-2)+1)%10 := by
    simpa only [hg5,Nat.sub_zero,hp2,Nat.add_assoc,v6zero,h5] using ev5
  have v5nine : Fields.column E (t+5) (c-2)=9 :=
    tail_hidden_nine (Fields.column E (t+5) (c-2))
      (Fields.inlet E (t+5) (c-2))
      (Physical.column_bound E h (t+5) (c-2) (by omega)) ev5'
  have ho_prefix : ∀ u, t≤u → u≤t+5 → origin u+5≤c := by
    intro u htu hut
    exact ho u htu (by omega)
  have facts := SharedPredecessorSixLinked.fields_witness_facts
    E h t c (by omega) hc heven ho_prefix
  have body := facts.2
  simp only [w0,w1,w2,w3,w4,w5,low_two,b3,h0,h1,h2,h3,h4] at body
  have hne := linked_prefix_target_ne_nine
    (Fields.inlet E t (c-1)) (Fields.inlet E (t+1) (c-1))
    (Fields.inlet E (t+4) (c-1))
    (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
    (Fields.column E (t+1) (c-2)) (Fields.inlet E (t+1) (c-2))
    (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+2) (c-2))
    (Fields.column E (t+3) (c-2)) (Fields.inlet E (t+3) (c-2))
    (Fields.column E (t+4) (c-2)) (Fields.inlet E (t+4) (c-2))
    (Fields.column E (t+5) (c-2))
    (Fields.column E t (c-3)) (Fields.inlet E t (c-3))
    (Fields.column E (t+1) (c-3)) (Fields.inlet E (t+1) (c-3))
    (Fields.column E (t+2) (c-3)) (Fields.inlet E (t+2) (c-3))
    (Fields.column E (t+3) (c-3)) (Fields.inlet E (t+3) (c-3))
    (Fields.column E (t+4) (c-3)) (Fields.inlet E (t+4) (c-3))
    facts.1 body
  exact hne v5nine

theorem first228_no_eight_row_low_two
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (values : Fields.column (edge228 Q) t (c-1)=11 ∧
      Fields.column (edge228 Q) (t+1) (c-1)=8 ∧
      Fields.column (edge228 Q) (t+2) (c-1)=17 ∧
      Fields.column (edge228 Q) (t+3) (c-1)=16 ∧
      Fields.column (edge228 Q) (t+4) (c-1)=14 ∧
      Fields.column (edge228 Q) (t+5) (c-1)=9 ∧
      Fields.column (edge228 Q) (t+6) (c-1)=0 ∧
      Fields.column (edge228 Q) (t+7) (c-1)=0)
    (low_two : Fields.inlet (edge228 Q) (t+2) (c-1)=0) : False := by
  exact no_eight_row_low_two (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho values low_two

end UniformSixRelaxationProbe.LinkedEightRowLowTwo
#print axioms UniformSixRelaxationProbe.LinkedEightRowLowTwo.linked_prefix_target_ne_nine
#print axioms UniformSixRelaxationProbe.LinkedEightRowLowTwo.no_eight_row_low_two
#print axioms UniformSixRelaxationProbe.LinkedEightRowLowTwo.first228_no_eight_row_low_two
