import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.UniformSixRelaxationProbe.First228Fields

/-! Eight actual rows with three shared inward columns. No hidden period. -/
namespace UniformSixRelaxationProbe.EvenEightSharedDepth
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
    (values : A 0 1=11 ∧ A 1 1=2 ∧ A 2 1=4 ∧ A 3 1=6 ∧
      A 4 1=14 ∧ A 5 1=9 ∧ A 6 1=0)
    (inlets : L 0 1=0 ∧ L 1 1=0 ∧ L 2 1=0 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=1 ∧ L 6 1=0) : 7≤A 7 1 ∧ A 7 1≤9 := by
  rcases values with ⟨w0,w1,w2,w3,w4,w5,w6⟩
  rcases inlets with ⟨b0,b1,b2,b3,b4,b5,b6⟩
  have hw0 : H 0 1=1 := by
    have h0 : H 0 1=(A 0 1+H 0 0)/10 :=
      high 0 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 0 (by omega) 0
    omega
  have hw1 : H 1 1=0 := by
    have h0 : H 1 1=(A 1 1+H 1 0)/10 :=
      high 1 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 1 (by omega) 0
    omega
  have hw2 : H 2 1=0 := by
    have h0 : H 2 1=(A 2 1+H 2 0)/10 :=
      high 2 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 2 (by omega) 0
    omega
  have hw3 : H 3 1=0 := by
    have h0 : H 3 1=(A 3 1+H 3 0)/10 :=
      high 3 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 3 (by omega) 0
    omega
  have hw4 : H 4 1=1 := by
    have h0 : H 4 1=(A 4 1+H 4 0)/10 :=
      high 4 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 4 (by omega) 0
    omega
  have hw5 : H 5 1=1 := by
    have h0 : A 6 1=(A 5 1+L 5 1)%10+(A 5 1+H 5 0)%10 :=
      odd 5 (by omega) (by omega) 1 (by omega) (by omega)
    have h1 : H 5 1=(A 5 1+H 5 0)/10 :=
      high 5 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 5 (by omega) 0
    omega
  have hw6 : H 6 1=0 := by
    have h0 : H 6 1=(A 6 1+H 6 0)/10 :=
      high 6 (by omega) 1 (by omega) (by omega)
    have h1 := bounds 6 (by omega) 0
    omega
  have v0 : A 0 2=0 := by
    have h0 : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      even 0 (by omega) (by omega) 1 (by omega) (by omega)
    have h1 : L 0 1=(A 0 2+L 0 2)/10 :=
      low 0 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 0 (by omega) 2
    omega
  have v2 : A 2 2=2 := by
    have h0 : A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 :=
      even 2 (by omega) (by omega) 1 (by omega) (by omega)
    have h1 : L 2 1=(A 2 2+L 2 2)/10 :=
      low 2 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 2 (by omega) 2
    omega
  have v4 : A 4 2=4 := by
    have h0 : A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 :=
      even 4 (by omega) (by omega) 1 (by omega) (by omega)
    have h1 : L 4 1=(A 4 2+L 4 2)/10 :=
      low 4 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 4 (by omega) 2
    omega
  have vk1 : A 1 2=1 ∧ L 1 2=0 := by
    have h0 : A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 :=
      odd 1 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 : L 1 1=(A 1 2+L 1 2)/10 :=
      low 1 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 1 (by omega) 2
    omega
  have vk3 : A 3 2=12 ∧ L 3 2=0 := by
    have h0 : A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 :=
      odd 3 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 : L 3 1=(A 3 2+L 3 2)/10 :=
      low 3 (by omega) 1 (by omega) (by omega)
    have h2 := bounds 3 (by omega) 2
    omega
  have hv0 : H 0 2=0 := by
    have h0 : H 0 2=(A 0 2+H 0 1)/10 :=
      high 0 (by omega) 2 (by omega) (by omega)
    omega
  have hv1 : H 1 2=0 := by
    have h0 : H 1 2=(A 1 2+H 1 1)/10 :=
      high 1 (by omega) 2 (by omega) (by omega)
    omega
  have hv2 : H 2 2=0 := by
    have h0 : H 2 2=(A 2 2+H 2 1)/10 :=
      high 2 (by omega) 2 (by omega) (by omega)
    omega
  have hv3 : H 3 2=1 := by
    have h0 : H 3 2=(A 3 2+H 3 1)/10 :=
      high 3 (by omega) 2 (by omega) (by omega)
    omega
  have hv4 : H 4 2=0 := by
    have h0 : H 4 2=(A 4 2+H 4 1)/10 :=
      high 4 (by omega) 2 (by omega) (by omega)
    omega
  have nj2 : A 2 3=9 ∧ L 2 3=1 ∧ L 2 2=1 := by
    have h0 : A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 :=
      even 2 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 : L 2 2=(A 2 3+L 2 3)/10 :=
      low 2 (by omega) 2 (by omega) (by omega)
    have h2 := bounds 2 (by omega) 2
    have h3 := bounds 2 (by omega) 3
    have hm : (A 2 2+L 2 2)%10=2+L 2 2 := by
      rw [v2]
      exact Nat.mod_eq_of_lt (by omega)
    rw [vk3.1,hm,hv2,Nat.add_zero] at h0
    have hr : A 2 3%10<10 := Nat.mod_lt _ (by decide)
    have hk : L 2 2=1 := by omega
    have hnmod : A 2 3%10=9 := by omega
    have hn : A 2 3=9 := by omega
    have hj : L 2 3=1 := by omega
    exact ⟨hn,hj,hk⟩
  have nj1 : A 1 3=4 ∧ L 1 3=1 := by
    have h0 : A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 :=
      odd 1 (by omega) (by omega) 3 (by omega) (by omega)
    have h1 : L 1 2=(A 1 3+L 1 3)/10 :=
      low 1 (by omega) 2 (by omega) (by omega)
    have h2 := bounds 1 (by omega) 3
    omega
  have n0 : A 0 3=1 ∨ A 0 3=10 := by
    have h0 : A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 :=
      even 0 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 : L 0 2=(A 0 3+L 0 3)/10 :=
      low 0 (by omega) 2 (by omega) (by omega)
    have h2 := bounds 0 (by omega) 2
    have h3 := bounds 0 (by omega) 3
    have hm : (A 0 2+L 0 2)%10=L 0 2 := by
      rw [v0,Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [vk1.1,hm,hv0,Nat.add_zero] at h0
    have hk : L 0 2=0 ∨ L 0 2=1 := by omega
    rcases hk with hk | hk
    · left
      rw [hk] at h0 h1
      omega
    · right
      rw [hk] at h0 h1
      omega

  -- The third inward column must itself evolve through time.
  have p0digit : (A 0 4+L 0 4)%10≤4 := by
    have h0 : A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 :=
      even 0 (by omega) (by omega) 3 (by omega) (by omega)
    have h1 : L 0 3=(A 0 4+L 0 4)/10 :=
      low 0 (by omega) 3 (by omega) (by omega)
    have h2 : H 0 3=(A 0 3+H 0 2)/10 :=
      high 0 (by omega) 3 (by omega) (by omega)
    have h3 := bounds 0 (by omega) 3
    have h4 := bounds 0 (by omega) 4
    have hj : L 0 3=0 ∨ L 0 3=1 := by omega
    have hp : A 0 4=3 ∨ A 0 4=12 := by
      rcases n0 with hn | hn
      · have hh : H 0 3=0 := by omega
        rw [nj1.1,hn,hh,Nat.add_zero] at h0
        rcases hj with hj | hj
        · left
          rw [hj] at h0 h1
          omega
        · right
          rw [hj] at h0 h1
          omega
      · have hh : H 0 3=1 := by omega
        rw [nj1.1,hn,hh] at h0
        rcases hj with hj | hj
        · left
          rw [hj] at h0 h1
          omega
        · right
          rw [hj] at h0 h1
          omega
    rcases hp with hp | hp
    · rw [hp]
      omega
    · rw [hp]
      omega
  have p1bound : A 1 4≤13 := by
    have h0 : A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 :=
      even 0 (by omega) (by omega) 4 (by omega) (by omega)
    have digit : (A 0 5+H 0 4)%10<10 := Nat.mod_lt _ (by decide)
    omega
  have hn1 : H 1 3=0 := by
    have h0 : H 1 3=(A 1 3+H 1 2)/10 :=
      high 1 (by omega) 3 (by omega) (by omega)
    omega
  have p2bound : A 2 4≤9 := by
    have h0 : A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 :=
      odd 1 (by omega) (by omega) 4 (by omega) (by omega)
    have h1 : L 1 3=(A 1 4+L 1 4)/10 :=
      low 1 (by omega) 3 (by omega) (by omega)
    have h2 := bounds 1 (by omega) 4
    omega
  have p2 : A 2 4=9 := by
    have h0 : L 2 3=(A 2 4+L 2 4)/10 :=
      low 2 (by omega) 3 (by omega) (by omega)
    have h1 := bounds 2 (by omega) 4
    omega
  have hn2 : H 2 3=0 := by
    have h0 : H 2 3=(A 2 3+H 2 2)/10 :=
      high 2 (by omega) 3 (by omega) (by omega)
    omega
  have n3 : A 3 3=9 := by
    have h0 : A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 :=
      even 2 (by omega) (by omega) 3 (by omega) (by omega)
    omega
  have j3 : L 3 3=0 := by
    have h0 : L 3 2=(A 3 3+L 3 3)/10 :=
      low 3 (by omega) 2 (by omega) (by omega)
    have h1 := bounds 3 (by omega) 3
    omega
  have n4 : A 4 3=9 := by
    have h0 : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      odd 3 (by omega) (by omega) 3 (by omega) (by omega)
    omega
  have v5 : 13≤A 5 2 ∧ A 5 2≤14 := by
    have h0 : A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 :=
      even 4 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 := bounds 4 (by omega) 2
    omega
  have v6 : 7≤A 6 2 ∧ A 6 2≤10 := by
    have h0 : A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 :=
      odd 5 (by omega) (by omega) 2 (by omega) (by omega)
    have h1 := bounds 5 (by omega) 2
    omega
  have h0 : A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 :=
      even 6 (by omega) (by omega) 1 (by omega) (by omega)
  have h1 : L 6 1=(A 6 2+L 6 2)/10 :=
      low 6 (by omega) 1 (by omega) (by omega)
  have h2 := bounds 6 (by omega) 2
  omega

/-- The seven actual source rows force the next observed coefficient into7..9. -/
theorem even_eleven_two_four_six_fourteen_nine_zero_next_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=11)
    (hz1 : Fields.column E (t+1) (c-1)=2)
    (hz2 : Fields.column E (t+2) (c-1)=4)
    (hz3 : Fields.column E (t+3) (c-1)=6)
    (hz4 : Fields.column E (t+4) (c-1)=14)
    (hz5 : Fields.column E (t+5) (c-1)=9)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=1)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) :
    7≤Fields.column E (t+7) (c-1) ∧ Fields.column E (t+7) (c-1)≤9 := by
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

/-- The previous zero-ending obstruction is a direct corollary of the interval. -/
theorem no_even_eleven_two_four_six_fourteen_nine_zero_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+7≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : Fields.column E t (c-1)=11)
    (hz1 : Fields.column E (t+1) (c-1)=2)
    (hz2 : Fields.column E (t+2) (c-1)=4)
    (hz3 : Fields.column E (t+3) (c-1)=6)
    (hz4 : Fields.column E (t+4) (c-1)=14)
    (hz5 : Fields.column E (t+5) (c-1)=9)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=0)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=0)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=1)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0) : False := by
  have hnext := even_eleven_two_four_six_fourteen_nine_zero_next_bounds E h t c ht hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6
  omega

/-- The next-coefficient interval for a genuine First228 stream. -/
theorem first228_even_eleven_two_four_six_fourteen_nine_zero_next_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=4)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=6)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=14)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) :
    7≤SpatialFourRigidity.column Q (t+7) (c-1) ∧
      SpatialFourRigidity.column Q (t+7) (c-1)≤9 := by
  exact even_eleven_two_four_six_fourteen_nine_zero_next_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6

/-- The original zero-ending obstruction for a genuine First228 stream. -/
theorem first228_no_even_eleven_two_four_six_fourteen_nine_zero_zero
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+5≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=11)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=2)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=4)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=6)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=14)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=9)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=0)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=0)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=1)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0) : False := by
  exact no_even_eleven_two_four_six_fourteen_nine_zero_zero (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6

#print axioms even_eleven_two_four_six_fourteen_nine_zero_next_bounds
#print axioms first228_even_eleven_two_four_six_fourteen_nine_zero_next_bounds
#print axioms no_even_eleven_two_four_six_fourteen_nine_zero_zero
#print axioms first228_no_even_eleven_two_four_six_fourteen_nine_zero_zero
end UniformSixRelaxationProbe.EvenEightSharedDepth
