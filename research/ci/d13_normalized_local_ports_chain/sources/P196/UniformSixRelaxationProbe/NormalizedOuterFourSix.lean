import P196.UniformSixRelaxationProbe.EvenFourSixTurn
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! The complementary branch of the accepted outer four-six condition.
The actual even trace14,12,4,8 forces its fifth coefficient at least17.
Fixed-rotation normalization therefore preserves the accepted necessary
condition4,6,14,10 -> at most1, without constructing a complemented Fields
object. Only source rows strictly before the final horizon are bounded. -/
namespace UniformSixRelaxationProbe.NormalizedOuterFourSix

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem first_complement_hidden_choices (v k a : Nat)
    (hv : v<=18) (hk : k<=1) (ha : a<=1)
    (hin : a=(v+k)/10)
    (he : 12=(14+a)%10+(v+1)%10) :
    (v=7 ∧ a=0) ∨ (v=16 ∧ a=1) := by
  have hm : (14+a)%10=4+a := by omega
  rw [hm] at he
  have hs := Nat.mod_add_div (v+k) 10
  rw [← hin] at hs
  have hr : (v+k)%10<10 := Nat.mod_lt _ (by decide)
  have hsv := Nat.mod_add_div (v+1) 10
  have hqv : (v+1)/10<=1 := by omega
  have hac : a=0 ∨ a=1 := by omega
  rcases hac with ha0 | ha1
  · exact Or.inl ⟨by omega,ha0⟩
  · exact Or.inr ⟨by omega,ha1⟩

private theorem middle_complement_hidden_shape (v1 v2 k1 k2 : Nat)
    (hv1 : 6<=v1) (hv2 : v2<=18) (hk2 : k2<=1)
    (hin1 : (v1+k1)/10=0)
    (he : v2=(v1+k1)%10+(v1+1)%10)
    (hz : 8=(4+(v2+k2)/10)%10+v2%10) :
    v1=6 ∧ v2=13 ∧ k1=0 := by
  have hs := Nat.mod_add_div (v1+k1) 10
  rw [hin1] at hs
  have hr : (v1+k1)%10<10 := Nat.mod_lt _ (by decide)
  have hv1b : v1<=9 := by omega
  have hq2b : (v2+k2)/10<=1 := by omega
  have hm4 : (4+(v2+k2)/10)%10=4+(v2+k2)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm4] at hz
  by_cases h9 : v1=9
  · have hk : k1=0 := by omega
    have hnext : v2=9 := by simpa only [h9,hk] using he
    rw [hnext] at hz
    omega
  · have hm1 : (v1+k1)%10=v1+k1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (v1+1)%10=v1+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at he
    have hnextlo : 13<=v2 := by omega
    have hq2 : (v2+k2)/10=1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hvq : v2/10=1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hsv := Nat.mod_add_div v2 10
    rw [hvq] at hsv
    rw [hq2] at hz
    exact ⟨by omega,by omega,by omega⟩

private theorem sixteen_six_forces_nine (n j k : Nat)
    (hk : k<=1) (hin : k=(n+j)/10)
    (he : 6=(16+k)%10+(n+1)%10) :
    n=9 ∧ j=0 := by
  have hm : (16+k)%10=6+k := by omega
  rw [hm] at he
  have hk0 : k=0 := by omega
  have hs := Nat.mod_add_div (n+j) 10
  rw [← hin,hk0] at hs
  have hr : (n+j)%10<10 := Nat.mod_lt _ (by decide)
  have hnb : n<=9 := by omega
  have hsn := Nat.mod_add_div (n+1) 10
  have hqn : (n+1)/10<=1 := by omega
  exact ⟨by omega,by omega⟩

/-- Actual even-start complementary trace. The same hidden columns at
the successive times force9,9,18 one level farther inward, and hence
the low inlet1 into the final observed8. The target row may equal T. -/
theorem even_fourteen_twelve_four_eight_forces_seventeen {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+4<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : Fields.column E t (c-1)=14)
    (hz1 : Fields.column E (t+1) (c-1)=12)
    (hz2 : Fields.column E (t+2) (c-1)=4)
    (hz3 : Fields.column E (t+3) (c-1)=8) :
    17<=Fields.column E (t+4) (c-1) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ht3 : t+3<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have ho4 := ho (t+4) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hi3 : c-3+1=c-2 := by omega
  have hsub1 : c-1-1=c-2 := by omega
  have hsub2 : c-2-1=c-3 := by omega
  have h12 : t+1+1=t+2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have h34 : t+3+1=t+4 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega
  have hg3 : growth (t+3)=0 := by unfold growth; omega

  have hb0 := Physical.high_bound E h t c ht0
  have hzc0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hzc0
  have hhighz0 : Fields.high E t (c-1)=1 := by omega
  have ha0 := Physical.inlet_bound E h t (c-1) ht0
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hv0b := Physical.column_bound E h t (c-2) ht0
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2] at hin0
  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hsub1,hi2,hz0,hz1,hhighz0] at hzstep0
  have hchoices := first_complement_hidden_choices
    (Fields.column E t (c-2)) (Fields.inlet E t (c-2))
    (Fields.inlet E t (c-1)) hv0b hk0 ha0 hin0 hzstep0

  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0] at hvstep0
  have hv1lo : 6<=Fields.column E (t+1) (c-2) := by
    rcases hchoices with ⟨h7,_⟩ | ⟨h16,_⟩
    · rw [h7] at hvstep0
      omega
    · rw [h16] at hvstep0
      omega

  have ha1 := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hzstep1 := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hz1,hz2] at hzstep1
  have hlow1 : Fields.inlet E (t+1) (c-1)=0 := by omega
  have hzc1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hzc1
  have hhighz1 : Fields.high E (t+1) (c-1)=1 := by omega
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hin1
  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhighz1] at hvstep1

  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hzc2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hzc2
  have hhighz2 : Fields.high E (t+2) (c-1)=0 := by omega
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hv2b := Physical.column_bound E h (t+2) (c-2) ht2
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2] at hin2
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hsub1,hi2,hz2,hz3,hhighz2,Nat.add_zero] at hzstep2
  rw [hin2] at hzstep2
  obtain ⟨hv1,hv2,hk1zero⟩ := middle_complement_hidden_shape
    (Fields.column E (t+1) (c-2)) (Fields.column E (t+2) (c-2))
    (Fields.inlet E (t+1) (c-2)) (Fields.inlet E (t+2) (c-2))
    hv1lo hv2b hk2 hin1.symm hvstep1 hzstep2
  have hv0 : Fields.column E t (c-2)=16 := by
    rcases hchoices with ⟨h7,_⟩ | ⟨h16,_⟩
    · rw [h7,hv1] at hvstep0
      omega
    · exact h16

  have hvc0 := Physical.high_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hv0,hhighz0] at hvc0
  have hhighv0 : Fields.high E t (c-2)=1 := by omega
  have hnin0 := Physical.inlet_step E h t (c-3) ht0
    (by omega) (by omega)
  rw [hi3] at hnin0
  simp only [hsub2,hi3,hv0,hv1,hhighv0] at hvstep0
  obtain ⟨hn0,hj0zero⟩ := sixteen_six_forces_nine
    (Fields.column E t (c-3)) (Fields.inlet E t (c-3))
    (Fields.inlet E t (c-2)) hk0 hnin0 hvstep0

  have hnstep0 := Physical.column_step E h t (c-3) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hn0,hj0zero,Nat.add_zero] at hnstep0
  have hn1lo : 9<=Fields.column E (t+1) (c-3) := by omega
  have hnin1 := Physical.inlet_step E h (t+1) (c-3) ht1
    (by omega) (by omega)
  rw [hi3,hk1zero] at hnin1
  have hn1 : Fields.column E (t+1) (c-3)=9 := by omega
  have hj1zero : Fields.inlet E (t+1) (c-3)=0 := by omega
  have hvc1 := Physical.high_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hv1,hhighz1] at hvc1
  have hhighv1 : Fields.high E (t+1) (c-2)=0 := by omega
  have hnstep1 := Physical.column_step E h (t+1) (c-3) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi3,hn1,hj1zero,hhighv1,Nat.add_zero] at hnstep1
  have hn2 : Fields.column E (t+2) (c-3)=18 := by omega

  have hj2 := Physical.inlet_bound E h (t+2) (c-3) ht2
  have hnin2 := Physical.inlet_step E h (t+2) (c-3) ht2
    (by omega) (by omega)
  rw [hi3,hn2] at hnin2
  have hk2one : Fields.inlet E (t+2) (c-2)=1 := by omega
  have hvc2 := Physical.high_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,hv2,hhighz2] at hvc2
  have hhighv2 : Fields.high E (t+2) (c-2)=1 := by omega
  have hvstep2 := Physical.column_step E h (t+2) (c-2) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hsub2,hi3,hv2,hk2one,hn2,hhighv2] at hvstep2
  have hv3 : Fields.column E (t+3) (c-2)=13 := by omega

  have hk3 := Physical.inlet_bound E h (t+3) (c-2) ht3
  have hin3 := Physical.inlet_step E h (t+3) (c-2) ht3
    (by omega) (by omega)
  rw [hi2,hv3] at hin3
  have hlow3 : Fields.inlet E (t+3) (c-1)=1 := by omega
  have hb3 := Physical.high_bound E h (t+3) c ht3
  have hzstep3 := Physical.column_step E h (t+3) (c-1) ht3
    (by omega) (by omega) (by rw [h34]; omega)
  simp only [h34,hg3,Nat.sub_zero,hi1,hz3,hlow3] at hzstep3
  omega

/-- The accepted outer four-six condition transported through every
fixed normalization rotation, with the absolute even start unchanged. -/
theorem fields_normalized_four_six_forces_one {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+4<=T) (hc : c+2<M) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=4)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=6)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=14)
    (hz3 : normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=10) :
    normalizeCoefficient rotation (Fields.column E (t+4) (c-1))<=1 := by
  by_cases hr : rotation%2=0
  · simp only [normalizeCoefficient,if_pos hr] at hz0 hz1 hz2 hz3 ⊢
    exact EvenFourSixTurn.even_four_six_fourteen_ten_forces_one
      E h t c ht hc heven ho hz0 hz1 hz2 hz3
  · simp only [normalizeCoefficient,if_neg hr] at hz0 hz1 hz2 hz3 ⊢
    have hdual := even_fourteen_twelve_four_eight_forces_seventeen
      E h t c ht hc heven ho (by omega) (by omega) (by omega) (by omega)
    omega

/-- Genuine First228 specialization at exactly the final horizon.
No hidden return, saved-core entry, or complemented global field is assumed. -/
theorem first228_normalized_four_six_forces_one
    (Q : Nat -> List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : forall u, t<=u -> u<=t+4 -> origin u+4<=c)
    (hz0 : normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1))=4)
    (hz1 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1))=6)
    (hz2 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))=14)
    (hz3 : normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+3) (c-1))=10) :
    normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+4) (c-1))<=1 := by
  exact fields_normalized_four_six_forces_one (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+4)) rotation t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2 hz3

#print axioms even_fourteen_twelve_four_eight_forces_seventeen
#print axioms fields_normalized_four_six_forces_one
#print axioms first228_normalized_four_six_forces_one
end UniformSixRelaxationProbe.NormalizedOuterFourSix
