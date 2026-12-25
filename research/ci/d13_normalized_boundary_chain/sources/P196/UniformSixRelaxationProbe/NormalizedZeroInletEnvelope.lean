import P196.UniformSixRelaxationProbe.EvenZeroInletEnvelope
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! A local actual one-inlet counterpart of the accepted zero-inlet envelope.
Both parity branches of fixed clock normalization use one original actual
field. The odd branch uses the new actual one-inlet inequalities below;
the even branch reuses the accepted zero-inlet theorem. No global
complemented Fields stream is constructed. Row t+2 remains a strict source,
so the original t+3<=T horizon is retained even for the hidden-growth bound. -/
namespace UniformSixRelaxationProbe.NormalizedZeroInletEnvelope

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts (normalizeCoefficient normalizeInlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem high_head (a b v k : Nat)
    (ha : 10≤a) (hau : a≤18) (hb : 10≤b)
    (hv : v≤18) (hk : k≤1) (hin : (v+k)/10=1)
    (he : b=(a+1)%10+(v+1)%10) :
    10≤v ∧ b+18=a+v := by
  have ham : (a+1)%10=a-9 := by omega
  have hv9 : 9≤v := by omega
  by_cases h9 : v=9
  · rw [h9] at he
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at he
    rw [ham] at he
    omega
  · have hv10 : 10≤v := by omega
    have hvm : (v+1)%10=v-9 := by omega
    rw [ham,hvm] at he
    exact ⟨hv10,by omega⟩

private theorem even_hidden_nonincrease (v k remainder out : Nat)
    (hv : 10≤v) (hvu : v≤18) (hk : k≤1) (hr : remainder<10)
    (he : out=(v+k)%10+remainder) : out≤v := by
  have hm : (v+k)%10=v+k-10 := by omega
  rw [hm] at he
  omega

private theorem odd_hidden_upper (v out k : Nat)
    (hv : v≤18) (hk : k≤1) (hin : (v+k)/10=1)
    (hout : 9≤out)
    (he : out=(v+k)%10+(v+1)%10) : out+18≤2*v := by
  have hv9 : 9≤v := by omega
  by_cases h9 : v=9
  · have hk1 : k=1 := by omega
    simp only [h9,hk1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at he
    omega
  · have hv10 : 10≤v := by omega
    have hm0 : (v+k)%10=v+k-10 := by omega
    have hm1 : (v+1)%10=v-9 := by omega
    rw [hm0,hm1] at he
    omega

private theorem hidden_bounds_finish (a b v0 v1 v2 : Nat)
    (hv0 : v0≤18) (hhead : b+18=a+v0)
    (hdown : v1≤v0) (hlow : 9≤v2)
    (hodd : v2+18≤2*v1) :
    b≤a ∧ a≤b+4 ∧ 9≤v2 ∧ v2+2*(a-b)≤18 := by
  have hba : b≤a := by omega
  have hsum : v2+2*(a-b)≤18 := by omega
  exact ⟨hba,by omega,hlow,hsum⟩

private theorem output_finish (y v out d : Nat)
    (hy : y≤8) (hv : 9≤v) (hvu : v+2*d≤18)
    (he : out=(y+1)%10+v%10) :
    out=y+10 ∨ out+2*d≤y+9 := by
  have hym : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  rw [hym] at he
  by_cases h9 : v=9
  · left
    rw [h9] at he
    simp only [Nat.reduceMod] at he
    omega
  · right
    have hv10 : 10≤v := by omega
    have hvm : v%10=v-10 := by omega
    rw [hvm] at he
    omega

/-- The actual high-coefficient/one-inlet counterpart of hidden_growth.
Every coefficient and carry belongs to the same original field. -/
theorem even_one_inlet_hidden_growth {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a b : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+2 → origin u+3≤c)
    (ha : 10≤a) (hb : 10≤b)
    (hz0 : Fields.column E t (c-1)=a)
    (hz1 : Fields.column E (t+1) (c-1)=b)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1) :
    b≤a ∧ a≤b+4 ∧
    9≤Fields.column E (t+2) (c-2) ∧
    Fields.column E (t+2) (c-2)+2*(a-b)≤18 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h12 : t+1+1=t+2 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hza0 := Physical.column_bound E h t (c-1) ht0
  have hza1 := Physical.column_bound E h (t+1) (c-1) ht1
  rw [hz0] at hza0
  rw [hz1] at hza1

  have hb0 := Physical.high_bound E h t c ht0
  have hh0 := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hh0
  have hhigh0 : Fields.high E t (c-1)=1 := by omega
  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hh1 := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hh1
  have hhigh1 : Fields.high E (t+1) (c-1)=1 := by omega

  have hv0b := Physical.column_bound E h t (c-2) ht0
  have hv1b := Physical.column_bound E h (t+1) (c-2) ht1
  have hk0 := Physical.inlet_bound E h t (c-2) ht0
  have hk1 := Physical.inlet_bound E h (t+1) (c-2) ht1
  have hk2 := Physical.inlet_bound E h (t+2) (c-2) ht2
  have hin0 := Physical.inlet_step E h t (c-2) ht0
    (by omega) (by omega)
  rw [hi2,hlow0] at hin0
  have hin1 := Physical.inlet_step E h (t+1) (c-2) ht1
    (by omega) (by omega)
  rw [hi2,hlow1] at hin1
  have hin2 := Physical.inlet_step E h (t+2) (c-2) ht2
    (by omega) (by omega)
  rw [hi2,hlow2] at hin2
  have hv2lo : 9≤Fields.column E (t+2) (c-2) := by omega

  have hzstep0 := Physical.column_step E h t (c-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hisub,hi2,hz0,hz1,hlow0,hhigh0] at hzstep0
  have hhead := high_head a b (Fields.column E t (c-2))
    (Fields.inlet E t (c-2)) ha hza0 hb hv0b hk0 hin0.symm hzstep0

  have hvstep0 := Physical.column_step E h t (c-2) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0] at hvstep0
  have hr : (Fields.column E t (c-2-1)+
      Fields.high E t (c-2-1+1))%10<10 := Nat.mod_lt _ (by decide)
  have hdown := even_hidden_nonincrease (Fields.column E t (c-2))
    (Fields.inlet E t (c-2))
    ((Fields.column E t (c-2-1)+Fields.high E t (c-2-1+1))%10)
    (Fields.column E (t+1) (c-2))
    hhead.1 hv0b hk0 hr hvstep0

  have hvstep1 := Physical.column_step E h (t+1) (c-2) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi2,hhigh1] at hvstep1
  have hodd := odd_hidden_upper (Fields.column E (t+1) (c-2))
    (Fields.column E (t+2) (c-2)) (Fields.inlet E (t+1) (c-2))
    hv1b hk1 hin1.symm hv2lo hvstep1
  exact hidden_bounds_finish a b (Fields.column E t (c-2))
    (Fields.column E (t+1) (c-2)) (Fields.column E (t+2) (c-2))
    hv0b hhead.2 hdown hv2lo hodd

/-- A low third actual coefficient has the exact wrap output or the stated
upper envelope. Its target at t+3 supplies no inlet or source-time bound. -/
theorem even_one_inlet_envelope {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a b y : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : 10≤a) (hb : 10≤b) (hy : y≤8)
    (hz0 : Fields.column E t (c-1)=a)
    (hz1 : Fields.column E (t+1) (c-1)=b)
    (hz2 : Fields.column E (t+2) (c-1)=y)
    (hlow0 : Fields.inlet E t (c-1)=1)
    (hlow1 : Fields.inlet E (t+1) (c-1)=1)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1) :
    b≤a ∧ a≤b+4 ∧
    (Fields.column E (t+3) (c-1)=y+10 ∨
      Fields.column E (t+3) (c-1)+2*(a-b)≤y+9) := by
  have hs := even_one_inlet_hidden_growth E h t c a b ht hc heven
    (fun u hu hu2 => ho u hu (by omega)) ha hb hz0 hz1 hlow0 hlow1 hlow2
  refine ⟨hs.1,hs.2.1,?_⟩
  have ht2 : t+2<T := by omega
  have ho2 := ho (t+2) (by omega) (by omega)
  have ho3 := ho (t+3) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have hi2 : c-2+1=c-1 := by omega
  have hisub : c-1-1=c-2 := by omega
  have h23 : t+2+1=t+3 := by omega
  have hg2 : growth (t+2)=1 := by unfold growth; omega
  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hh2 := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hh2
  have hhigh2 : Fields.high E (t+2) (c-1)=0 := by omega
  have hzstep2 := Physical.column_step E h (t+2) (c-1) ht2
    (by omega) (by omega) (by rw [h23]; omega)
  simp only [h23,hg2,hisub,hi2,hz2,hlow2,hhigh2,Nat.add_zero] at hzstep2
  exact output_finish y (Fields.column E (t+2) (c-2))
    (Fields.column E (t+3) (c-1)) (a-b) hy hs.2.2.1 hs.2.2.2 hzstep2


/-- Exact normalized hidden-growth bounds, without a third-value threshold.
The original strict-source horizon t+3<=T is retained. -/
theorem fields_normalized_hidden_growth {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c a b : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+2 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=a)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=b)
    (hlow0 : normalizeInlet rotation (Fields.inlet E t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0) :
    a≤b ∧ b≤a+4 ∧
    2*(b-a)≤normalizeCoefficient rotation (Fields.column E (t+2) (c-2)) ∧
    normalizeCoefficient rotation (Fields.column E (t+2) (c-2))<10 := by
  by_cases hr : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos hr] at
      hz0 hz1 hlow0 hlow1 hlow2 ⊢
    exact EvenZeroInletEnvelope.hidden_growth E h t c a b
      ht hc heven ho ha hb hz0 hz1 hlow0 hlow1 hlow2
  · have ht0 : t<T := by omega
    have ht1 : t+1<T := by omega
    have ht2 : t+2<T := by omega
    have hzb0 := Physical.column_bound E h t (c-1) ht0
    have hzb1 := Physical.column_bound E h (t+1) (c-1) ht1
    have hlb0 := Physical.inlet_bound E h t (c-1) ht0
    have hlb1 := Physical.inlet_bound E h (t+1) (c-1) ht1
    have hlb2 := Physical.inlet_bound E h (t+2) (c-1) ht2
    simp only [normalizeCoefficient,normalizeInlet,if_neg hr] at
      hz0 hz1 hlow0 hlow1 hlow2
    have hsum0 : Fields.column E t (c-1)+a=18 := by omega
    have hsum1 : Fields.column E (t+1) (c-1)+b=18 := by omega
    have hs := even_one_inlet_hidden_growth E h t c
      (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
      ht hc heven ho (by omega) (by omega)
      rfl rfl (by omega) (by omega) (by omega)
    rcases hs with ⟨hba,hab,hvlow,hvupper⟩
    simp only [normalizeCoefficient,if_neg hr]
    exact ⟨by omega,by omega,by omega,by omega⟩

/-- The accepted zero-inlet envelope is necessary in either normalized
rotation of one actual finite field. All three low-inlet rows are sources. -/
theorem fields_normalized_zero_inlet_envelope {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c a b y : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8) (hy : 10≤y)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=a)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=b)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=y)
    (hlow0 : normalizeInlet rotation (Fields.inlet E t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0) :
    a≤b ∧ b≤a+4 ∧
    (normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=y-10 ∨
      y-9+2*(b-a)≤normalizeCoefficient rotation (Fields.column E (t+3) (c-1))) := by
  by_cases hr : rotation%2=0
  · simp only [normalizeCoefficient,normalizeInlet,if_pos hr] at
      hz0 hz1 hz2 hlow0 hlow1 hlow2 ⊢
    exact EvenZeroInletEnvelope.even_zero_inlet_envelope E h t c a b y
      ht hc heven ho ha hb hy hz0 hz1 hz2 hlow0 hlow1 hlow2
  · have ht0 : t<T := by omega
    have ht1 : t+1<T := by omega
    have ht2 : t+2<T := by omega
    have hzb0 := Physical.column_bound E h t (c-1) ht0
    have hzb1 := Physical.column_bound E h (t+1) (c-1) ht1
    have hlb0 := Physical.inlet_bound E h t (c-1) ht0
    have hlb1 := Physical.inlet_bound E h (t+1) (c-1) ht1
    have hlb2 := Physical.inlet_bound E h (t+2) (c-1) ht2
    simp only [normalizeCoefficient,normalizeInlet,if_neg hr] at
      hz0 hz1 hz2 hlow0 hlow1 hlow2
    have hsum0 : Fields.column E t (c-1)+a=18 := by omega
    have hsum1 : Fields.column E (t+1) (c-1)+b=18 := by omega
    have hsum2 : Fields.column E (t+2) (c-1)+y=18 := by omega
    have hs := even_one_inlet_envelope E h t c
      (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1)) ht hc heven ho
      (by omega) (by omega) (by omega)
      rfl rfl rfl (by omega) (by omega) (by omega)
    rcases hs with ⟨hba,hab,hout⟩
    simp only [normalizeCoefficient,if_neg hr]
    refine ⟨by omega,by omega,?_⟩
    rcases hout with he | he
    · left
      omega
    · right
      omega


/-- Exact full ZeroEnvelope shape, including its unconditional pair bounds.
The third-value threshold governs only the final output alternative. -/
theorem fields_normalized_zero_envelope {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c a b y : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8)
    (hz0 : normalizeCoefficient rotation (Fields.column E t (c-1))=a)
    (hz1 : normalizeCoefficient rotation (Fields.column E (t+1) (c-1))=b)
    (hz2 : normalizeCoefficient rotation (Fields.column E (t+2) (c-1))=y)
    (hlow0 : normalizeInlet rotation (Fields.inlet E t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet E (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet E (t+2) (c-1))=0) :
    (a≤b ∧ b≤a+4) ∧
    (10≤y →
      normalizeCoefficient rotation (Fields.column E (t+3) (c-1))=y-10 ∨
      y-9+2*(b-a)≤normalizeCoefficient rotation (Fields.column E (t+3) (c-1))) := by
  have hs := fields_normalized_hidden_growth E h rotation t c a b
    ht hc heven (fun u hu hu2 => ho u hu (by omega))
    ha hb hz0 hz1 hlow0 hlow1 hlow2
  refine ⟨⟨hs.1,hs.2.1⟩,?_⟩
  intro hy
  exact (fields_normalized_zero_inlet_envelope E h rotation t c a b y
    ht hc heven ho ha hb hy hz0 hz1 hz2 hlow0 hlow1 hlow2).2.2

/-- Direct original First228 form of the complete normalized filter. -/
theorem first228_normalized_zero_envelope
    (Q : Nat → List Nat) (h : First228 Q) (rotation t c a b y : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : a≤8) (hb : b≤8)
    (hz0 : normalizeCoefficient rotation (Fields.column (edge228 Q) t (c-1))=a)
    (hz1 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+1) (c-1))=b)
    (hz2 : normalizeCoefficient rotation (Fields.column (edge228 Q) (t+2) (c-1))=y)
    (hlow0 : normalizeInlet rotation (Fields.inlet (edge228 Q) t (c-1))=0)
    (hlow1 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+1) (c-1))=0)
    (hlow2 : normalizeInlet rotation (Fields.inlet (edge228 Q) (t+2) (c-1))=0) :
    (a≤b ∧ b≤a+4) ∧
    (10≤y →
      normalizeCoefficient rotation (Fields.column (edge228 Q) (t+3) (c-1))=y-10 ∨
      y-9+2*(b-a)≤normalizeCoefficient rotation (Fields.column (edge228 Q) (t+3) (c-1))) := by
  exact fields_normalized_zero_envelope (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) rotation t c a b y
    (Nat.le_refl _) hc heven ho ha hb hz0 hz1 hz2 hlow0 hlow1 hlow2

#print axioms even_one_inlet_hidden_growth
#print axioms even_one_inlet_envelope
#print axioms fields_normalized_hidden_growth
#print axioms fields_normalized_zero_inlet_envelope
#print axioms fields_normalized_zero_envelope
#print axioms first228_normalized_zero_envelope
end UniformSixRelaxationProbe.NormalizedZeroInletEnvelope
