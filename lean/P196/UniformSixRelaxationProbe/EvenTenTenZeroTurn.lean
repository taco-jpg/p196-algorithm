import P196.UniformSixRelaxationProbe.SharedPredecessorWindow

/-! A physical even-start trace 10,10,0 has next value between 8 and 10.
The shared predecessor is retained through both of its actual updates.
No observed inlet, high-carry, right-value, or hidden-periodicity premise
is imposed. The finite support collector supplies necessity only. -/
namespace UniformSixRelaxationProbe.EvenTenTenZeroTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The same hidden predecessor forces the quantitative fourth-value bound.
The first low inlet is derived from the first observed even equation. -/
theorem supported_ten_ten_zero (n l0 l2 : Nat)
    (hs : SharedPredecessorWindow.Supported 10 10 0 n l0 0 l2 1 1 0) :
    8≤n ∧ n≤10 := by
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,he0,he2,hlo,_hhi,hodd⟩
  have hv0b := v0.isLt
  have hk0b := k0.isLt
  have hk1b := k1.isLt
  have hk2b := k2.isLt
  have hlow0 : l0=1 := by omega
  have hv0 : v0.val=18 := by omega
  have hv1lo : 8≤v1.val := by omega
  have hv1sum : v1.val+k1.val<10 := by omega
  have hv2 : v2.val=9 ∨ v2.val=17 ∨ v2.val=18 := by omega
  constructor <;> omega

/-- Generic actual physical form. Only source rows t,t+1,t+2 need bounds;
the last observed row may equal the finite horizon. -/
theorem even_ten_ten_zero_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (hz0 : Fields.column E t (c-1)=10)
    (hz1 : Fields.column E (t+1) (c-1)=10)
    (hz2 : Fields.column E (t+2) (c-1)=0) :
    8≤Fields.column E (t+3) (c-1) ∧
      Fields.column E (t+3) (c-1)≤10 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hi1 : c-1+1=c := by omega
  have h12 : t+1+1=t+2 := by omega

  -- Coefficients 10,10,0 force outgoing high carries 1,1,0.
  have hb0 := Physical.high_bound E h t c ht0
  have hh0s := Physical.high_step E h t (c-1) ht0
    (by omega) (by omega)
  rw [hi1,hz0] at hh0s
  have hh0 : Fields.high E t (c-1)=1 := by omega

  have hb1 := Physical.high_bound E h (t+1) c ht1
  have hh1s := Physical.high_step E h (t+1) (c-1) ht1
    (by omega) (by omega)
  rw [hi1,hz1] at hh1s
  have hh1 : Fields.high E (t+1) (c-1)=1 := by omega

  have hb2 := Physical.high_bound E h (t+2) c ht2
  have hh2s := Physical.high_step E h (t+2) (c-1) ht2
    (by omega) (by omega)
  rw [hi1,hz2] at hh2s
  have hh2 : Fields.high E (t+2) (c-1)=0 := by omega

  -- The collector omits the middle observed odd equation. Use that
  -- actual equation here to derive the middle low inlet rather than assume it.
  have hl1b := Physical.inlet_bound E h (t+1) (c-1) ht1
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hm := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  simp only [h12,hg1,Nat.sub_zero,hi1,hz1,hz2] at hm
  have hl1 : Fields.inlet E (t+1) (c-1)=0 := by omega

  have hs := SharedPredecessorWindow.fields_supported E h t c ht hc heven ho
  rw [hz0,hz1,hz2,hh0,hh1,hh2,hl1] at hs
  exact supported_ten_ten_zero _ _ _ hs

/-- Direct original-stream form, retaining all physical coordinate margins. -/
theorem first228_even_ten_ten_zero_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=10)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=10)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=0) :
    8≤SpatialFourRigidity.column Q (t+3) (c-1) ∧
      SpatialFourRigidity.column Q (t+3) (c-1)≤10 := by
  exact even_ten_ten_zero_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c
    (Nat.le_refl _) hc heven ho hz0 hz1 hz2

#print axioms supported_ten_ten_zero
#print axioms even_ten_ten_zero_bounds
#print axioms first228_even_ten_ten_zero_bounds
end UniformSixRelaxationProbe.EvenTenTenZeroTurn
