import P196.UniformSixRelaxationProbe.SharedPredecessorWindow

/-! A one-sided large-gap mechanism for a shared predecessor column.
This generalizes a residue argument used inside EvenEightTwelveHidden.
All physical consequences reuse the checked four-row support theorem.
No periodicity of any hidden column or converse realization is assumed. -/
namespace UniformSixRelaxationProbe.EvenLargeGapTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem initial_residue_lower
    (a b x0 l0 h0 v0 k0 : Nat)
    (ha : 1≤a) (hb6 : 6≤b) (hb9 : b≤9) (hab : a+b≤13)
    (hx0 : (x0=a ∧ h0=0) ∨ (x0=a+9 ∧ h0=1))
    (hv0 : v0≤18) (hk0 : k0≤1)
    (hl0 : l0=(v0+k0)/10)
    (he0 : a+b=(x0+l0)%10+(v0+h0)%10) :
    b-1 ≤ (v0+k0)%10 := by
  have ha7 : a≤7 := by omega
  have hlb : l0≤1 := by omega
  have hr := Nat.mod_lt (v0+k0) (show 0<10 by decide)
  have hmk := Nat.mod_add_div (v0+k0) 10
  rw [←hl0] at hmk
  rcases hx0 with hx | hx
  · have hfirst : a+l0<10 := by omega
    rw [hx.1,hx.2,Nat.add_zero,Nat.mod_eq_of_lt hfirst] at he0
    by_cases hv : v0<10
    · rw [Nat.mod_eq_of_lt hv] at he0
      have hl : l0=0 := by omega
      omega
    · have hq : v0/10=1 := by omega
      have hm := Nat.mod_add_div v0 10
      rw [hq] at hm
      have hl : l0=1 := by omega
      omega
  · rw [hx.1,hx.2] at he0
    have hqfirst : (a+9+l0)/10=1 := by omega
    have hfirst := Nat.mod_add_div (a+9+l0) 10
    rw [hqfirst] at hfirst
    by_cases hv : v0+1<10
    · rw [Nat.mod_eq_of_lt hv] at he0
      have hl : l0=0 := by omega
      omega
    · have hq : (v0+1)/10=1 := by omega
      have hm := Nat.mod_add_div (v0+1) 10
      rw [hq] at hm
      have hvge : 10≤v0 := by omega
      have hl : l0=1 := by omega
      omega

/-- Scalar core. Only a lower bound on the hidden even update is needed.
The three hidden states and their low inlets are the SAME consecutive states. -/
theorem scalar_gap_bounds
    (a b x0 x2 x3 l0 l2 h0 v0 k0 v1 k1 v2 k2 : Nat)
    (ha : 1≤a) (hb6 : 6≤b) (hb9 : b≤9)
    (_hablo : 10≤a+b) (habhi : a+b≤13)
    (hx0 : (x0=a ∧ h0=0) ∨ (x0=a+9 ∧ h0=1))
    (hx2 : x2≤8)
    (bounds : v0≤18 ∧ k0≤1 ∧ v1≤18 ∧ k1≤1 ∧ v2≤18 ∧ k2≤1)
    (hl0 : l0=(v0+k0)/10)
    (hl1 : (v1+k1)/10=0)
    (hl2 : l2=(v2+k2)/10)
    (he0 : a+b=(x0+l0)%10+(v0+h0)%10)
    (he2 : x3=(x2+l2)%10+v2%10)
    (hve : (v0+k0)%10≤v1)
    (hvo : v2=(v1+k1)%10+(v1+1)%10) :
    x2+(2*b-10)≤x3 ∧ x3≤x2+10 := by
  rcases bounds with ⟨hv0,hk0,_hv1,_hk1,hv2,hk2⟩
  have hr0 := initial_residue_lower a b x0 l0 h0 v0 k0
    ha hb6 hb9 habhi hx0 hv0 hk0 hl0 he0
  have hsum : v1+k1<10 := by omega
  have hv1lo : b-1≤v1 := by omega
  have hv1hi : v1≤9 := by omega
  have hbranches : v2=9 ∨ (2*b-1≤v2 ∧ v2≤18) := by
    by_cases h9 : v1=9
    · left
      have hk : k1=0 := by omega
      rw [h9,hk] at hvo
      omega
    · right
      have hnext : v1+1<10 := by omega
      rw [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hnext] at hvo
      constructor <;> omega
  have hl2b : l2≤1 := by omega
  have hlt : x2+l2<10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at he2
  rcases hbranches with hv | hv
  · have hm : v2%10=9 := by omega
    rw [hm] at he2
    constructor <;> omega
  · have hl : l2=1 := by omega
    have hq : v2/10=1 := by omega
    have hm := Nat.mod_add_div v2 10
    rw [hq] at hm
    constructor <;> omega

/-- Closed-form consequence of the already checked finite support relation.
Its middle observed odd equation is not needed for this scalar interface. -/
theorem supported_gap_bounds
    (a b x0 x2 x3 l0 l2 h0 : Nat)
    (ha : 1≤a) (hb6 : 6≤b) (hb9 : b≤9)
    (hablo : 10≤a+b) (habhi : a+b≤13)
    (hx0 : (x0=a ∧ h0=0) ∨ (x0=a+9 ∧ h0=1))
    (hx2 : x2≤8)
    (hs : SharedPredecessorWindow.Supported
      x0 (a+b) x2 x3 l0 0 l2 h0 1 0) :
    x2+(2*b-10)≤x3 ∧ x3≤x2+10 := by
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,he0,he2,hve,_hhi,hvo⟩
  have he2' : x3=(x2+l2)%10+v2.val%10 := by
    simpa only [Nat.add_zero] using he2
  exact scalar_gap_bounds a b x0 x2 x3 l0 l2 h0
    v0.val k0.val v1.val k1.val v2.val k2.val
    ha hb6 hb9 hablo habhi hx0 hx2
    ⟨Nat.le_of_lt_succ v0.isLt,Nat.le_of_lt_succ k0.isLt,
      Nat.le_of_lt_succ v1.isLt,Nat.le_of_lt_succ k1.isLt,
      Nat.le_of_lt_succ v2.isLt,Nat.le_of_lt_succ k2.isLt⟩
    hl0 hl1.symm hl2 he0 he2' hve hvo

/-- A whole interval family on an actual fixed absolute column.
The source is a or a+9, the next value is a+b, and its low inlet is zero.
The last inlet and every right-neighbor coefficient remain unrestricted. -/
theorem even_gap_zero_inlet_bounds {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c a b : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : 1≤a) (hb6 : 6≤b) (hb9 : b≤9)
    (hablo : 10≤a+b) (habhi : a+b≤13)
    (hz0 : Fields.column E t (c-1)=a ∨ Fields.column E t (c-1)=a+9)
    (hz1 : Fields.column E (t+1) (c-1)=a+b)
    (hl1 : Fields.inlet E (t+1) (c-1)=0) :
    Fields.column E (t+2) (c-1)+(2*b-10)≤Fields.column E (t+3) (c-1) ∧
    Fields.column E (t+3) (c-1)≤Fields.column E (t+2) (c-1)+10 := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have ht2 : t+2<T := by omega
  have ho0 := ho t (by omega) (by omega)
  have ho1 := ho (t+1) (by omega) (by omega)
  have ho2 := ho (t+2) (by omega) (by omega)
  have hcol : c-1+1=c := by omega
  have h12 : t+1+1=t+2 := by omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have ha7 : a≤7 := by omega
  have rh0 := Physical.high_bound E h t c ht0
  have rh1 := Physical.high_bound E h (t+1) c ht1
  have rh2 := Physical.high_bound E h (t+2) c ht2
  have high0 := Physical.high_step E h t (c-1) ht0 (by omega) (by omega)
  have high1 := Physical.high_step E h (t+1) (c-1) ht1 (by omega) (by omega)
  have high2 := Physical.high_step E h (t+2) (c-1) ht2 (by omega) (by omega)
  rw [hcol] at high0 high1 high2
  have hx0 :
      (Fields.column E t (c-1)=a ∧ Fields.high E t (c-1)=0) ∨
      (Fields.column E t (c-1)=a+9 ∧ Fields.high E t (c-1)=1) := by
    rcases hz0 with hz | hz
    · left
      constructor
      · exact hz
      · rw [hz] at high0
        omega
    · right
      constructor
      · exact hz
      · rw [hz] at high0
        omega
  have hh1 : Fields.high E (t+1) (c-1)=1 := by
    rw [hz1] at high1
    omega
  have step := Physical.column_step E h (t+1) (c-1) ht1
    (by omega) (by omega) (by rw [h12]; omega)
  rw [h12,hg1,Nat.sub_zero,hcol,hz1,hl1,Nat.add_zero] at step
  have hq : (a+b)/10=1 := by omega
  have hqr : (a+b+Fields.high E (t+1) c)/10=1 := by omega
  have hm := Nat.mod_add_div (a+b) 10
  have hmr := Nat.mod_add_div (a+b+Fields.high E (t+1) c) 10
  rw [hq] at hm
  rw [hqr] at hmr
  have hc2 : Fields.column E (t+2) (c-1)≤7 := by omega
  have hh2 : Fields.high E (t+2) (c-1)=0 := by omega
  have hs := SharedPredecessorWindow.fields_supported E h t c ht hc heven ho
  rw [hz1,hl1,hh1,hh2] at hs
  exact supported_gap_bounds a b
    (Fields.column E t (c-1))
    (Fields.column E (t+2) (c-1))
    (Fields.column E (t+3) (c-1))
    (Fields.inlet E t (c-1))
    (Fields.inlet E (t+2) (c-1))
    (Fields.high E t (c-1))
    ha hb6 hb9 hablo habhi hx0 (by omega) hs

theorem first228_even_gap_zero_inlet_bounds
    (Q : Nat → List Nat) (h : First228 Q) (t c a b : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c)
    (ha : 1≤a) (hb6 : 6≤b) (hb9 : b≤9)
    (hablo : 10≤a+b) (habhi : a+b≤13)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=a ∨
      SpatialFourRigidity.column Q t (c-1)=a+9)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=a+b)
    (hl1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0) :
    SpatialFourRigidity.column Q (t+2) (c-1)+(2*b-10)≤
      SpatialFourRigidity.column Q (t+3) (c-1) ∧
    SpatialFourRigidity.column Q (t+3) (c-1)≤
      SpatialFourRigidity.column Q (t+2) (c-1)+10 := by
  exact even_gap_zero_inlet_bounds (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+3)) t c a b
    (Nat.le_refl _) hc heven ho ha hb6 hb9 hablo habhi hz0 hz1 hl1

/-- An executable guard on one shared four-row state.
The residue-class representative removes any unbounded parameter quantifier. -/
def EvenGapGuard (v0 v1 v2 v3 k1 : Nat) : Prop :=
  let a := if v0<9 then v0 else v0-9
  let b := v1-a
  1≤a → 6≤b → b≤9 → 10≤v1 → v1≤13 → k1=0 →
    v2+(2*b-10)≤v3 ∧ v3≤v2+10

instance (v0 v1 v2 v3 k1 : Nat) : Decidable (EvenGapGuard v0 v1 v2 v3 k1) := by
  let a := if v0<9 then v0 else v0-9
  let b := v1-a
  change Decidable (1≤a → 6≤b → b≤9 → 10≤v1 → v1≤13 → k1=0 →
    v2+(2*b-10)≤v3 ∧ v3≤v2+10)
  exact
    if ha : 1≤a then
      if hb6 : 6≤b then
        if hb9 : b≤9 then
          if hv10 : 10≤v1 then
            if hv13 : v1≤13 then
              if hk : k1=0 then
                if hlo : v2+(2*b-10)≤v3 then
                  if hhi : v3≤v2+10 then
                    Decidable.isTrue (fun _ _ _ _ _ _ => ⟨hlo,hhi⟩)
                  else
                    Decidable.isFalse (fun hg => hhi (hg ha hb6 hb9 hv10 hv13 hk).2)
                else
                  Decidable.isFalse (fun hg => hlo (hg ha hb6 hb9 hv10 hv13 hk).1)
              else
                Decidable.isTrue (fun _ _ _ _ _ hk' => False.elim (hk hk'))
            else
              Decidable.isTrue (fun _ _ _ _ hv13' _ => False.elim (hv13 hv13'))
          else
            Decidable.isTrue (fun _ _ _ hv10' _ _ => False.elim (hv10 hv10'))
        else
          Decidable.isTrue (fun _ _ hb9' _ _ _ => False.elim (hb9 hb9'))
      else
        Decidable.isTrue (fun _ hb6' _ _ _ _ => False.elim (hb6 hb6'))
    else
      Decidable.isTrue (fun ha' _ _ _ _ _ => False.elim (ha ha'))

private theorem fields_gap_guard {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+3≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+3 → origin u+3≤c) :
    EvenGapGuard
      (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
      (Fields.column E (t+2) (c-1)) (Fields.column E (t+3) (c-1))
      (Fields.inlet E (t+1) (c-1)) := by
  let a := if Fields.column E t (c-1)<9 then Fields.column E t (c-1)
    else Fields.column E t (c-1)-9
  let b := Fields.column E (t+1) (c-1)-a
  change 1≤a → 6≤b → b≤9 →
    10≤Fields.column E (t+1) (c-1) →
    Fields.column E (t+1) (c-1)≤13 →
    Fields.inlet E (t+1) (c-1)=0 →
    Fields.column E (t+2) (c-1)+(2*b-10)≤Fields.column E (t+3) (c-1) ∧
    Fields.column E (t+3) (c-1)≤Fields.column E (t+2) (c-1)+10
  intro ha hb6 hb9 hvlo hvhi hlow
  have hbdef : b=Fields.column E (t+1) (c-1)-a := rfl
  have hv1 : Fields.column E (t+1) (c-1)=a+b := by omega
  have hv0 : Fields.column E t (c-1)=a ∨
      Fields.column E t (c-1)=a+9 := by
    by_cases hs : Fields.column E t (c-1)<9
    · left
      simp only [a,if_pos hs]
    · right
      have ha' : a=Fields.column E t (c-1)-9 := by simp only [a,if_neg hs]
      omega
  exact even_gap_zero_inlet_bounds E h t c a b ht hc heven ho
    ha hb6 hb9 (by omega) (by omega) hv0 hv1 hlow

/-- The guard belongs to the SAME actual v,k witnesses used by a six-row
predecessor collector, at c-2. It is not inferred for an arbitrary witness of
the older existential support relation. The existing origin+4 margin suffices. -/
theorem fields_hidden_gap_guard {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+5≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    EvenGapGuard
      (Fields.column E t (c-2)) (Fields.column E (t+1) (c-2))
      (Fields.column E (t+2) (c-2)) (Fields.column E (t+3) (c-2))
      (Fields.inlet E (t+1) (c-2)) := by
  have ho0 := ho t (by omega) (by omega)
  have hsub : c-1-1=c-2 := by omega
  have hs := fields_gap_guard E h t (c-1) (by omega) (by omega) heven
    (by
      intro u hu hu3
      have hh := ho u hu (by omega)
      omega)
  simpa only [hsub] using hs

theorem first228_hidden_gap_guard
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤c) :
    EvenGapGuard
      (SpatialFourRigidity.column Q t (c-2))
      (SpatialFourRigidity.column Q (t+1) (c-2))
      (SpatialFourRigidity.column Q (t+2) (c-2))
      (SpatialFourRigidity.column Q (t+3) (c-2))
      (Fields.inlet (edge228 Q) (t+1) (c-2)) := by
  exact fields_hidden_gap_guard (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t c
    (Nat.le_refl _) hc heven ho

#print axioms scalar_gap_bounds
#print axioms supported_gap_bounds
#print axioms even_gap_zero_inlet_bounds
#print axioms first228_even_gap_zero_inlet_bounds
#print axioms fields_hidden_gap_guard
#print axioms first228_hidden_gap_guard
end UniformSixRelaxationProbe.EvenLargeGapTurn
