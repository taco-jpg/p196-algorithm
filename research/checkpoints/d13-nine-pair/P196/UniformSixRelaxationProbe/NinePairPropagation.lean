import P196.SpatialFourRigidity.PeriodFree.Physical

/-! An explicit actual two-row nine/carry seed propagates to the left.
Each source and target origin is retained separately. No boundary inlet,
fixed origin, bulk word, return premise, or graph realization is assumed. -/
namespace UniformSixRelaxationProbe.NinePairPropagation
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

structure Seed (E : Nat → MWEdge) (t k : Nat) : Prop where
  value_now : Fields.column E t k=9
  value_next : Fields.column E (t+1) k=9
  low_now : Fields.inlet E t k=1
  low_next : Fields.inlet E (t+1) k=1
  high_now : Fields.high E t k=0
  high_next : Fields.high E (t+1) k=1

theorem step_left {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (ho0 : origin t+2≤k) (ho1 : origin (t+1)+1≤k)
    (hs : Seed E t k) : Seed E t (k-1) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have hk1 : k-1+1=k := by omega
  have hk2 : k-1-1+1=k-1 := by omega
  have hg0 : growth t=1 := by unfold growth; omega
  have hb0 := Physical.column_bound E h t (k-1) ht0
  have he0 := Physical.column_step E h t k ht0 hk
    (by omega) (by omega)
  simp only [hg0,hk1,hs.value_now,hs.value_next,hs.low_now,
    hs.high_now,Nat.add_zero] at he0
  have hz0 : Fields.column E t (k-1)=9 := by omega
  have ha0b := Physical.inlet_bound E h t (k-1) ht0
  have hl0 := Physical.inlet_step E h t (k-1) ht0
    (by omega) (by omega)
  rw [hk1,hs.low_now,hz0] at hl0
  have ha0 : Fields.inlet E t (k-1)=1 := by omega
  have hh0 := Physical.high_step E h t (k-1) ht0
    (by omega) (by omega)
  rw [hk1,hz0,hs.high_now] at hh0
  have hhigh0 : Fields.high E t (k-1)=0 := by omega

  have hp0 := Physical.column_step E h t (k-1) ht0
    (by omega) (by omega) (by omega)
  simp only [hg0,hk2,hz0,ha0,hhigh0,Nat.add_zero] at hp0
  have hz1b : Fields.column E (t+1) (k-1)≤9 := by omega
  have ha1b := Physical.inlet_bound E h (t+1) (k-1) ht1
  have hl1 := Physical.inlet_step E h (t+1) (k-1) ht1
    (by omega) (by omega)
  rw [hk1,hs.low_next] at hl1
  have hz1 : Fields.column E (t+1) (k-1)=9 := by omega
  have ha1 : Fields.inlet E (t+1) (k-1)=1 := by omega
  have hh1 := Physical.high_step E h (t+1) (k-1) ht1
    (by omega) (by omega)
  rw [hk1,hz1,hs.high_next] at hh1
  have hhigh1 : Fields.high E (t+1) (k-1)=1 := by omega
  exact ⟨hz0,hz1,ha0,ha1,hhigh0,hhigh1⟩

/-- The iteration stops only at the two source/update margins. -/
theorem propagate_left {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k d : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (hs : Seed E t k)
    (ho0 : origin t+d+1≤k) (ho1 : origin (t+1)+d≤k) :
    Seed E t (k-d) := by
  revert ho0 ho1
  induction d with
  | zero =>
      intro _ _
      simpa only [Nat.sub_zero] using hs
  | succ d ih =>
      intro ho0 ho1
      have hprev := ih (by omega) (by omega)
      have hstep := step_left E h t (k-d) ht (by omega) heven
        (by omega) (by omega) hprev
      have hi : k-d-1=k-(d+1) := by omega
      simpa only [Nat.succ_eq_add_one,hi] using hstep

theorem segment {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k d : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (hs : Seed E t k)
    (ho0 : origin t+d+1≤k) (ho1 : origin (t+1)+d≤k) :
    ∀ i, i≤d → Seed E t (k-i) := by
  intro i hi
  exact propagate_left E h t k i ht hk heven hs (by omega) (by omega)

/-- The third-row conclusion is separate because it needs the next origin. -/
theorem zero_after_seed {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (ho1 : origin (t+1)+1≤k) (ho2 : origin (t+2)≤k)
    (hs : Seed E t k) : Fields.column E (t+2) k=0 := by
  have ht1 : t+1<T := by omega
  have htime : t+1+1=t+2 := by omega
  have hg1 : growth (t+1)=0 := by unfold growth; omega
  have hh := Physical.high_step E h (t+1) k ht1 hk (by omega)
  rw [hs.value_next,hs.high_next] at hh
  have hb := Physical.high_bound E h (t+1) (k+1) ht1
  have hr : Fields.high E (t+1) (k+1)=1 := by omega
  have he := Physical.column_step E h (t+1) k ht1 hk ho1
    (by rw [htime]; exact ho2)
  simp only [htime,hg1,Nat.sub_zero,hs.value_next,hs.low_next,hr] at he
  omega

theorem step_left_with_zero {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t k : Nat)
    (ht : t+2≤T) (hk : k<M) (heven : t%2=0)
    (ho0 : origin t+2≤k) (ho1 : origin (t+1)+2≤k)
    (ho2 : origin (t+2)+1≤k) (hs : Seed E t k) :
    Seed E t (k-1) ∧ Fields.column E (t+2) (k-1)=0 := by
  have hs' := step_left E h t k ht hk heven ho0 (by omega) hs
  exact ⟨hs',zero_after_seed E h t (k-1) ht (by omega) heven
    (by omega) (by omega) hs'⟩

#print axioms step_left
#print axioms propagate_left
#print axioms segment
#print axioms zero_after_seed
#print axioms step_left_with_zero
end UniformSixRelaxationProbe.NinePairPropagation
