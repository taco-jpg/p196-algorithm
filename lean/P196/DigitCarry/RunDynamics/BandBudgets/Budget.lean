import P196.DigitCarry.RunDynamics.BandBudgets.Spacers
import P196.Periodic.Bulk.BulkArithmetic.Orders

/-! REPORT220 Theorem7: actual maximal descendants, independent left/right
absorption and an exact finite telescope. The tracking premise selects the
maximal run through a proved surviving position; no length update is assumed. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

theorem maximal_run_exists (q : Nat → Nat) (L s i : Nat) (hi : i<L) (hq : q i=s) :
    ∃ a b, MaximalRun q L s a b ∧ a≤i ∧ i<b := by
  let P := fun a => a≤i ∧ ∀ j, a≤j → j≤i → q j=s
  have hP : ∃ a, P a := by
    refine ⟨i,Nat.le_refl _,?_⟩
    intro j hj hk
    have he : j=i := by omega
    simpa only [he] using hq
  obtain ⟨a,ha,hmin⟩ := PaperBulkArithmetic.least_witness P hP
  let R := fun b => i<b ∧ (b=L ∨ q b≠s)
  have hR : ∃ b, R b := ⟨L,hi,Or.inl rfl⟩
  obtain ⟨b,hb,hminb⟩ := PaperBulkArithmetic.least_witness R hR
  have hbL : b≤L := hminb L ⟨hi,Or.inl rfl⟩
  have hai : a≤i := ha.1
  have hib : i<b := hb.1
  refine ⟨a,b,⟨by omega,hbL,?_,?_,hb.2⟩,hai,hib⟩
  · intro j hj hk
    by_cases hji : j≤i
    · exact ha.2 j hj hji
    · by_cases he : q j=s
      · exact he
      · have hh := hminb j ⟨by omega,Or.inr he⟩
        omega
  · by_cases hz : a=0
    · exact Or.inl hz
    · right
      intro he
      have hprev : P (a-1) := by
        refine ⟨by omega,?_⟩
        intro j hj hk
        by_cases ha' : a≤j
        · exact ha.2 j ha' hk
        · have hja : j=a-1 := by omega
          simpa only [hja] using he
      have hh := hmin (a-1) hprev
      omega

/-- A surviving neutral interval always has an actual maximal descendant. -/
theorem nine_descendant_exists (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L)
    (hop : kap (q (a-1))+kap (q b)=1)
    (hsize : carry q L=1 → a+1<b) :
    ∃ c d, MaximalRun (nextColumns q L) (nextWidth q L) 9 c d ∧
      c≤a+carry q L ∧ a+carry q L<d := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  by_cases hg : carry q L=0
  · have hrun := nine_opposite_no_overflow q L a b ha hr hal hbr hop hg
    have hw : nextWidth q L=L := by simp only [nextWidth,hg,if_true]
    obtain ⟨c,d,ht,hl,hh⟩ := maximal_run_exists (nextColumns q L) (nextWidth q L) 9 a
      (by rw [hw]; have := hr.1; omega) (hrun a (by omega) hr.1)
    exact ⟨c,d,ht,by omega,by omega⟩
  · have hg1 : carry q L=1 := by omega
    have ht := (nine_opposite_overflow q L a b ha hr hal hbr (hsize hg1) hop hg1).1
    exact ⟨a+1,b,ht,by omega,by have := hsize hg1; omega⟩

theorem spacer_transition_balance (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L)
    (hop : kap (q (a-1))+kap (q b)=1)
    (hsize : carry q L=1 → a+1<b)
    (ht : MaximalRun (nextColumns q L) (nextWidth q L) 9 c d)
    (hfollow : c≤a+carry q L ∧ a+carry q L<d) :
    (d-c)+carry q L=(b-a)+
      (if carry q L=0 then a-c else 0)+(if carry q L=0 then d-b else 0) := by
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  by_cases hg : carry q L=0
  · have h := nine_no_overflow_absorption q L a b c d ha hr hal hbr hop hg ht
      (by have := hfollow.1; omega) (by have := hfollow.2; omega)
    simp only [hg,if_true,Nat.add_zero]
    exact h.2.2
  · have hg1 : carry q L=1 := by omega
    have hh := nine_opposite_overflow q L a b ha hr hal hbr (hsize hg1) hop hg1
    obtain ⟨he0,he1⟩ := maximal_overlap_unique (nextColumns q L) (nextWidth q L) 9
      (a+1) b c d (a+1) hh.1 ht (by omega) (hsize hg1)
      (by have := hfollow.1; omega) (by have := hfollow.2; omega)
    simp only [hg1,Nat.one_ne_zero,if_false,Nat.add_zero]
    have hs := hsize hg1
    omega

def leftAbsorption (q : Nat → Nat) (L : Nat) (a : Nat → Nat) (t : Nat) : Nat :=
  if clockAt q L t=0 then a t-a (t+1) else 0

def rightAbsorption (q : Nat → Nat) (L : Nat) (b : Nat → Nat) (t : Nat) : Nat :=
  if clockAt q L t=0 then b (t+1)-b t else 0

structure SpacerTrack (q : Nat → Nat) (L : Nat) (a b : Nat → Nat) (M : Nat) : Prop where
  run : ∀ t, t≤M → MaximalRun (iterPairs q L t).2 (iterPairs q L t).1 9 (a t) (b t)
  internal : ∀ t, t<M → 0<a t ∧ b t<(iterPairs q L t).1
  opposite : ∀ t, t<M →
    kap ((iterPairs q L t).2 (a t-1))+kap ((iterPairs q L t).2 (b t))=1
  long_overflow : ∀ t, t<M → clockAt q L t=1 → a t+1<b t
  follows : ∀ t, t<M → a (t+1)≤a t+clockAt q L t ∧ a t+clockAt q L t<b (t+1)

/-- The full source budget, with independently measured left/right gains
and an actual guarded maximal run at every tracked stage. -/
theorem spacer_growth_budget (q : Nat → Nat) (L : Nat) (a b : Nat → Nat) (M : Nat)
    (ha : Admissible L q) (htrack : SpacerTrack q L a b M) :
    (b M-a M)+overflows q L M=(b 0-a 0)+
      sumN (leftAbsorption q L a) M+sumN (rightAbsorption q L b) M := by
  have hstep (t : Nat) (ht : t<M) :
      (b (t+1)-a (t+1))+clockAt q L t=(b t-a t)+
        leftAbsorption q L a t+rightAbsorption q L b t := by
    exact spacer_transition_balance (iterPairs q L t).2 (iterPairs q L t).1
      (a t) (b t) (a (t+1)) (b (t+1)) (iterPairs_admissible q L t ha)
      (htrack.run t (by omega)) (htrack.internal t ht).1 (htrack.internal t ht).2
      (htrack.opposite t ht) (htrack.long_overflow t ht) (htrack.run (t+1) (by omega))
      (htrack.follows t ht)
  have hall (m : Nat) (hm : m≤M) :
      (b m-a m)+overflows q L m=(b 0-a 0)+
        sumN (leftAbsorption q L a) m+sumN (rightAbsorption q L b) m := by
    induction m with
    | zero => simp only [overflows,sumN,Nat.add_zero]
    | succ m ih =>
      have hh := ih (by omega)
      have hs := hstep m (by omega)
      change (b (m+1)-a (m+1))+(overflows q L m+clockAt q L m)=
        (b 0-a 0)+(sumN (leftAbsorption q L a) m+leftAbsorption q L a m)+
          (sumN (rightAbsorption q L b) m+rightAbsorption q L b m)
      omega
  exact hall M (Nat.le_refl _)

theorem spacer_positive_growth_iff (q : Nat → Nat) (L : Nat) (a b : Nat → Nat) (M : Nat)
    (ha : Admissible L q) (htrack : SpacerTrack q L a b M) :
    b 0-a 0<b M-a M ↔
      overflows q L M<sumN (leftAbsorption q L a) M+sumN (rightAbsorption q L b) M := by
  have h := spacer_growth_budget q L a b M ha htrack
  omega

theorem ordinary_spacer_growth_budget (n : Nat) (d q : Nat → Nat) (L : Nat)
    (a b : Nat → Nat) (M : Nat) (hcan : Canonical n d L)
    (hrep : ∀ i, i<L → columnSum d L i=q i) (htrack : SpacerTrack q L a b M) :
    (∀ t, ∃ e, Canonical (Lychrel196.orbit n t) e (L+overflows q L t) ∧
      ∀ i, i<L+overflows q L t → columnSum e (L+overflows q L t) i=(iterPairs q L t).2 i) ∧
    (b M-a M)+overflows q L M=(b 0-a 0)+
      sumN (leftAbsorption q L a) M+sumN (rightAbsorption q L b) M := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  refine ⟨?_,spacer_growth_budget q L a b M ha htrack⟩
  intro t
  simpa only [iter_width q L t ha] using iterPairs_representation n d q L t hcan hrep

#print axioms PaperBandBudgets.maximal_run_exists
#print axioms PaperBandBudgets.nine_descendant_exists
#print axioms PaperBandBudgets.spacer_transition_balance
#print axioms PaperBandBudgets.spacer_growth_budget
#print axioms PaperBandBudgets.spacer_positive_growth_iff
#print axioms PaperBandBudgets.ordinary_spacer_growth_budget

end PaperBandBudgets
