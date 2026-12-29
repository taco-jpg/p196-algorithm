import Trial

/-! The actual seed may use the smallest recovered list instead of
the longer centre at which the rotation argument began. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem any_cut_safe {F : Nat → List Nat} (hf : InnerCycle F) (j : Nat)
    (hj : j ≤ 30) (q : Nat) (hq : 1 ≤ q) (n : Nat) :
    ¬ IsPal 10 (val 10 (wordIter n (template 0 q (F j)))) := by
  induction n using Nat.strongRecOn generalizing j q with
  | ind n ih =>
    have hb := (cycle_bounds hf j hj).1
    by_cases hn : n < 8
    · exact one_safe q hq _ hb n hn
    by_cases he : j = 30
    · rw [he,hf.1,← orbit_wordIter]
      exact (cycle_seed hf q hq).2 n
    have hstep := (one_lifts q hq 30 F (cycle_chain hf)).2.2 j (by omega)
    have hj' : j + 1 ≤ 30 := by omega
    rw [show n = 8 + (n-8) by omega,wordIter_add,hstep]
    exact ih (n-8) (by omega) (j+1) hj' (q+gain j) (by omega)

/-- A true result is an ordinary all-time certificate for its actual
input list, at one and all larger reserves. -/
theorem trial_seed {C : List Nat} (ht : trial C = true) (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q C) ∧ Lychrel 10 (val 10 (template 0 q C)) := by
  refine ⟨template_positive 0 q C (trial_restrictions ht).1,?_⟩
  intro n
  rw [orbit_wordIter]
  exact any_cut_safe (trial_sound ht) 1 (by decide) q hq n

end Rec0Rotation
