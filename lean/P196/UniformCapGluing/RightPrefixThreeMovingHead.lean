import P196.UniformCapGluing.RightPrefixThreeArithmetic
namespace N76RightPrefixThree
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def MovingHeadGuard (H : Bool) (u a carry : Nat) : Prop :=
  let d := (u+u/10)%10
  let lc0 := (u+u/10)/10
  let lc1 := (u+lc0)/10
  let l0 := (u+u/10)%10
  let l1 := (u+lc0)%10
  let la := (a+lc1)%10
  let ra := (a+carry)%10
  let rc := (a+carry)/10
  let r1 := (u+rc)%10
  let r0 := (u+(u+rc)/10)%10
  [l0+(if H then d else r0), l1+(if H then r0 else r1),
    la+(if H then r1 else ra)] = [d+d,d+d,d+d]

instance (H : Bool) (u a carry : Nat) : Decidable (MovingHeadGuard H u a carry) := by
  unfold MovingHeadGuard
  infer_instance

private theorem scalar_head_2 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 2 a carry →
      (if H then (a.val=2 ∨ a.val+9=2 ∨ a.val=2+9) ∧ a.val≠9
        else a.val=2) := by
  decide +kernel

private theorem scalar_head_4 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 4 a carry →
      (if H then (a.val=4 ∨ a.val+9=4 ∨ a.val=4+9) ∧ a.val≠9
        else a.val=4) := by
  decide +kernel

private theorem scalar_head_8 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 8 a carry →
      (if H then (a.val=8 ∨ a.val+9=8 ∨ a.val=8+9) ∧ a.val≠9
        else a.val=8) := by
  decide +kernel

private theorem scalar_head_16 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 16 a carry →
      (if H then (a.val=16 ∨ a.val+9=16 ∨ a.val=16+9) ∧ a.val≠9
        else a.val=16) := by
  decide +kernel

private theorem scalar_head_14 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 14 a carry →
      (if H then (a.val=14 ∨ a.val+9=14 ∨ a.val=14+9) ∧ a.val≠9
        else a.val=14) := by
  decide +kernel

private theorem scalar_head_10 :
    ∀ (H : Bool) (a : Fin 19) (carry : Fin 2),
      MovingHeadGuard H 10 a carry →
      (if H then (a.val=10 ∨ a.val+9=10 ∨ a.val=10+9) ∧ a.val≠9
        else a.val=10) := by
  decide +kernel

/-- Raw-evaluator adapter of the existing moving-head restrictions.
The 456 scalar cases are kernel checked; tail inputs stay symbolic. -/
theorem moving_raw_head (H : Bool) (u a b q e beta : Nat)
    (hu : u=2 ∨ u=4 ∨ u=8 ∨ u=16 ∨ u=14 ∨ u=10)
    (ha : a<19) (hb : b<19) (hq : q<19) (he : e<19) (hbeta : beta<2)
    (h : arithmeticStep3 H true u a b q e beta ≠ none) :
    if H then (a=u ∨ a+9=u ∨ a=u+9) ∧ a≠9 else a=u := by
  have hgamma : (e+beta)/10 ≤ 1 := by omega
  have hinner : (q+(e+beta)/10)/10 ≤ 1 := by omega
  let carry := (b+(q+(e+beta)/10)/10)/10
  have hcarry : carry < 2 := by dsimp [carry]; omega
  have hg : MovingHeadGuard H u a carry := by
    cases H <;>
      simp only [arithmeticStep3, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] at h
    all_goals
      split at h
      · assumption
      · exact False.elim (h rfl)
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact scalar_head_2 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg
  · exact scalar_head_4 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg
  · exact scalar_head_8 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg
  · exact scalar_head_16 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg
  · exact scalar_head_14 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg
  · exact scalar_head_10 H ⟨a,ha⟩ ⟨carry,hcarry⟩ hg

theorem moving_raw_none (H : Bool) (u a b q e beta : Nat)
    (hu : u=2 ∨ u=4 ∨ u=8 ∨ u=16 ∨ u=14 ∨ u=10)
    (ha : a<19) (hb : b<19) (hq : q<19) (he : e<19) (hbeta : beta<2)
    (hn : ¬ (if H then (a=u ∨ a+9=u ∨ a=u+9) ∧ a≠9 else a=u)) :
    arithmeticStep3 H true u a b q e beta = none := by
  by_cases h : arithmeticStep3 H true u a b q e beta = none
  · exact h
  · exact False.elim (hn (moving_raw_head H u a b q e beta hu ha hb hq he hbeta h))

#print axioms moving_raw_head
#print axioms moving_raw_none
end N76RightPrefixThree

