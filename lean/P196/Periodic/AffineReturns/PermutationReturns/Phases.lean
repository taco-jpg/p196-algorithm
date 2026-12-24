import P196.Periodic.AffineReturns.PermutationReturns.FiniteOrder
import P196.Periodic.AffineReturns.AffineDynamics.Orbit

/-! REPORT_205 C.1: exact permutation phases, invariant drift, and finite guards. -/

namespace PaperPermutationReturns

open PaperAffineRuns PaperAffineDynamics MovingCorridorFlux

namespace PermutationData

variable {r : Nat} {A : Nat → Nat → Int} (P : PermutationData r A)

theorem row_action (x : Nat → Int) (i : Fin r) :
    dot r (A i.val) x = x (P.permutation i).val := by
  unfold dot
  rw [sum_congr _ (fun j => if j = (P.permutation i).val then x (P.permutation i).val else 0) r
    (by
      intro j hj
      have hm := P.matrix i ⟨j,hj⟩
      rw [hm]
      by_cases he : j = (P.permutation i).val
      · have hf : (⟨j,hj⟩ : Fin r) = P.permutation i := Fin.ext he
        simp [he,hf]
      · have hf : (⟨j,hj⟩ : Fin r) ≠ P.permutation i := by
          intro e
          exact he (congrArg Fin.val e)
        simp [he,hf]),sum_single,if_pos (P.permutation i).isLt]

def offset (b : Nat → Int) (t : Nat) (i : Fin r) : Int :=
  prefixSum (fun s => b (iter P.permutation i s).val) t

theorem offset_step (b : Nat → Int) (t : Nat) (i : Fin r) :
    P.offset b (t+1) i = P.offset b t (P.permutation i) + b i.val := by
  let F := fun s => b (iter P.permutation i s).val
  have hs := sum_successor_shift F t
  have he : P.offset b t (P.permutation i) = prefixSum (fun s => F (s+1)) t := by
    apply sum_congr
    intro s hs
    dsimp [F]
    rw [iter_commute]
    rfl
  change prefixSum (fun s => F (s+1)) t + b i.val = P.offset b (t+1) i at hs
  omega

/-- The original matrix affine iteration equals its complete permutation
phase and the original-offset sum, at every time. -/
theorem affine_formula (b x : Nat → Int) (t : Nat) (i : Fin r) :
    affineOrbit r A b x t i.val = x (iter P.permutation i t).val + P.offset b t i := by
  induction t generalizing i with
  | zero => simp [affineOrbit,offset,prefixSum,iter]
  | succ t ih =>
    change dot r (A i.val) (affineOrbit r A b x t) + b i.val = _
    rw [P.row_action,ih,P.offset_step,iter_commute]
    simp only [iter]
    omega

theorem drift_invariant (b : Nat → Int) (p : Nat)
    (hp : ∀ i, iter P.permutation i p = i) (i : Fin r) :
    P.offset b p (P.permutation i) = P.offset b p i := by
  have hstep := P.offset_step b p i
  have hlast : P.offset b (p+1) i = P.offset b p i + b i.val := by
    unfold offset
    rw [prefixSum,hp i]
  omega

def drift (b : Nat → Int) (p i : Nat) : Int :=
  if hi : i < r then P.offset b p ⟨i,hi⟩ else 0

theorem drift_at (b : Nat → Int) (p : Nat) (i : Fin r) :
    P.drift b p i.val = P.offset b p i := by simp [drift,i.isLt]

/-- The exact original matrix equation P*V=V in REPORT_205 C.1. -/
theorem matrix_drift_invariant (b : Nat → Int) (p : Nat)
    (hp : ∀ i, iter P.permutation i p = i) (i : Fin r) :
    dot r (A i.val) (P.drift b p) = P.drift b p i.val := by
  rw [P.row_action,P.drift_at,P.drift_at,P.drift_invariant b p hp]

theorem affine_stride (b x : Nat → Int) (p : Nat)
    (hp : ∀ i, iter P.permutation i p = i) (t : Nat) (i : Fin r) :
    affineOrbit r A b x (t+p) i.val = affineOrbit r A b x t i.val + P.drift b p i.val := by
  induction t generalizing i with
  | zero =>
    rw [Nat.zero_add,P.affine_formula,hp i,P.drift_at]
    rfl
  | succ t ih =>
    rw [show (t+1)+p=(t+p)+1 by omega]
    change dot r (A i.val) (affineOrbit r A b x (t+p)) + b i.val =
      (dot r (A i.val) (affineOrbit r A b x t) + b i.val) + P.drift b p i.val
    rw [P.row_action,P.row_action,ih,P.drift_at,P.drift_at,P.drift_invariant b p hp]
    omega

/-- Full phase formula (C2), with no transient prefix. -/
theorem phase_formula (b x : Nat → Int) (p : Nat)
    (hp : ∀ i, iter P.permutation i p = i) (s n : Nat) (i : Fin r) :
    affineOrbit r A b x (p*n+s) i.val =
      x (iter P.permutation i s).val + P.offset b s i + (n : Int) * P.drift b p i.val := by
  have hs := stride_formula (fun t => affineOrbit r A b x t i.val) 0 p (P.drift b p i.val)
    (fun t _ => P.affine_stride b x p hp t i) s n
  simp only [Nat.zero_add] at hs
  rw [Nat.add_comm s (p*n),P.affine_formula b x s i] at hs
  exact hs

/-- Full permutation phase guard iff (C3), using exactly the first p
phases and the signed guard drift, without the general transient bound r. -/
theorem finite_guard_iff (b x : Nat → Int) (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i, iter P.permutation i p = i)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < p → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (P.drift b p)) := by
  have h := PaperAffineDynamics.finite_guard_iff r k 0 p hp0 M threshold (P.drift b p)
    (affineOrbit r A b x) (by
      intro t ht i hi
      exact P.affine_stride b x p hp t ⟨i,hi⟩)
  simpa only [Nat.zero_add] using h

/-- A common order is derived from the actual finite permutation. -/
theorem derived_guard_iff (b x : Nat → Int)
    (k : Nat) (M : Nat → Nat → Int) (threshold : Nat → Int) :
    let p := commonOrder P.permutation P.injective
    (∀ t, Guard r k M threshold (affineOrbit r A b x t)) ↔
      (∀ t, t < p → Guard r k M threshold (affineOrbit r A b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (P.drift b p)) :=
  P.finite_guard_iff b x _ (commonOrder_spec P.permutation P.injective).1
    (commonOrder_spec P.permutation P.injective).2 k M threshold

end PermutationData
end PaperPermutationReturns
