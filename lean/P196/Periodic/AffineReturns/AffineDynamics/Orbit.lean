import P196.Periodic.AffineReturns.AffineDynamics.Powers
import P196.Periodic.AffineReturns.AffineDynamics.Guards
import P196.Periodic.AffineReturns.AffineRuns.Returns

/-! Derived affine periodicity and the complete finite polyhedral guard test. -/

namespace PaperAffineDynamics

open PaperAffineRuns MovingCorridorFlux

theorem matrix_action_assoc (r : Nat) (A B : Nat → Nat → Int)
    (x : Nat → Int) (i : Nat) :
    dot r (matrixMul r A B i) x = dot r (A i) (fun k => dot r (B k) x) :=
  matrixMul_assoc r A B (fun k _ => x k) i 0

theorem sum_successor_shift (f : Nat → Int) (t : Nat) :
    prefixSum (fun s => f (s+1)) t + f 0 = prefixSum f (t+1) := by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih => simp only [prefixSum] at ih ⊢; omega

theorem periodic_window (f : Nat → Int) (u p : Nat)
    (hp : ∀ t, u ≤ t → f (t+p) = f t) (t : Nat) (ht : u ≤ t) :
    window f t (t+p) = window f u (u+p) := by
  have hall : ∀ n, window f (u+n) (u+n+p) = window f u (u+p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hp (u+n) (by omega)
      unfold window at ih ⊢
      rw [show u+(n+1)+p = (u+n+p)+1 by omega,
        show u+(n+1) = (u+n)+1 by omega]
      simp only [prefixSum]
      omega
  have hh := hall (t-u)
  simpa only [show u+(t-u)=t by omega] using hh

theorem zero_tail_prefix (f : Nat → Int) (u t : Nat) (ht : u ≤ t)
    (hz : ∀ s, u ≤ s → f s = 0) : prefixSum f t = prefixSum f u := by
  have hall : ∀ n, prefixSum f (u+n) = prefixSum f u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u+(n+1)=(u+n)+1 by omega,prefixSum,ih,hz (u+n) (by omega)]
      omega
  simpa only [show u+(t-u)=t by omega] using hall (t-u)

namespace ConservedGraph

variable {r : Nat} (G : ConservedGraph r)

theorem power_action_initial (x : Nat → Int) (i : Fin r) :
    dot r (G.power 0 i.val) x = x i.val := dot_delta_left r i.val x i.isLt

theorem power_action_step (t : Nat) (x : Nat → Int) (i : Nat) :
    dot r (G.matrix i) (fun k => dot r (G.power t k) x) = dot r (G.power (t+1) i) x :=
  (matrix_action_assoc r G.matrix (G.power t) x i).symm

theorem power_prefix_step (t : Nat) (b : Nat → Int) (i : Nat) :
    dot r (G.matrix i) (fun k => prefixSum (fun s => dot r (G.power s k) b) t) =
      prefixSum (fun s => dot r (G.power (s+1) i) b) t := by
  change prefixSum (fun k => G.matrix i k * prefixSum (fun s => dot r (G.power s k) b) t) r = _
  calc
    _ = prefixSum (fun k => prefixSum (fun s => G.matrix i k * dot r (G.power s k) b) t) r := by
      apply sum_congr
      intro k hk
      exact (sum_mul_left _ _ _).symm
    _ = prefixSum (fun s => prefixSum (fun k => G.matrix i k * dot r (G.power s k) b) r) t :=
      sum_swap _ r t
    _ = _ := by
      apply sum_congr
      intro s hs
      exact G.power_action_step s b i

/-- The actual defined affine iteration, with its full matrix-power forcing sum. -/
theorem affine_orbit_formula (b x : Nat → Int) (t : Nat) (i : Fin r) :
    affineOrbit r G.matrix b x t i.val = dot r (G.power t i.val) x +
      prefixSum (fun s => dot r (G.power s i.val) b) t := by
  induction t generalizing i with
  | zero => simp only [affineOrbit,prefixSum,Int.add_zero,G.power_action_initial]
  | succ t ih =>
    change dot r (G.matrix i.val) (affineOrbit r G.matrix b x t) + b i.val = _
    rw [dot_congr r (G.matrix i.val) _
      (fun k => dot r (G.power t k) x + prefixSum (fun s => dot r (G.power s k) b) t)
      (by intro k hk; exact ih ⟨k,hk⟩),dot_add,G.power_action_step,G.power_prefix_step]
    have hs := sum_successor_shift (fun s => dot r (G.power s i.val) b) t
    have h0 := G.power_action_initial b i
    omega

theorem power_action_periodic (p : Nat)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i)
    (t : Nat) (ht : r ≤ t) (x : Nat → Int) (i : Fin r) :
    dot r (G.power (t+p) i.val) x = dot r (G.power t i.val) x := by
  apply sum_congr
  intro j hj
  dsimp only
  rw [G.power_periodic p hp t ht i ⟨j,hj⟩]

def drift (b : Nat → Int) (p i : Nat) : Int :=
  prefixSum (fun s => dot r (G.power (r+s) i) b) p

/-- REPORT_215 (35), with the source drift D=sum_{j=r}^{r+p-1} A^j b
derived from the matrix graph and the exact affine iteration. -/
theorem affine_stride (p : Nat)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i)
    (b x : Nat → Int) (t : Nat) (ht : r ≤ t) (i : Fin r) :
    affineOrbit r G.matrix b x (t+p) i.val =
      affineOrbit r G.matrix b x t i.val + G.drift b p i.val := by
  let F : Nat → Int := fun s => dot r (G.power s i.val) b
  have hw := periodic_window F r p
    (fun s hs => G.power_action_periodic p hp s hs b i) t ht
  have hd := prefixSum_shift F r p
  rw [Nat.add_comm p r] at hd
  rw [sum_congr (fun s => F (s+r)) (fun s => F (r+s)) p
    (by intro s hs; dsimp only; rw [Nat.add_comm s r])] at hd
  change G.drift b p i.val = window F r (r+p) at hd
  have ha := G.power_action_periodic p hp t ht x i
  have h1 := G.affine_orbit_formula b x (t+p) i
  have h0 := G.affine_orbit_formula b x t i
  change affineOrbit r G.matrix b x (t+p) i.val = dot r (G.power (t+p) i.val) x +
    prefixSum F (t+p) at h1
  change affineOrbit r G.matrix b x t i.val = dot r (G.power t i.val) x + prefixSum F t at h0
  unfold window at hw hd
  omega

theorem affine_residue_formula (p : Nat)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i)
    (b x : Nat → Int) (s n : Nat) (i : Fin r) :
    affineOrbit r G.matrix b x (r+s+p*n) i.val =
      affineOrbit r G.matrix b x (r+s) i.val + (n : Int) * G.drift b p i.val :=
  stride_formula (fun t => affineOrbit r G.matrix b x t i.val) r p (G.drift b p i.val)
    (fun t ht => G.affine_stride p hp b x t ht i) s n

/-- REPORT_215 (36): one transient prefix and one cycle period, plus
nonnegative drift in every signed guard row, are necessary and sufficient. -/
theorem affine_finite_guard_iff (p : Nat) (hp0 : 0 < p)
    (hp : ∀ i : Fin r, G.Cyclic i → iter G.next i p = i)
    (b x : Nat → Int) (k : Nat) (M : Nat → Nat → Int) (h : Nat → Int) :
    (∀ t, Guard r k M h (affineOrbit r G.matrix b x t)) ↔
      (∀ t, t < r+p → Guard r k M h (affineOrbit r G.matrix b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (G.drift b p)) := by
  apply finite_guard_iff r k r p hp0 M h (G.drift b p) (affineOrbit r G.matrix b x)
  intro t ht i hi
  exact G.affine_stride p hp b x t ht ⟨i,hi⟩

/-- A positive cycle period is constructed from the finite graph, so this
version has no period or matrix-power premise. -/
theorem derived_finite_guard_iff (b x : Nat → Int) (k : Nat)
    (M : Nat → Nat → Int) (h : Nat → Int) :
    (∀ t, Guard r k M h (affineOrbit r G.matrix b x t)) ↔
      (∀ t, t < r+G.commonPeriod → Guard r k M h (affineOrbit r G.matrix b x t)) ∧
      (∀ j, j < k → 0 ≤ dot r (M j) (G.drift b G.commonPeriod)) :=
  G.affine_finite_guard_iff G.commonPeriod G.commonPeriod_positive G.commonPeriod_spec b x k M h

theorem transient_action_zero (t : Nat) (ht : r ≤ t) (i : Fin r)
    (hi : ¬ G.Cyclic i) (x : Nat → Int) : dot r (G.power t i.val) x = 0 := by
  apply sum_zero
  intro j hj
  dsimp only
  rw [G.transient_power_zero t ht i ⟨j,hj⟩ hi,Int.zero_mul]

/-- Every transient affine coordinate becomes constant by time r. -/
theorem transient_coordinate_constant (b x : Nat → Int) (t : Nat) (ht : r ≤ t)
    (i : Fin r) (hi : ¬ G.Cyclic i) :
    affineOrbit r G.matrix b x t i.val = affineOrbit r G.matrix b x r i.val := by
  rw [G.affine_orbit_formula,G.affine_orbit_formula,
    G.transient_action_zero t ht i hi x,G.transient_action_zero r (by omega) i hi x]
  congr 1
  exact zero_tail_prefix (fun s => dot r (G.power s i.val) b) r t ht
    (fun s hs => G.transient_action_zero s hs i hi b)

end ConservedGraph
end PaperAffineDynamics
