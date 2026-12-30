import P196.BulkCarryArithmetic.LinearCharges.Congruence

/-! Weighted finite-window telescoping modulo b^2-1. This module is
algebraic; the physical module supplies every local column equation from
the actual schoolbook normalization of an ordinary digit word. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges

def modulus (b : Int) : Int := b * b - 1

def weightedWindow (b : Int) (P : Nat → Int) (L H : Nat) : Int :=
  window (fun i => b ^ i * P i) L H

theorem weightedWindow_succ (b : Int) (P : Nat → Int) (L H : Nat) :
    weightedWindow b P L (H + 1) = weightedWindow b P L H + b ^ H * P H :=
  window_succ_right _ _ _

theorem congruent_telescope (M A : Int) (w P Q F : Nat → Int) (L H : Nat)
    (hLH : L ≤ H)
    (h : ∀ i, L ≤ i → i < H → Cong M (w i * Q i) (A * (w i * P i) + F i - F (i+1))) :
    Cong M (window (fun i => w i * Q i) L H)
      (A * window (fun i => w i * P i) L H + F L - F H) := by
  induction H with
  | zero =>
    have hL : L = 0 := by omega
    subst L
    simp only [window_self, Int.mul_zero, Int.zero_add, Int.sub_self]
    exact Cong.refl M 0
  | succ H ih =>
    by_cases he : L = H + 1
    · subst L
      simp only [window_self, Int.mul_zero, Int.zero_add, Int.sub_self]
      exact Cong.refl M 0
    · have hLH' : L ≤ H := by omega
      have hh := (ih hLH' (fun i hiL hiH => h i hiL (by omega))).add (h H hLH' (by omega))
      rw [window_succ_right, window_succ_right]
      have hr : (A * window (fun i => w i * P i) L H + F L - F H) +
          (A * (w H * P H) + F H - F (H+1)) =
          A * (window (fun i => w i * P i) L H + w H * P H) + F L - F (H+1) := by
        rw [Int.mul_add]
        omega
      rwa [hr] at hh

theorem column_zero_balance (b q p a a' d d' : Int) :
    Cong (modulus b) (q * (2*p+a-b*a'+d'-b*d))
      (2*(q*p)+q*(a-b*d)-(q*b)*(a'-b*d')) := by
  unfold Cong modulus
  refine ⟨-q*d', ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.one_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  have htwo : q * (p * 2) = 2 * (q * p) := by ac_rfl
  omega

theorem column_one_balance (b q p p' a a' d d' : Int) :
    Cong (modulus b) (q * (p+p'+a-b*a'+d-b*d'))
      ((b+1)*(q*p)+q*(p'+a-b*d')-(q*b)*(p+a'-b*d)) := by
  unfold Cong modulus
  refine ⟨-q*d, ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.one_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem terminal_zero_balance (b q a d : Int) :
    Cong (modulus b) (-(q*b)*(a-b*d)) (q*(-b*a+d)) := by
  unfold Cong modulus
  refine ⟨q*d, ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.one_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem terminal_one_balance (b q p a d : Int) :
    Cong (modulus b) (-(q*b)*(p+a-b*d)) (q*(-b*p-b*a+d)) := by
  unfold Cong modulus
  refine ⟨q*d, ?_⟩
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.mul_assoc, Int.one_mul]
  simp only [Int.mul_left_comm, Int.mul_comm]
  omega

theorem weighted_zero_window (b : Int) (P A B Q : Nat → Int) (L H : Nat)
    (hLH : L ≤ H) (hH : 0 < H)
    (h : ∀ i, L ≤ i → i < H →
      Q i = 2*P i + A i - b*A (i+1) + B (i+1) - b*B i) :
    Cong (modulus b) (weightedWindow b Q L H)
      (2*weightedWindow b P L H + b^L*(A L-b*B L) +
        b^(H-1)*(-b*A H+B H)) := by
  let F := fun i => b^i*(A i-b*B i)
  have ht := congruent_telescope (modulus b) 2 (fun i => b^i) P Q F L H hLH (by
    intro i hiL hiH
    rw [h i hiL hiH]
    simpa only [F, Int.pow_succ] using column_zero_balance b (b^i) (P i)
      (A i) (A (i+1)) (B i) (B (i+1)))
  have he : H = (H-1)+1 := by omega
  have hp : b^H = b^(H-1)*b := by rw [he, Int.pow_succ]; congr 1 <;> omega
  have hb := terminal_zero_balance b (b^(H-1)) (A H) (B H)
  have hb' := (Cong.refl (modulus b)
    (2*weightedWindow b P L H + b^L*(A L-b*B L))).add hb
  have hh : Cong (modulus b)
      (2*weightedWindow b P L H + b^L*(A L-b*B L) - b^H*(A H-b*B H))
      (2*weightedWindow b P L H + b^L*(A L-b*B L) + b^(H-1)*(-b*A H+B H)) := by
    simpa only [hp, Int.neg_mul, Int.sub_eq_add_neg] using hb'
  exact ht.trans hh

theorem weighted_one_window (b : Int) (P A B Q : Nat → Int) (L H : Nat)
    (hLH : L ≤ H) (hL : 0 < L)
    (h : ∀ i, L ≤ i → i < H →
      Q i = P i + P (i-1) + A i - b*A (i+1) + B i - b*B (i-1)) :
    Cong (modulus b) (weightedWindow b Q L H)
      ((b+1)*weightedWindow b P L H + b^L*(P (L-1)+A L-b*B (L-1)) +
        b^(H-1)*(-b*P (H-1)-b*A H+B (H-1))) := by
  let F := fun i => b^i*(P (i-1)+A i-b*B (i-1))
  have ht := congruent_telescope (modulus b) (b+1) (fun i => b^i) P Q F L H hLH (by
    intro i hiL hiH
    rw [h i hiL hiH]
    simpa only [F, Int.pow_succ, Nat.add_sub_cancel] using column_one_balance b (b^i)
      (P i) (P (i-1)) (A i) (A (i+1)) (B i) (B (i-1)))
  have he : H = (H-1)+1 := by omega
  have hp : b^H = b^(H-1)*b := by rw [he, Int.pow_succ]; congr 1 <;> omega
  have hb := terminal_one_balance b (b^(H-1)) (P (H-1)) (A H) (B (H-1))
  have hb' := (Cong.refl (modulus b)
    ((b+1)*weightedWindow b P L H + b^L*(P (L-1)+A L-b*B (L-1)))).add hb
  have hh : Cong (modulus b)
      ((b+1)*weightedWindow b P L H + b^L*(P (L-1)+A L-b*B (L-1)) -
        b^H*(P (H-1)+A H-b*B (H-1)))
      ((b+1)*weightedWindow b P L H + b^L*(P (L-1)+A L-b*B (L-1)) +
        b^(H-1)*(-b*P (H-1)-b*A H+B (H-1))) := by
    simpa only [hp, Int.neg_mul, Int.sub_eq_add_neg] using hb'
  exact ht.trans hh

end PaperCentreBoundaryFlux
