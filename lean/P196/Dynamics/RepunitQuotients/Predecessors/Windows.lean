import P196.Dynamics.RepunitQuotients.Predecessors.Digits
import P196.Dynamics.RepunitQuotients.Predecessors.Borrow

/-! Actual decimal complementary blocks imply the finite predecessor relation. -/

namespace PaperX07Predecessors

open X07GuardBridge PaperX07Rigidity DecimalQuantitativeMass

theorem cut_power (m : Nat) (hm : 4 ≤ m) :
    10 ^ m = 10000 * 10 ^ (m - 4) := by
  rw [show m = (m - 4) + 4 by omega, Nat.pow_add]
  simp [Nat.mul_comm, show m - 4 + 4 - 4 = m - 4 by omega]

theorem low_window (m A C : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m)
    (g : Bool)
    (he : (C : Int) + paddedReverse m A + 1 =
      (A : Int) + 9 * (10 ^ m : Nat) * bit g) :
    ((C % 10000 : Nat) : Int) = ((outer m A).low - 1) % 10000 := by
  have hp := cut_power m hm
  have hpI := congrArg (fun x : Nat => (x : Int)) hp
  simp only [Int.natCast_mul] at hpI
  change ((10 ^ m : Nat) : Int) = 10000 * ((10 ^ (m - 4) : Nat) : Int) at hpI
  have hd : (C : Int) + paddedReverse m A + 1 =
      (A : Int) + 10000 * (9 * ((10 ^ (m - 4) : Nat) : Int) * bit g) := by
    rw [hpI] at he
    calc
      _ = _ := he
      _ = _ := by simp only [Int.mul_assoc]; congr 1; ac_rfl
  have hr := subtraction_remainder (A : Int) (paddedReverse m A : Int) (C : Int)
    10000 (9 * ((10 ^ (m - 4) : Nat) : Int) * bit g) hd
  rw [(outer_encoding m A hm hA).1]
  exact hr

theorem high_window (m A C : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m)
    (g : Bool)
    (he : (C : Int) + paddedReverse m A + 1 =
      (A : Int) + 9 * (10 ^ m : Nat) * bit g) :
    ∃ b : Bool, ((C / 10 ^ (m - 4) : Nat) : Int) =
      -(outer m A).high - bit b + 90000 * bit g := by
  have hp := cut_power m hm
  have hpI := congrArg (fun x : Nat => (x : Int)) hp
  simp only [Int.natCast_mul] at hpI
  change ((10 ^ m : Nat) : Int) = 10000 * ((10 ^ (m - 4) : Nat) : Int) at hpI
  have hD : (0 : Int) < ((10 ^ (m - 4) : Nat) : Int) := by
    have := Nat.pow_pos (by decide : 0 < 10) (n := m - 4)
    omega
  have hd : (C : Int) + paddedReverse m A + 1 =
      (A : Int) + ((10 ^ (m - 4) : Nat) : Int) * (90000 * bit g) := by
    rw [hpI] at he
    calc
      _ = _ := he
      _ = _ := by
        simp only [Int.mul_assoc]
        have hc : (9 : Int) * (10000 * (((10 ^ (m - 4) : Nat) : Int) * bit g)) =
            ((10 ^ (m - 4) : Nat) : Int) * (90000 * bit g) := by
          calc
            _ = (9 * 10000) * (((10 ^ (m - 4) : Nat) : Int) * bit g) := by ac_rfl
            _ = _ := by
              change (90000 : Int) * (((10 ^ (m - 4) : Nat) : Int) * bit g) = _
              ac_rfl
        exact congrArg (fun z => (A : Int) + z) hc
  obtain ⟨b, hb⟩ := borrow_at_cut (A : Int) (paddedReverse m A : Int) (C : Int)
    ((10 ^ (m - 4) : Nat) : Int) (90000 * bit g) hD hd
  refine ⟨b, ?_⟩
  rw [(outer_encoding m A hm hA).2]
  change (C : Int) / ((10 ^ (m - 4) : Nat) : Int) =
    -((paddedReverse m A : Int) / ((10 ^ (m - 4) : Nat) : Int) -
      (A : Int) / ((10 ^ (m - 4) : Nat) : Int)) - bit b + 90000 * bit g
  omega

theorem numeric_window (m A C : Nat) (hm : 4 ≤ m) (hA : A < 10 ^ m)
    (g : Bool)
    (he : (C : Int) + paddedReverse m A + 1 =
      (A : Int) + 9 * (10 ^ m : Nat) * bit g)
    (hc : if g then 8 * 10 ^ m ≤ C ∧ C < 9 * 10 ^ m else C < 10 ^ m) :
    ∃ b : Bool, WindowStep (outer m A) (outer (m + if g then 1 else 0) C) g b := by
  obtain ⟨b, hb⟩ := high_window m A C hm hA g he
  have hl := low_window m A C hm hA g he
  have hp := cut_power m hm
  have hD : 0 < 10 ^ (m - 4) := Nat.pow_pos (by decide)
  refine ⟨b, ?_⟩
  cases g with
  | false =>
    simp only [Bool.false_eq_true, if_false, bit, Int.mul_zero, Int.add_zero] at hc hb ⊢
    have hupper : C / 10 ^ (m - 4) < 10000 := by
      apply (Nat.div_lt_iff_lt_mul hD).mpr
      rwa [hp] at hc
    have hnonneg : (0 : Int) ≤ ((C / 10 ^ (m - 4) : Nat) : Int) := Int.ofNat_zero_le _
    simp only [WindowStep, bit, Bool.false_eq_true, if_false, Int.mul_zero,
      Int.add_zero, Nat.add_zero]
    refine ⟨by omega, by omega, ?_⟩
    change ofBlocks ((C % 10000 : Nat) : Int) ((C / 10 ^ (m - 4) : Nat) : Int) = _
    rw [hl, hb]
  | true =>
    simp only [if_true, bit, Int.mul_one] at hc hb
    have hupper : C / 10 ^ (m - 4) < 90000 := by
      apply (Nat.div_lt_iff_lt_mul hD).mpr
      rw [hp] at hc
      omega
    have hlower : 80000 ≤ C / 10 ^ (m - 4) := by
      apply (Nat.le_div_iff_mul_le hD).mpr
      rw [hp] at hc
      omega
    have hshift : ((C / 10 ^ (m + 1 - 4) : Nat) : Int) =
        ((C / 10 ^ (m - 4) : Nat) : Int) / 10 := by
      rw [show m + 1 - 4 = (m - 4) + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rfl
    simp only [WindowStep, bit, if_true, Int.mul_one]
    refine ⟨by omega, by omega, ?_⟩
    change ofBlocks ((C % 10000 : Nat) : Int) ((C / 10 ^ (m + 1 - 4) : Nat) : Int) = _
    rw [hl, hshift]
    congr 1
    omega

end PaperX07Predecessors
