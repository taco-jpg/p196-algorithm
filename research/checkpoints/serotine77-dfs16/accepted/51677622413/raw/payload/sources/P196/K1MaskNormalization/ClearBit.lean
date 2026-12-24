import Init.Data.Nat.Bitwise.Lemmas
import Init.Omega

/-!
Source-only helper draft for the original K1 sparse pair-sum loop.
No compilation or checker execution has occurred for this draft.

`ctz` is a total executable trailing-zero count. Its zero input value is
defined only to make the function total; the original C++ loop calls CTZ
only for nonzero masks. The public nonzero contracts retain that guard.
`clear` is literally the original `a & (a - 1)` update on natural masks.
-/

namespace P196.K1MaskNormalization.PairSum

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def has (a i : Nat) : Prop := a.testBit i = true

def clear (a : Nat) : Nat := a &&& (a - 1)

def ctz (a : Nat) : Nat :=
  if ha : a = 0 then 0
  else if a % 2 = 1 then 0
  else ctz (a / 2) + 1
termination_by a
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)

@[simp] theorem ctz_zero : ctz 0 = 0 := by
  simp [ctz]

theorem ctz_odd {a : Nat} (ha : a ≠ 0) (ho : a % 2 = 1) :
    ctz a = 0 := by
  rw [ctz]
  simp [ha, ho]

theorem ctz_even {a : Nat} (ha : a ≠ 0) (he : a % 2 = 0) :
    ctz a = ctz (a / 2) + 1 := by
  rw [ctz]
  simp [ha, he]

theorem clear_lt {a : Nat} (ha : a ≠ 0) : clear a < a := by
  exact Nat.lt_of_le_of_lt
    (Nat.and_le_right (n := a) (m := a - 1))
    (Nat.sub_lt (Nat.pos_of_ne_zero ha) (by decide))

/-- The selected CTZ position is genuinely set in the original mask. -/
theorem ctz_has {a : Nat} (ha : a ≠ 0) : has a (ctz a) := by
  have all : ∀ n : Nat, n ≠ 0 → has n (ctz n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases ho : n % 2 = 1
      · rw [ctz_odd hn ho]
        simp only [has, Nat.testBit_zero, ho, decide_true]
      · have he : n % 2 = 0 := by omega
        have hhalf : n / 2 ≠ 0 := by omega
        have hlt : n / 2 < n :=
          Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
        have hb := ih (n / 2) hlt hhalf
        rw [ctz_even hn he]
        simpa only [has, Nat.testBit_succ] using hb
  exact all a ha

/-- Every strictly smaller bit position is absent. This also holds at zero. -/
theorem ctz_lower_false (a i : Nat) (hi : i < ctz a) :
    a.testBit i = false := by
  have all : ∀ n : Nat, ∀ j : Nat, j < ctz n → n.testBit j = false := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hj
      by_cases hn : n = 0
      · subst n
        simp only [ctz_zero] at hj
        omega
      · by_cases ho : n % 2 = 1
        · rw [ctz_odd hn ho] at hj
          omega
        · have he : n % 2 = 0 := by omega
          have hc := ctz_even hn he
          cases j with
          | zero =>
            simp [Nat.testBit_zero, he]
          | succ j =>
            have hj' : j < ctz (n / 2) := by omega
            have hlt : n / 2 < n :=
              Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
            simpa only [Nat.testBit_succ] using ih (n / 2) hlt j hj'
  exact all a i hi

theorem ctz_min {a i : Nat} (_ha : a ≠ 0) (hi : i < ctz a) :
    ¬ has a i := by
  simp [has, ctz_lower_false a i hi]

/-- Exact bit semantics of the original sparse-loop update. -/
theorem testBit_clear (a i : Nat) :
    (clear a).testBit i = (a.testBit i && decide (i ≠ ctz a)) := by
  induction a using Nat.strongRecOn generalizing i with
  | ind a ih =>
    by_cases ha : a = 0
    · subst a
      simp only [clear, Nat.zero_and, Nat.zero_testBit, Bool.false_and]
    · by_cases ho : a % 2 = 1
      · have hc := ctz_odd ha ho
        have hd : (a - 1) / 2 = a / 2 := by omega
        cases i with
        | zero =>
          have hm : (a - 1) % 2 = 0 := by omega
          simp [clear, Nat.testBit_and, Nat.testBit_zero, hc, ho, hm]
        | succ i =>
          change (a &&& (a - 1)).testBit (i + 1) =
            (a.testBit (i + 1) && decide (i + 1 ≠ ctz a))
          rw [Nat.testBit_and]
          simp [Nat.testBit_succ, hd, hc]
      · have he : a % 2 = 0 := by omega
        have hc := ctz_even ha he
        have hd : (a - 1) / 2 = a / 2 - 1 := by omega
        cases i with
        | zero =>
          simp [clear, Nat.testBit_and, Nat.testBit_zero, hc, he]
        | succ i =>
          have hlt : a / 2 < a :=
            Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
          calc
            (clear a).testBit (i + 1) = (clear (a / 2)).testBit i := by
              change (a &&& (a - 1)).testBit (i + 1) =
                ((a / 2) &&& (a / 2 - 1)).testBit i
              rw [Nat.testBit_and a (a - 1) (i + 1),
                Nat.testBit_and (a / 2) (a / 2 - 1) i,
                Nat.testBit_succ a i, Nat.testBit_succ (a - 1) i, hd]
            _ = ((a / 2).testBit i && decide (i ≠ ctz (a / 2))) :=
              ih (a / 2) hlt i
            _ = (a.testBit (i + 1) && decide (i + 1 ≠ ctz a)) := by
              simp only [Nat.testBit_succ, hc, ne_eq, Nat.add_right_cancel_iff]

theorem has_clear_iff {a i : Nat} (_ha : a ≠ 0) :
    has (clear a) i ↔ has a i ∧ i ≠ ctz a := by
  simp only [has, testBit_clear, Bool.and_eq_true, decide_eq_true_eq]

/-- A legal finite-width nonzero mask has an in-range CTZ result. -/
theorem ctz_lt_of_lt_two_pow {a w : Nat} (ha : a ≠ 0) (hw : a < 2 ^ w) :
    ctz a < w := by
  have hbit : a.testBit (ctz a) = true := ctz_has ha
  have hp : 2 ^ ctz a ≤ a := Nat.testBit_implies_ge hbit
  by_cases hc : ctz a < w
  · exact hc
  · have hle : w ≤ ctz a := by omega
    have hpow : 2 ^ w ≤ 2 ^ ctz a :=
      Nat.pow_le_pow_right (by decide) hle
    omega

#print axioms clear_lt
#print axioms ctz_has
#print axioms ctz_min
#print axioms testBit_clear
#print axioms has_clear_iff
#print axioms ctz_lt_of_lt_two_pow

end P196.K1MaskNormalization.PairSum
