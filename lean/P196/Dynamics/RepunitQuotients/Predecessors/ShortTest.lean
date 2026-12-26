import P196.Dynamics.RepunitQuotients.Predecessors.Definitions

/-! A finite necessary window test for the canonical palindrome in a shortest return.
The two Boolean parameters are independent actual inner borrows. -/

namespace PaperX07Predecessors

def reverseThree (x : Int) : Int :=
  100 * (x % 10) + 10 * (x / 10 % 10) + x / 100 % 10

def deltaLow (r : Prefix) : Int := (-r.low) % 10000
def deltaHigh (r : Prefix) (b : Bool) : Int := r.high - bit b
def yLow (r : Prefix) : Int := deltaLow r / 10
def yHigh (r : Prefix) (b : Bool) : Int := deltaHigh r b / 10
def xLow (r : Prefix) (b : Bool) : Int := (yLow r - reverseThree (yHigh r b)) % 1000
def xHigh (r : Prefix) (b c : Bool) : Int :=
  yHigh r b - reverseThree (yLow r) - bit c + 1000

def ShortTest (r : Prefix) (b c : Bool) : Prop :=
  0 ≤ deltaHigh r b ∧ deltaHigh r b < 10000 ∧ deltaLow r % 10 = 5 ∧
  0 ≤ xHigh r b c ∧ xHigh r b c < 1000 ∧ xLow r b % 10 ≠ 0 ∧
  xLow r b = reverseThree (xHigh r b c)

instance (r : Prefix) (b c : Bool) : Decidable (ShortTest r b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

def shortPossible (r : Prefix) : Bool :=
  [false, true].any fun b => [false, true].any fun c => decide (ShortTest r b c)

theorem short_first_difference (r : Prefix) (b c : Bool)
    (hv : Valid r) (ht : ShortTest r b c) : r.r0 = 5 := by
  have hb : bit b = 0 ∨ bit b = 1 := by cases b <;> simp [bit]
  simp only [Valid] at hv
  simp only [ShortTest, deltaHigh, deltaLow, Prefix.low, Prefix.high] at ht
  omega


end PaperX07Predecessors
