import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact

/-! Relaxed four-transition port graph only. Explicit arbitrarily long
two-sided carry paths from the same row-25 frontier. The original growing
maps, ancestral constraints and actual attainability are NOT encoded.
No assertion about existence of a decimal Lychrel number. -/
namespace Actual196SixRelaxedAllWidths

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def bit (n j : Nat) : Nat := n / (2^j) % 2

def weights (a c i : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let h := SevenColumn.lowDigit i (bit a 0) + SevenColumn.lowDigit i (bit c 0)
  let g := SevenColumn.lowDigit h (bit a 1) + SevenColumn.lowDigit h (bit c 1)
  let f := SevenColumn.lowDigit g (bit a 2) + SevenColumn.lowDigit g (bit c 2)
  let e := SevenColumn.lowDigit f (bit a 3) + SevenColumn.lowDigit f (bit c 3)
  (i,h,g,f,e)

def carryPack (w : Nat × Nat × Nat × Nat × Nat) (p : Nat) : Nat :=
  SevenColumn.carry w.1 (bit p 0) +
  2 * SevenColumn.carry w.2.1 (bit p 1) +
  4 * SevenColumn.carry w.2.2.1 (bit p 2) +
  8 * SevenColumn.carry w.2.2.2.1 (bit p 3)

def advance (state code : Nat) : Option Nat :=
  let a := state / 16
  let b := state % 16
  let c := code / 19
  let i := code % 19
  let w := weights a c i
  if c < 16 ∧ carryPack w c = b then
    some (16 * carryPack w a + c)
  else none

def oddClose (state i : Nat) : Bool :=
  let a := state / 16
  let b := state % 16
  decide (i ≤ 18 ∧ carryPack (weights a a i) a = b)

def evenClose (state i z : Nat) : Bool :=
  let a := state / 16
  let b := state % 16
  let w := weights a z i
  decide (i ≤ 18 ∧ z < 16 ∧ carryPack w a = z ∧ carryPack w z = b)

def repeatAdvance (state code : Nat) : Nat → Option Nat
  | 0 => some state
  | n+1 => (repeatAdvance state code n).bind (fun s => advance s code)

theorem explicit_repeatable_edge :
    advance 161 29 = some 17 ∧ advance 17 29 = some 17 := by
  constructor <;> decide

theorem both_centers_at_entry_and_loop :
    oddClose 161 10 = true ∧ evenClose 161 10 1 = true ∧
    oddClose 17 10 = true ∧ evenClose 17 10 1 = true := by
  decide

theorem positive_depth (n : Nat) :
    repeatAdvance 161 29 (n+1) = some 17 := by
  induction n with
  | zero =>
    change advance 161 29 = some 17
    exact explicit_repeatable_edge.1
  | succ n ih =>
    simp only [repeatAdvance, ih]
    exact explicit_repeatable_edge.2

theorem local_all_depths (n : Nat) :
    ∃ s, repeatAdvance 161 29 n = some s ∧
      oddClose s 10 = true ∧ evenClose s 10 1 = true := by
  cases n with
  | zero =>
    exact ⟨161, rfl, both_centers_at_entry_and_loop.1,
      both_centers_at_entry_and_loop.2.1⟩
  | succ n =>
    exact ⟨17, positive_depth n, both_centers_at_entry_and_loop.2.2.1,
      both_centers_at_entry_and_loop.2.2.2⟩

/- After n reflected pairs, the remaining seam is at column 25+n.
Odd and even lengths are respectively 51+2*n and 52+2*n. -/
theorem local_all_widths (L : Nat) (hL : 51 ≤ L) :
    ∃ n s, repeatAdvance 161 29 n = some s ∧
      ((L = 51+2*n ∧ oddClose s 10 = true) ∨
       (L = 52+2*n ∧ evenClose s 10 1 = true)) := by
  let n := (L-51)/2
  obtain ⟨s, hp, ho, he⟩ := local_all_depths n
  refine ⟨n, s, hp, ?_⟩
  by_cases hz : (L-51)%2 = 0
  · left
    exact ⟨by dsimp [n]; omega, ho⟩
  · right
    exact ⟨by dsimp [n]; omega, he⟩

end Actual196SixRelaxedAllWidths

#print axioms Actual196SixRelaxedAllWidths.explicit_repeatable_edge
#print axioms Actual196SixRelaxedAllWidths.both_centers_at_entry_and_loop
#print axioms Actual196SixRelaxedAllWidths.positive_depth
#print axioms Actual196SixRelaxedAllWidths.local_all_depths
#print axioms Actual196SixRelaxedAllWidths.local_all_widths
