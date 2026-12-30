import P196.DigitCarry.Charges.FoldedWordsMod11.Words

/-! Constructive surjectivity of the exact three center charges in
Agent14ChargeSaturation. No ordinary transition is asserted by this map. -/
namespace PaperChargeSaturation

def chooseR (a b : Int) : Int := (b - a) % 3
def chooseS (a b : Int) : Int := 18 + (4 * (b + 3 * chooseR a b)) % 9
def chooseU (a b c : Int) : Int :=
  let r := chooseR a b
  let s := chooseS a b
  let lo := s - 18
  lo + (3 * (c - 4 * lo + 2 * s - 2 * r)) % 11
def chooseV (a b c : Int) : Int := chooseS a b - chooseU a b c

/-- Explicit coefficients attain every integer target triple modulo 3,9,11.
The center's final coefficient is 2*r, with r in 0..2. -/
theorem constructive_surjectivity (a b c : Int) :
    let r := chooseR a b
    let u := chooseU a b c
    let v := chooseV a b c
    0 ≤ r ∧ r ≤ 2 ∧ 0 ≤ u ∧ u ≤ 18 ∧ 0 ≤ v ∧ v ≤ 18 ∧
      (u + v + 2 * r - a) % 3 = 0 ∧
      (-2 * u - 2 * v - 3 * r - b) % 9 = 0 ∧
      (2 * u - 2 * v + 2 * r - c) % 11 = 0 := by
  dsimp [chooseR,chooseS,chooseU,chooseV]
  omega

theorem legal_coefficients_for_all_charges (a b c : Int) :
    ∃ u v r : Nat, u ≤ 18 ∧ v ≤ 18 ∧ r ≤ 2 ∧
      ((u : Int) + v + 2 * r - a) % 3 = 0 ∧
      (-2 * (u : Int) - 2 * v - 3 * r - b) % 9 = 0 ∧
      (2 * (u : Int) - 2 * v + 2 * r - c) % 11 = 0 := by
  have h := constructive_surjectivity a b c
  dsimp only at h
  refine ⟨(chooseU a b c).toNat,(chooseV a b c).toNat,(chooseR a b).toNat,?_,?_,?_,?_,?_,?_⟩ <;> omega

end PaperChargeSaturation
