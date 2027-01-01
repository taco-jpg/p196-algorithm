import Std

/-! Local exact arithmetic for the full-port complement construction.
Draft: no Lean toolchain was available in the research environment. -/
namespace StrictGFComplement

/-- Two ordinary decimal column equations, with the same raw mirrored sum. -/
theorem column_complement (q l h L H u v : Int)
    (low : q + l = 10 * L + u)
    (high : q + H = 10 * h + v) :
    (18 - q) + (1 - l) = 10 * (1 - L) + (9 - u) ∧
    (18 - q) + (1 - H) = 10 * (1 - h) + (9 - v) := by
  omega

/-- Both possible local outputs (F and G, respectively). -/
theorem output_complement (u v d : Int) :
    (9 - u) + (9 - v) = 18 - (u + v) ∧
    (9 - u) + (9 - d) = 18 - (u + d) := by
  omega

/-- At an even terminal the inward carries must coincide. -/
theorem even_center_complement (l h : Int) :
    l = h ↔ 1 - l = 1 - h := by
  omega

/-- At an odd terminal the doubled real center obeys the same conjugacy. -/
theorem odd_center_complement (c l h v : Int)
    (physical : 2 * c + l = 10 * h + v) :
    2 * (9 - c) + (1 - l) = 10 * (1 - h) + (9 - v) := by
  omega

/-- No complement changes the carry or digit range. -/
theorem bit_complement (b : Int) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ 1 - b ∧ 1 - b ≤ 1 := by omega

theorem digit_complement (d : Int) (hd : 0 ≤ d ∧ d ≤ 9) :
    0 ≤ 9 - d ∧ 9 - d ≤ 9 := by omega

theorem pair_complement (q : Int) (hq : 0 ≤ q ∧ q ≤ 18) :
    0 ≤ 18 - q ∧ 18 - q ≤ 18 := by omega

#print axioms column_complement
#print axioms output_complement
#print axioms even_center_complement
#print axioms odd_center_complement
end StrictGFComplement
