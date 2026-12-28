import Lean.Elab.Tactic.Omega

namespace P196.Research.MiddleFutureScalarIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem middle_future_scalar
    (q19 q20 qh20 qh21 b20 bh20 bh21 c19 c20 ch20 ch21 : Nat)
    (hqh21 : qh21 ≤ 1) (hbh21 : bh21 ≤ 1)
    (hch20 : ch20 ≤ 1) (hch21 : ch21 ≤ 1)
    (hqback : qh20 = (q20 + qh21) / 10)
    (hbback : bh20 = (b20 + bh21) / 10)
    (hcback : ch20 = (c20 + ch21) / 10)
    (hbe : b20 = (q20 + 1) % 10 + (q19 + qh20) % 10)
    (hce19 : c19 = 2 * q19 - 21 + bh20)
    (hce20 : c20 = (b20 + 1) % 10 + (b20 + bh21) % 10)
    (hd19 : (c19 + 1) % 10 + (c19 + ch20) % 10 ≤ 9)
    (hd20 : (c20 + 1) % 10 + (c20 + ch21) % 10 ≤ 9) :
    (q19 = 16 → q20 ≠ 10 ∧ q20 ≠ 14 ∧ q20 ≠ 15) ∧
    (q19 = 17 → q20 ≠ 0 ∧ q20 ≠ 4 ∧ q20 ≠ 5 ∧
      q20 ≠ 7 ∧ q20 ≠ 8 ∧ q20 ≠ 9) := by
  have bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
    clear hqh21 hbh21 hch20 hch21 hqback hbback hcback hbe hce19 hce20 hd19 hd20
    omega
  constructor
  · intro h19
    subst q19
    refine ⟨?_, ?_, ?_⟩ <;>
      intro h20 <;>
      subst q20 <;>
      rcases bit_cases qh21 hqh21 with hq | hq <;>
      rcases bit_cases bh21 hbh21 with hb | hb <;>
      rcases bit_cases ch20 hch20 with hc | hc <;>
      rcases bit_cases ch21 hch21 with hd | hd <;>
      subst qh21 bh21 ch20 ch21 qh20 b20 bh20 c19 c20 <;>
      simp_all
  · intro h19
    subst q19
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h20 <;>
      subst q20 <;>
      rcases bit_cases qh21 hqh21 with hq | hq <;>
      rcases bit_cases bh21 hbh21 with hb | hb <;>
      rcases bit_cases ch20 hch20 with hc | hc <;>
      rcases bit_cases ch21 hch21 with hd | hd <;>
      subst qh21 bh21 ch20 ch21 qh20 b20 bh20 c19 c20 <;>
      simp_all

#print axioms middle_future_scalar
end P196.Research.MiddleFutureScalarIsolated
