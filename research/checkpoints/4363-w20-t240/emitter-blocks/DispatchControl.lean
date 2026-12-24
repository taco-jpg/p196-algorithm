import Std
namespace W20CandidateEmissionControl
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
theorem exact_generated_dispatch (P : Nat → Prop)
    (edge_block_00 : P 0)
    (edge_block_01 : P 20)
    (edge_block_02 : P 40)
    (edge_block_03 : P 60)
    (edge_block_04 : P 80)
    (edge_block_05 : P 100)
    (edge_block_06 : P 120)
    (edge_block_07 : P 140)
    (edge_block_08 : P 160)
    (edge_block_09 : P 180)
    (edge_block_10 : P 200)
    (edge_block_11 : P 220) :
    ∀ b : Fin 12, P (20*b.val) := by
  intro b
  have hb := b.isLt
  have hcases : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
  · simpa only [h0] using edge_block_00
  · simpa only [h1] using edge_block_01
  · simpa only [h2] using edge_block_02
  · simpa only [h3] using edge_block_03
  · simpa only [h4] using edge_block_04
  · simpa only [h5] using edge_block_05
  · simpa only [h6] using edge_block_06
  · simpa only [h7] using edge_block_07
  · simpa only [h8] using edge_block_08
  · simpa only [h9] using edge_block_09
  · simpa only [h10] using edge_block_10
  · simpa only [h11] using edge_block_11
#print axioms exact_generated_dispatch
end W20CandidateEmissionControl
