import P196.BulkCarryArithmetic.MixedCarries.Main

/-! The five-no-overflow / twenty-actual-step quantitative consequence. -/

namespace PaperMixedCarries

open PaperBulkFixedPoints

/-- Every block of four steps containing a no-overflow doubles the
common divisor. No spatial-period bound is used. -/
theorem four_block_power (r : Nat) (g : Nat → Bool) (q c h : Nat → Row)
    (hs : UniformTrajectory (4*r) g q c h)
    (hz : ∀ b, b < r → ∃ j, j < 4 ∧ g (4*b+j) = false) :
    Common ((2 : Int)^r) (q (4*r)) := by
  induction r with
  | zero => intro i; exact ⟨difference (q 0) i,by simp⟩
  | succ r ih =>
    have hp := ih (fun t ht => hs t (by omega)) (fun b hb => hz b (by omega))
    obtain ⟨j,hj,hgj⟩ := hz r (by omega)
    have ht : UniformTrajectory 4 (fun t => g (4*r+t))
        (fun t => q (4*r+t)) (fun t => c (4*r+t)) (fun t => h (4*r+t)) := by
      intro t ht
      simpa only [Nat.add_assoc] using hs (4*r+t) (by omega)
    have he := sequence_amplifies 4 (fun t => g (4*r+t))
      (fun t => q (4*r+t)) (fun t => c (4*r+t)) (fun t => h (4*r+t))
      ht j hj hgj ((2 : Int)^r) (by simpa using hp)
    have hr : 4*(r+1) = 4*r+4 := by omega
    simpa only [hr,Int.pow_succ,Int.mul_comm] using he

/-- In twenty steps with a no-overflow in each consecutive four-step
block, every bounded bulk that keeps spatially uniform carries is constant. -/
theorem twenty_step_uniform_collapse (g : Nat → Bool) (q c h : Nat → Row)
    (hs : UniformTrajectory 20 g q c h)
    (hz : ∀ b, b < 5 → ∃ j, j < 4 ∧ g (4*b+j) = false) :
    ∀ i, q 20 i = q 20 0 := by
  have hd := four_block_power 5 g q c h hs hz
  have hb := (hs 19 (by decide)).1.output_bounded
  exact common_thirty_two_constant (q 20) hb hd

end PaperMixedCarries
