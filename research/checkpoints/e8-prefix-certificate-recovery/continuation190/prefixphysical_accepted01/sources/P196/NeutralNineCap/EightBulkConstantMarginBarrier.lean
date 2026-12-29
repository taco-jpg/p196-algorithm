import P196.NeutralNineCap.EightBulkRotation

/-! A literal E8 collar cannot end at a cut with two equal
source coefficients immediately before it. This applies to a
constant left margin at a selected opposed gap. It does not
exclude another shifted or encoded window construction. -/
namespace NeutralNineCap.EightBulkConstantMarginBarrier

open NeutralNineCap.FrontierZeroCycle NeutralNineCap.EightBulkRotation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_two_table :
    ∀ p : Fin 2, ∀ r : Fin 8,
      ((if p.val=0 then eightEven else eightOdd).rotateLeft r.val).getD 6 0 ≠
      ((if p.val=0 then eightEven else eightOdd).rotateLeft r.val).getD 7 0 := by
  decide +kernel

/-- Both literal E8 words, at every original phase and rotation,
have different coefficients at the last two collar positions. -/
theorem word_last_two_ne (t : Nat) :
    (word t).getD 6 0 ≠ (word t).getD 7 0 := by
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  simpa only [word,p,r] using last_two_table p r

/-- The margin hypothesis uses the original absolute source
indices cut-margin <= i < cut. The collar is required to occupy
the eight actual positions immediately before that same cut.
No overflow, target-step, periodicity or finite-range claim is
needed for this direct spatial obstruction. -/
theorem no_e8_collar_before_constant_margin
    (q : Nat → Nat) (cut margin label t : Nat)
    (hcut : 8≤cut) (hmargin : 2≤margin) (hfit : margin≤cut)
    (hleft : ∀ i,cut-margin≤i→i<cut→q i=label)
    (hcollar : ∀ i,i<8→q (cut-8+i)=(word t).getD i 0) : False := by
  have h6 := hcollar 6 (by decide)
  have h7 := hcollar 7 (by decide)
  have hl6 := hleft (cut-2) (by omega) (by omega)
  have hl7 := hleft (cut-1) (by omega) (by omega)
  have hi6 : cut-8+6=cut-2 := by omega
  have hi7 : cut-8+7=cut-1 := by omega
  rw [hi6] at h6
  rw [hi7] at h7
  exact word_last_two_ne t
    (h6.symm.trans (hl6.trans (hl7.symm.trans h7)))

end NeutralNineCap.EightBulkConstantMarginBarrier
