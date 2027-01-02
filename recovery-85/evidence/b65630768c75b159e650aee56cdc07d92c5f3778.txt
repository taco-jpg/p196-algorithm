import P196.OriginalMotifNineLongCapEscape

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineLongCapEscape

set_option autoImplicit false
set_option Elab.async false

example : ∀ (n k : Nat),
    9 ∉ (stepWord (stepWord
      ((⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame).word k))).pairs :=
  @P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine

example : ∀ (n : Nat) {b c : Frame}
    (e0 : MotifEdge
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame) b)
    (e1 : MotifEdge b c),
    9 ∉ c.motif :=
  @P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine

example : ∀ (n k : Nat),
    9 ∉ (stepWord (stepWord (stepWord (stepWord
      ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k))))).pairs :=
  @P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine

example : ∀ (n : Nat) {b c d z : Frame}
    (e0 : MotifEdge
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame) b)
    (e1 : MotifEdge b c) (e2 : MotifEdge c d) (e3 : MotifEdge d z),
    9 ∉ z.motif :=
  @P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine

#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine
