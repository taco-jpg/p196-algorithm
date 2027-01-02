import P196.OriginalMotifNineLongCapProbe

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example : ∀ (n : Nat),
    ∃ (e : MotifEdge
      (⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)
      (⟨[9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame)),
      e.overflow = 0 ∧ e.port = (⟨0,0,1,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.outLeft = [9] ∧ e.outMotif = [9] ∧
      e.outRight = 0 :: 1 :: motifPower [0] n ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) =
          ((⟨[9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame).word k) :=
  @P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges

#print axioms P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges
