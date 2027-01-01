import P196.OriginalMotifNineLongCapProbe

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifCarryCoefficient

set_option autoImplicit false
set_option Elab.async false

example : ∀ (n : Nat),
    ∃ (e : MotifEdge
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame)),
      e.overflow = 0 ∧ e.port = (⟨0,0,1,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.outLeft = [12,9] ∧ e.outMotif = [9] ∧
      e.outRight = 0 :: 1 :: motifPower [0] n ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) =
          ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame).word k) :=
  @P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges

example : ∀ (n : Nat),
    centralDefect
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame) = 99 ∧
    centralDefect
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame) =
        99 - 891 * (10 : Int) ^ (2 * n + 3) ∧
    quadraticProbe 10 (reflectedCarryValue
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)) =
        90000 + 810000 * (10 : Int) ^ (2 * n + 3) :=
  @P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe

example : ∀ (n : Nat),
    ∃ (e : MotifEdge
      (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame)
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame)),
      e.overflow = 1 ∧ e.port = (⟨1,1,0,9,true⟩ : State) ∧
      e.finish = (⟨1,0,0,0,true⟩ : State) ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k) =
          ((⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame).word k) :=
  @P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor

example : ∀ (M : Nat),
    ∃ (n : Nat)
      (e0 : MotifEdge
        (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)
        (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame))
      (e1 : MotifEdge
        (⟨[12,9], [9], 0 :: 1 :: motifPower [0] (n + 1), some 0⟩ : Frame)
        (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] (n + 1), none⟩ : Frame)),
      e0.overflow = 0 ∧ e1.overflow = 1 ∧
      e0.added = 0 ∧ e1.added = 0 ∧
      centralDefect
        (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame) = 99 ∧
      (M : Int) * (10 : Int) ^ (n + 3) <
        quadraticProbe 10 (reflectedCarryValue
          (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)) :=
  @P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded

#print axioms P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges
#print axioms P196.OriginalMotifNineLongCapProbe.nine_long_cap_defect_and_probe
#print axioms P196.OriginalMotifNineLongCapProbe.nine_long_cap_has_preserving_successor
#print axioms P196.OriginalMotifNineLongCapProbe.nine_extendible_normalized_probe_unbounded
