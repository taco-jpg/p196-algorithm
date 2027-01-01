import P196.OriginalMotifZeroScalarEscape

/-! Complete imported public types. SOURCE_ONLY_UNCOMPILED. -/
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false

example :
    ∀ b : Frame, ¬ Nonempty (MotifEdge
      (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) b) :=
  @P196.OriginalMotifZeroScalarEscape.eight_boundary_no_outgoing

example :
    ∀ b : Frame, ¬ Nonempty (MotifEdge
      (⟨[8,9,9,15], [4], [], none⟩ : Frame) b) :=
  @P196.OriginalMotifZeroScalarEscape.shortened_four_boundary_no_outgoing

example :
    MotifEdge
    (⟨[8,9,9,15,4], [4], [], none⟩ : Frame)
    (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) :=
  @P196.OriginalMotifZeroScalarEscape.secondEdge

example :
    ∀ (k : Nat),
    Ready ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) ∧
    stepWord ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) = (⟨[17,9,9,10,9], [8], [], none⟩ : Frame).word k :=
  @P196.OriginalMotifZeroScalarEscape.second_edge_sound

example :
    ∃ d : Nat → Nat,
      Canonical (Lychrel196.orbit 196 21) d 12 ∧
      foldPrefix 12 (columnSum d 12) = (⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0 ∧
      V ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0) = Lychrel196.orbit 196 22 ∧
      V ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0) = 450822227944 ∧
      (∀ k : Nat,
        Ready ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) ∧
        ¬ FiniteBad ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) ∧
        ¬ FiniteBad ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) ∧
        stepWord ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) = (⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k ∧
        stepWord (stepWord ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k)) = (⟨[17,9,9,10,9], [8], [], none⟩ : Frame).word k) ∧
      ∀ b : Frame, ¬ Nonempty (MotifEdge (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) b) :=
  @P196.OriginalMotifZeroScalarEscape.actual196_two_step_fixed_boundary_dead_end

#print axioms P196.OriginalMotifZeroScalarEscape.eight_boundary_no_outgoing
#print axioms P196.OriginalMotifZeroScalarEscape.shortened_four_boundary_no_outgoing
#print axioms P196.OriginalMotifZeroScalarEscape.secondEdge
#print axioms P196.OriginalMotifZeroScalarEscape.second_edge_sound
#print axioms P196.OriginalMotifZeroScalarEscape.actual196_two_step_fixed_boundary_dead_end
