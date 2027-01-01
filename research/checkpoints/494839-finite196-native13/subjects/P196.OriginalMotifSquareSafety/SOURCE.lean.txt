import P196.OriginalMotifSquare
import P196.OriginalMotifBaseSafety

/-!
Exact safety transport for the existing square half-frame reduction.
The original finite-Bad predicate is invariant under positive repetition;
the half frame at parameter 1 is the original frame at parameter 0.
Both ingredients are reused, so no monitor-state or carry proof is rebuilt.
No actual196 entry or certificate occurrence is supplied.
-/
namespace P196.OriginalMotifSquareSafety

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifBaseSafety
open P196.OriginalMotifSquare
open P196.OriginalArithmeticGuard.CurrentBadComplement
  (noBadDFA noBadDFA_accepts)

set_option autoImplicit false
set_option Elab.async false

/-- Every positive power of the literal half motif has exactly the same
original bad-pattern status as the original square frame's base word. -/
theorem half_frame_finiteBad_iff (a : Frame) (B : List Nat)
    (hB : a.motif = B ++ B) (k : Nat) :
    FiniteBad ((halfFrame a B).word k) ↔ FiniteBad (a.word 0) := by
  have he : (halfFrame a B).word 1 = a.word 0 :=
    square_word_reparam a B 0 hB
  calc
    FiniteBad ((halfFrame a B).word k) ↔
        FiniteBad ((halfFrame a B).word 0) :=
      frame_finiteBad_iff_base (halfFrame a B) k
    _ ↔ FiniteBad ((halfFrame a B).word 1) :=
      (frame_finiteBad_iff_base (halfFrame a B) 1).symm
    _ ↔ FiniteBad (a.word 0) := by rw [he]

/-- The original six-state safety test transports to every half-frame
parameter. No extra noBad monitor-loop premise is needed. -/
theorem half_frame_accepts_iff (a : Frame) (B : List Nat)
    (hB : a.motif = B ++ B) (k : Nat) :
    noBadDFA.accepts ((halfFrame a B).word k) ↔
      noBadDFA.accepts (a.word 0) := by
  rw [noBadDFA_accepts, noBadDFA_accepts,
    half_frame_finiteBad_iff a B hB k]

#print axioms half_frame_finiteBad_iff
#print axioms half_frame_accepts_iff

end P196.OriginalMotifSquareSafety
