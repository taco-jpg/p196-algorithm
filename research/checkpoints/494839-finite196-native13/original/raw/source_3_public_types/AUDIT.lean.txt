import P196.OriginalMotifSquareSafety
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifSquare
open P196.OriginalMotifSquareSafety
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)
set_option autoImplicit false
example (a : Frame) (B : List Nat) (hB : a.motif = B ++ B) (k : Nat) :
    FiniteBad ((halfFrame a B).word k) ↔ FiniteBad (a.word 0) :=
  half_frame_finiteBad_iff a B hB k
example (a : Frame) (B : List Nat) (hB : a.motif = B ++ B) (k : Nat) :
    noBadDFA.accepts ((halfFrame a B).word k) ↔
      noBadDFA.accepts (a.word 0) :=
  half_frame_accepts_iff a B hB k
#print axioms P196.OriginalMotifSquareSafety.half_frame_finiteBad_iff
#print axioms P196.OriginalMotifSquareSafety.half_frame_accepts_iff
