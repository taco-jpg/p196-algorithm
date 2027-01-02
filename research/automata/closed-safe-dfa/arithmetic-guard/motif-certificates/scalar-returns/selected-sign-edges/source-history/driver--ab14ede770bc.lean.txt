import P196.OriginalMotifScalarSelectedSignEdge
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false

example :
    ∃ (a b : Frame) (e : MotifEdge a b),
      a = (⟨[12,15,6], [6], [], none⟩ : Frame) ∧
      b = (⟨[3,9,12], [12], [], some 12⟩ : Frame) ∧
      e.overflow = 1 ∧ e.added = 0 ∧
      e.leftAdded = 0 ∧ e.rightAdded = 0 ∧ e.bridge = [] ∧
      e.outLeft = [3,9,12] ∧ e.outMotif = [12] ∧ e.outRight = [] ∧
      e.port = (⟨1,0,0,6,true⟩ : State) ∧ e.finish = e.port ∧
      ∀ k : Nat, Ready (a.word k) ∧ stepWord (a.word k) = b.word k :=
  P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_edge

example :
    V ((⟨[12,15,6], [6], [], none⟩ : Frame).word 0) = 135666762 ∧
    V ((⟨[3,9,12], [12], [], some 12⟩ : Frame).word 0) = 403333293 ∧
    Lychrel196.reverse10 135666762 = 267666531 ∧
    Lychrel196.step 135666762 = 403333293 ∧
    135666762 % 10^4 = 6762 ∧ 135666762 / 10^5 = 1356 ∧
    403333293 % 10^4 = 3293 ∧ 403333293 / 10^5 = 4033 ∧
    (9*1356+6)%11 = 0 ∧ (9*6762)%11 = (10^4*6)%11 ∧
    (9*4033+3)%11 = 0 ∧ (9*3293)%11 = (10^4*3)%11 ∧
    (9 : Int)*6762 - 6*10^4 = 858 ∧
    (9 : Int)*6531 - 6*10^4 = -1221 ∧
    (9 : Int)*3293 - 3*10^4 = -363 :=
  P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_values

#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_edge
#print axioms P196.OriginalMotifScalarSelectedSignEdge.selected_sign_original_values
