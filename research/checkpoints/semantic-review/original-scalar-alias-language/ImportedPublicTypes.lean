import P196.OriginalMotifScalarAliasLanguage

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower b.motif e.rightAdded ++ b.right)
    (hLetters : ∀ r, r ∈ a.right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (hCenter : a.center = none ∨ a.center = some q),
    centralDefect b = 0 :=
  @P196.OriginalMotifScalarAliasLanguage.scalar_alias_language_growth_zero

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hNonzero : centralDefect (f 0) ≠ 0)
    (j : Nat) (hj : j < p) (q : Nat)
    (hq : q = 6 ∨ q = 12) (hMotif : (f j).motif = [q])
    (hLetters : ∀ r, r ∈ (f j).right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (hCenter : (f j).center = none ∨ (f j).center = some q),
    (e j hj).overflow = 0 :=
  @P196.OriginalMotifScalarAliasLanguage.returned_scalar_alias_language_flat

#print axioms P196.OriginalMotifScalarAliasLanguage.scalar_alias_language_growth_zero
#print axioms P196.OriginalMotifScalarAliasLanguage.returned_scalar_alias_language_flat
