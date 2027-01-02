import P196.OriginalMotifScalarAliasTerminalExit

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLetters : ∀ r, r ∈ a.right →
      r = q ∨ r = (if q = 6 then 15 else 3))
    (c : Nat) (hCenter : a.center = some c) (hDifferent : c ≠ q),
    ∃ y : Nat,
      e.outRight = motifPower [18-q] a.right.length ∧
      PairPath e.port a.right (motifPower [18-q] a.right.length) e.finish ∧
      terminalExtra e.finish a.center = some y ∧ y ≠ 18-q ∧
      e.outRight ++ (terminalExtra e.finish a.center).toList =
        motifPower [18-q] a.right.length ++ [y] ∧
      b.center = none ∧
      e.finish.overflow = 1 ∧ e.finish.low ≤ 1 ∧ e.finish.high ≤ 1 ∧
      e.finish.delay =
        Int.ofNat ((if q = 6 then 6 else 3) - e.finish.low + e.finish.high) ∧
      Terminal e.finish a.center :=
  @P196.OriginalMotifScalarAliasTerminalExit.scalar_growth_alias_terminal_exit

#print axioms P196.OriginalMotifScalarAliasTerminalExit.scalar_growth_alias_terminal_exit
