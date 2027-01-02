import P196.OriginalMotifScalarNonresetAnchor

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12)
    (hm : a.motif = [q]) (hGrowth : e.overflow = 1)
    (R : List Nat) (hR : a.right = q :: R)
    (u : State) (Y : List Nat)
    (hPre : PairPath e.port [q] [18-q] u)
    (hTail : PairPath u R Y e.finish)
    (hNonreset : u.high ≠ e.port.high),
    frontStock q a.right = 1 ∧
      ((q = 6 ∧ u = (⟨1, 0, 1, 7, true⟩ : State) ∧
        0 < centralDefect a ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ 9 ≤ r ∧ r ≤ 18) ∨
         ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ 10 ≤ c ∧ c ≤ 18)) ∨
       (q = 12 ∧ u = (⟨1, 1, 0, 2, true⟩ : State) ∧
        centralDefect a < 0 ∧
        ((∃ r : Nat, ∃ rs : List Nat, ∃ v : State,
          R = r :: rs ∧ Transition u r v ∧ r ≤ 9) ∨
         ∃ c : Nat, R = [] ∧ a.center = some c ∧
          c % 2 = 0 ∧ c ≤ 8))) :=
  @P196.OriginalMotifScalarNonresetAnchor.scalar_single_stock_nonreset_anchor

#print axioms P196.OriginalMotifScalarNonresetAnchor.scalar_single_stock_nonreset_anchor
