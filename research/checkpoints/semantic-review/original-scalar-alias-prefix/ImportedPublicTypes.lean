import P196.OriginalMotifScalarAliasPrefix

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (P R : List Nat) (hRight : a.right = P ++ R)
    (hLetters : ∀ r, r ∈ P →
      r = q ∨ r = (if q = 6 then 15 else 3)),
    ∃ u : State, ∃ Y : List Nat,
      e.outRight = motifPower [18-q] P.length ++ Y ∧
      PairPath e.port P (motifPower [18-q] P.length) u ∧
      PairPath u R Y e.finish ∧
      u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high) :=
  @P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_prefix

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (P : List Nat) (r : Nat) (R : List Nat)
    (hRight : a.right = P ++ (r :: R))
    (hLetters : ∀ z, z ∈ P →
      z = q ∨ z = (if q = 6 then 15 else 3))
    (hNotScalar : r ≠ q)
    (hNotAlias : r ≠ (if q = 6 then 15 else 3)),
    ∃ u v : State, ∃ Y : List Nat,
      e.outRight = motifPower [18-q] P.length ++
        (emit u r v.high :: Y) ∧
      PairPath e.port P (motifPower [18-q] P.length) u ∧
      Transition u r v ∧ PairPath v R Y e.finish ∧
      emit u r v.high ≠ 18-q ∧
      u.overflow = 1 ∧ u.low ≤ 1 ∧ u.high ≤ 1 ∧
      u.delay = Int.ofNat ((if q = 6 then 6 else 3) - u.low + u.high) :=
  @P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_first_exit

#print axioms P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_prefix
#print axioms P196.OriginalMotifScalarAliasPrefix.scalar_growth_alias_first_exit
