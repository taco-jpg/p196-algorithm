import P196.Direct196Nongrowth.Q1127NineRunResidue

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example (k n : Nat) (d : Nat → Nat)
    (hd : Canonical n d (2*k+9))
    (hprefix :
      [columnSum d (2*k+9) 0, columnSum d (2*k+9) 1,
       columnSum d (2*k+9) 2]=[11,2,7])
    (hnines : ∀ i : Nat, 3≤i → i<k+4 → columnSum d (2*k+9) i=9)
    (hcenter : columnSum d (2*k+9) (k+4)=10) :
    n%11 = if k%2=0 then 1 else 0 :=
  P196.Direct196Nongrowth.Q1127NineRunResidue.canonical_mod_eleven
    k n d hd hprefix hnines hcenter

#print axioms P196.Direct196Nongrowth.Q1127NineRunResidue.canonical_mod_eleven
