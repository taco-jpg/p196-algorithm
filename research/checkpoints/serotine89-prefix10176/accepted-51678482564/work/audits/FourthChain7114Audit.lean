import P196.Prefix10176.FourthChain7114

/-!
SOURCE_ONLY_UNCOMPILED. Both expected propositions explicitly expand
FourthCorrelations. Every external binder is named-applied. The Q fourth
coefficient set remains an assumption, and each carry keeps its actual row.
-/

open DecimalDigits FoldedDecimal Lychrel196
open P196.Prefix10171.Branch1279Transport
open P196.Prefix10176.FourthChain7114

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hQ3 : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18) :
    carry C (W - 4) = 1 ∧
        carry E (W - 4) ≤ 1 ∧
        carry C 3 = 1 ∧ carry D 3 = 1 ∧ carry E 3 = 0 ∧
        carry F 3 = 1 ∧ carry Q 3 = 0 ∧
        carry C (W - 3) = 1 ∧ carry D (W - 3) = 1 ∧
        carry E (W - 2) = 1 ∧ carry E (W - 3) = 1 ∧
        carry F (W - 2) = 0 ∧
        ((C 3 = 16 ∧ D 3 = 14 ∧ E 3 = 9 ∧ F 3 = 9 ∧ Q 3 = 9 ∧
            carry D (W - 4) = 0 ∧ carry E (W - 4) = 1 ∧
            carry F (W - 3) = 0) ∨
          (C 3 = 17 ∧ D 3 = 16 ∧ E 3 = 13 ∧ F 3 = 3 ∧ Q 3 = 8 ∧
            carry D (W - 4) = 0 ∧ carry F (W - 3) = 1) ∨
          (C 3 = 17 ∧ D 3 = 16 ∧ E 3 = 14 ∧ F 3 = 4 ∧ Q 3 = 9 ∧
            carry D (W - 4) = 1 ∧ carry F (W - 3) = 0) ∨
          (C 3 = 18 ∧ D 3 = 18 ∧ E 3 = 18 ∧ F 3 = 8 ∧
            carry D (W - 4) = 1 ∧
            ((Q 3 = 17 ∧ carry F (W - 3) = 0) ∨
              (Q 3 = 18 ∧ carry F (W - 3) = 1)))) := by
  exact P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations
      (C := C) (D := D) (E := E) (F := F)
      (Q := Q) (W := W) (hW := hW) (haC := haC)
      (hCD := hCD) (hDE := hDE) (hEF := hEF) (hFQ := hFQ)
      (hzC := hzC) (hzD := hzD) (hgE := hgE) (hzF := hzF)
      (hCp := hCp) (hDp := hDp) (hEp := hEp) (hFp := hFp)
      (hQp := hQp) (hQ3 := hQ3)

#print axioms P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations

example
    (n t W : Nat) (dC dD dE dF dQ : Nat → Nat)
    (hW : 4 ≤ W)
    (hC : Canonical (orbit n t) dC W)
    (hD : Canonical (orbit n (t + 1)) dD W)
    (hE : Canonical (orbit n (t + 2)) dE W)
    (hF : Canonical (orbit n (t + 3)) dF (W + 1))
    (hQ : Canonical (orbit n (t + 4)) dQ (W + 1))
    (hzC : carry (columnSum dC W) W = 0)
    (hzD : carry (columnSum dD W) W = 0)
    (hgE : carry (columnSum dE W) W = 1)
    (hzF : carry (columnSum dF (W + 1)) (W + 1) = 0)
    (hCp : columnSum dC W 0 = 3 ∧ columnSum dC W 1 = 10 ∧ columnSum dC W 2 = 16)
    (hDp : columnSum dD W 0 = 7 ∧ columnSum dD W 1 = 1 ∧ columnSum dD W 2 = 14)
    (hEp : columnSum dE W 0 = 14 ∧ columnSum dE W 1 = 3 ∧ columnSum dE W 2 = 9)
    (hFp : columnSum dF (W + 1) 0 = 5 ∧ columnSum dF (W + 1) 1 = 8 ∧
      columnSum dF (W + 1) 2 = 13)
    (hQp : columnSum dQ (W + 1) 0 = 10 ∧ columnSum dQ (W + 1) 1 = 17 ∧
      columnSum dQ (W + 1) 2 = 6)
    (hQ3 : columnSum dQ (W + 1) 3 = 8 ∨ columnSum dQ (W + 1) 3 = 9 ∨
      columnSum dQ (W + 1) 3 = 17 ∨ columnSum dQ (W + 1) 3 = 18) :
    carry (columnSum dC W) (W - 4) = 1 ∧
        carry (columnSum dE W) (W - 4) ≤ 1 ∧
        carry (columnSum dC W) 3 = 1 ∧ carry (columnSum dD W) 3 = 1 ∧ carry (columnSum dE W) 3 = 0 ∧
        carry (columnSum dF (W + 1)) 3 = 1 ∧ carry (columnSum dQ (W + 1)) 3 = 0 ∧
        carry (columnSum dC W) (W - 3) = 1 ∧ carry (columnSum dD W) (W - 3) = 1 ∧
        carry (columnSum dE W) (W - 2) = 1 ∧ carry (columnSum dE W) (W - 3) = 1 ∧
        carry (columnSum dF (W + 1)) (W - 2) = 0 ∧
        (((columnSum dC W) 3 = 16 ∧ (columnSum dD W) 3 = 14 ∧ (columnSum dE W) 3 = 9 ∧ (columnSum dF (W + 1)) 3 = 9 ∧ (columnSum dQ (W + 1)) 3 = 9 ∧
            carry (columnSum dD W) (W - 4) = 0 ∧ carry (columnSum dE W) (W - 4) = 1 ∧
            carry (columnSum dF (W + 1)) (W - 3) = 0) ∨
          ((columnSum dC W) 3 = 17 ∧ (columnSum dD W) 3 = 16 ∧ (columnSum dE W) 3 = 13 ∧ (columnSum dF (W + 1)) 3 = 3 ∧ (columnSum dQ (W + 1)) 3 = 8 ∧
            carry (columnSum dD W) (W - 4) = 0 ∧ carry (columnSum dF (W + 1)) (W - 3) = 1) ∨
          ((columnSum dC W) 3 = 17 ∧ (columnSum dD W) 3 = 16 ∧ (columnSum dE W) 3 = 14 ∧ (columnSum dF (W + 1)) 3 = 4 ∧ (columnSum dQ (W + 1)) 3 = 9 ∧
            carry (columnSum dD W) (W - 4) = 1 ∧ carry (columnSum dF (W + 1)) (W - 3) = 0) ∨
          ((columnSum dC W) 3 = 18 ∧ (columnSum dD W) 3 = 18 ∧ (columnSum dE W) 3 = 18 ∧ (columnSum dF (W + 1)) 3 = 8 ∧
            carry (columnSum dD W) (W - 4) = 1 ∧
            (((columnSum dQ (W + 1)) 3 = 17 ∧ carry (columnSum dF (W + 1)) (W - 3) = 0) ∨
              ((columnSum dQ (W + 1)) 3 = 18 ∧ carry (columnSum dF (W + 1)) (W - 3) = 1)))) := by
  exact P196.Prefix10176.FourthChain7114.canonical_orbit_fourth_chain_correlations
      (n := n) (t := t) (W := W) (dC := dC)
      (dD := dD) (dE := dE) (dF := dF) (dQ := dQ)
      (hW := hW) (hC := hC) (hD := hD) (hE := hE)
      (hF := hF) (hQ := hQ) (hzC := hzC) (hzD := hzD)
      (hgE := hgE) (hzF := hzF) (hCp := hCp) (hDp := hDp)
      (hEp := hEp) (hFp := hFp) (hQp := hQp) (hQ3 := hQ3)

#print axioms P196.Prefix10176.FourthChain7114.canonical_orbit_fourth_chain_correlations

