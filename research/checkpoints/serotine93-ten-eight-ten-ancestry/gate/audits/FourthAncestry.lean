import P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry

/-!
UNCOMPILED REPAIR AUDIT. No repaired consumer verification is claimed.
Intended source blob: a8bbcbee4a1e829310859f85cf88edf8966e40eb.
Intended source SHA256:
4babd211550afc2a8737d36a392f262cd1d284d8e71e6dbc707c6a8ba20c6f1a.

The original source failed compilation in run51672304857,
job159727418079; permanent evidence
42b660839d4e47f919b02c3bab5d575607bc2154.
Unmodified compile-log blob: 34e1a5b872c0e6cdc16dfc3fc433dc1428959413.

Third ancestry is accepted at source commit
419233feaa71865bba9015d7a5f1092bc0f543af, receipt commit
8f043050f1f954b3d049b0363a12082e3cc6f07e.
FutureFourth2 is accepted at source commit
a86453c492f4e8a4296f7ecb67c7dfed56b6f82b, evidence commit
a0c1f5eb7f1549df788bd43f39f0e77178715e6b, run51669924100.
Its source SHA256 remains
218b315bcf1a4de9b864ac20a2401980401c79b0edaa25978e2573305a034d73.

All four expected types and the complete audit body below are unchanged.
Prefix premises remain expanded; the same canonical times, width joins,
correlated cuts, future1000 carries, and original palindrome premise are
retained. Every check opening and full axiom query remains on one line.
-/

namespace P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestryAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.fourth_three_step_ancestry :
    ∀ (s : Nat → Nat) (L : Nat) (_ha : Admissible L s),
      let r := nextColumns s L
      let M := nextWidth s L
      let u := nextColumns r M
      let N := nextWidth r M
      let q := nextColumns u N
      let W := nextWidth u N
      ∀ (_hg : carry u N = 1)
        (_hp : 3 ≤ W ∧ q 0 = 10 ∧ q 1 = 8 ∧ q 2 = 10)
        (_hfourth : q 3 = 8),
        M = L ∧ N = L + 1 ∧ nextWidth u N = L + 2 ∧
          carry s L = 0 ∧ carry r M = 1 ∧ carry u N = 1 ∧
          s 0 = 9 ∧ s 1 = 9 ∧ carry s (L - 2) = 0 ∧
          u 3 = 7 ∧ carry u (N - 3) = 0 ∧
          ((7 ≤ L ∧ r 2 = 1 ∧ s 2 = 0 ∧ carry s (L - 3) = 1 ∧
            ((s 3 = 13 ∧ carry s (L - 4) = 0 ∧
                r 3 = 6 ∧ carry r (M - 3) = 0) ∨
             (s 3 = 17 ∧ carry s (L - 4) = 1 ∧
                r 3 = 15 ∧ carry r (M - 3) = 1))) ∨
           (6 ≤ L ∧ r 2 = 10 ∧ s 2 = 5 ∧ carry s (L - 3) = 0 ∧
            ((s 3 = 3 ∧ carry s (L - 4) = 0 ∧
                r 3 = 6 ∧ carry r (M - 3) = 0) ∨
             (s 3 = 7 ∧ carry s (L - 4) = 1 ∧
                r 3 = 15 ∧ carry r (M - 3) = 1)))))

#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.fourth_three_step_ancestry

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.canonical_fourth_three_step_ancestry :
  ∀ (n : Nat) (d0 d1 d2 d3 : Nat → Nat) (L0 L1 L2 L3 : Nat)
    (_h0 : Canonical n d0 L0)
    (_h1 : Canonical (step n) d1 L1)
    (_h2 : Canonical (step (step n)) d2 L2)
    (_h3 : Canonical (step (step (step n))) d3 L3)
    (_hg : carry (columnSum d2 L2) L2 = 1)
    (_hp : 3 ≤ L3 ∧ columnSum d3 L3 0 = 10 ∧
      columnSum d3 L3 1 = 8 ∧ columnSum d3 L3 2 = 10)
    (_hfourth : columnSum d3 L3 3 = 8),
    let s := columnSum d0 L0
    let r := columnSum d1 L1
    let u := columnSum d2 L2
    L1 = L0 ∧ L2 = L0 + 1 ∧ L3 = L0 + 2 ∧
      carry s L0 = 0 ∧ carry r L1 = 1 ∧ carry u L2 = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L0 - 2) = 0 ∧
      u 3 = 7 ∧ carry u (L2 - 3) = 0 ∧
      ((7 ≤ L0 ∧ r 2 = 1 ∧ s 2 = 0 ∧ carry s (L0 - 3) = 1 ∧
        ((s 3 = 13 ∧ carry s (L0 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L1 - 3) = 0) ∨
         (s 3 = 17 ∧ carry s (L0 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L1 - 3) = 1))) ∨
       (6 ≤ L0 ∧ r 2 = 10 ∧ s 2 = 5 ∧ carry s (L0 - 3) = 0 ∧
        ((s 3 = 3 ∧ carry s (L0 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L1 - 3) = 0) ∨
         (s 3 = 7 ∧ carry s (L0 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L1 - 3) = 1)))))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.canonical_fourth_three_step_ancestry

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.numeric_after_four_fourth_three_step :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t)
    (d3 d2 d1 d : Nat → Nat) (L3 L2 L1 L : Nat)
    (_h3 : Canonical (orbit n (t - 3)) d3 L3)
    (_h2 : Canonical (orbit n (t - 2)) d2 L2)
    (_h1 : Canonical (orbit n (t - 1)) d1 L1)
    (_h : Canonical (orbit n t) d L)
    (_hp : 3 ≤ L ∧ columnSum d L 0 = 10 ∧
      columnSum d L 1 = 8 ∧ columnSum d L 2 = 10)
    (_hfourth : columnSum d L 3 = 8),
    let s := columnSum d3 L3
    let r := columnSum d2 L2
    let u := columnSum d1 L1
    L2 = L3 ∧ L1 = L3 + 1 ∧ L = L3 + 2 ∧
      carry s L3 = 0 ∧ carry r L2 = 1 ∧ carry u L1 = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L3 - 2) = 0 ∧
      u 3 = 7 ∧ carry u (L1 - 3) = 0 ∧
      ((7 ≤ L3 ∧ r 2 = 1 ∧ s 2 = 0 ∧ carry s (L3 - 3) = 1 ∧
        ((s 3 = 13 ∧ carry s (L3 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L2 - 3) = 0) ∨
         (s 3 = 17 ∧ carry s (L3 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L2 - 3) = 1))) ∨
       (6 ≤ L3 ∧ r 2 = 10 ∧ s 2 = 5 ∧ carry s (L3 - 3) = 0 ∧
        ((s 3 = 3 ∧ carry s (L3 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L2 - 3) = 0) ∨
         (s 3 = 7 ∧ carry s (L3 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L2 - 3) = 1)))))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.numeric_after_four_fourth_three_step

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.actual196_future1000_fourth_three_step :
  ∀ (t : Nat) (_ht : 4 ≤ t)
    (d3 d2 d1 d : Nat → Nat) (L3 L2 L1 L : Nat)
    (_h3 : Canonical (orbit 196 (t - 3)) d3 L3)
    (_h2 : Canonical (orbit 196 (t - 2)) d2 L2)
    (_h1 : Canonical (orbit 196 (t - 1)) d1 L1)
    (_h : Canonical (orbit 196 t) d L)
    (_hp : 3 ≤ L ∧ columnSum d L 0 = 10 ∧
      columnSum d L 1 = 8 ∧ columnSum d L 2 = 10)
    (_hg : carry (columnSum d L) L = 1)
    (_hf0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (_hf1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (_hf2 : carry (nextColumns (nextColumns
      (nextColumns (columnSum d L) L) (L + 1)) (L + 1)) (L + 1) = 0)
    (_hpal : Palindrome (step (step (step (step (orbit 196 t)))))),
    let s := columnSum d3 L3
    let r := columnSum d2 L2
    let u := columnSum d1 L1
    8 ≤ L ∧ nextColumns (columnSum d L) L 3 = 9 ∧
      columnSum d L 3 = 8 ∧
      L2 = L3 ∧ L1 = L3 + 1 ∧ L = L3 + 2 ∧
      carry s L3 = 0 ∧ carry r L2 = 1 ∧ carry u L1 = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L3 - 2) = 0 ∧
      u 3 = 7 ∧ carry u (L1 - 3) = 0 ∧
      ((7 ≤ L3 ∧ r 2 = 1 ∧ s 2 = 0 ∧ carry s (L3 - 3) = 1 ∧
        ((s 3 = 13 ∧ carry s (L3 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L2 - 3) = 0) ∨
         (s 3 = 17 ∧ carry s (L3 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L2 - 3) = 1))) ∨
       (6 ≤ L3 ∧ r 2 = 10 ∧ s 2 = 5 ∧ carry s (L3 - 3) = 0 ∧
        ((s 3 = 3 ∧ carry s (L3 - 4) = 0 ∧
            r 3 = 6 ∧ carry r (L2 - 3) = 0) ∨
         (s 3 = 7 ∧ carry s (L3 - 4) = 1 ∧
            r 3 = 15 ∧ carry r (L2 - 3) = 1)))))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestry.actual196_future1000_fourth_three_step

end P196.Actual196NongrowthAdjacency.TenEightTenFourthAncestryAudit
