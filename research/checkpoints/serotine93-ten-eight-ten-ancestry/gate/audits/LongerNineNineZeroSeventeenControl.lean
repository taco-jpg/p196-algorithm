import P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControl

/-!
UNCOMPILED EXPANDED-TYPE AUDIT. No native acceptance is claimed.
Source Git blob: ebdd29cf5d2a765b6b63167d00f6214473171ba1.
Source SHA256: db13e088e59c98c2fa4c43a81214e65e26818ce1b1a7e8f7e4204dd15e1d8025.

Every local trace definition used by an expected type is expanded below.
The combined type retains one supplied seed, all eleven canonical rows,
the first palindrome at time10, all residues, every complete paired word,
all ten literal transitions, the three earlier nongrowing steps, exact
width joins, all correlated cuts, and the same Q future1000 palindrome.
The fixed finite domains cover every physical digit of every displayed
row. No original196 membership is assumed or concluded.
Both check openings and full axiom queries use the one-line gate form.
-/

namespace P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControlAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControl.exact_numeric_history :
  let traceValue : Nat → Nat := fun t =>
    ([1279996762000,1282673761721,2554347524542,5008604959094,9918199027099,19825408945298,109080389398189,1090974372479090,2000717107269991,4000344124439993,7999688338869997] : List Nat).getD t 0
  let traceWidth : Nat → Nat := fun t =>
    ([13,13,13,13,13,14,15,16,16,16,16] : List Nat).getD t 0
  let traceDigits : Nat → Nat → Nat := fun t i =>
    (([[0,0,0,2,6,7,6,9,9,9,7,2,1],
    [1,2,7,1,6,7,3,7,6,2,8,2,1],
    [2,4,5,4,2,5,7,4,3,4,5,5,2],
    [4,9,0,9,5,9,4,0,6,8,0,0,5],
    [9,9,0,7,2,0,9,9,1,8,1,9,9],
    [8,9,2,5,4,9,8,0,4,5,2,8,9,1],
    [9,8,1,8,9,3,9,8,3,0,8,0,9,0,1],
    [0,9,0,9,7,4,2,7,3,4,7,9,0,9,0,1],
    [1,9,9,9,6,2,7,0,1,7,1,7,0,0,0,2],
    [3,9,9,9,3,4,4,2,1,4,4,3,0,0,0,4],
    [7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7]] : List (List Nat)).getD t []).getD i 0
  (∀ t : Fin 11, orbit 1279996762000 t.val = traceValue t.val) ∧
      (∀ t : Fin 11,
        Canonical (orbit 1279996762000 t.val) (traceDigits t.val) (traceWidth t.val)))
#print axioms P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControl.exact_numeric_history

#check (P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControl.full_three_predecessor_control :
  let traceValue : Nat → Nat := fun t =>
    ([1279996762000,1282673761721,2554347524542,5008604959094,9918199027099,19825408945298,109080389398189,1090974372479090,2000717107269991,4000344124439993,7999688338869997] : List Nat).getD t 0
  let traceWidth : Nat → Nat := fun t =>
    ([13,13,13,13,13,14,15,16,16,16,16] : List Nat).getD t 0
  let traceDigits : Nat → Nat → Nat := fun t i =>
    (([[0,0,0,2,6,7,6,9,9,9,7,2,1],
    [1,2,7,1,6,7,3,7,6,2,8,2,1],
    [2,4,5,4,2,5,7,4,3,4,5,5,2],
    [4,9,0,9,5,9,4,0,6,8,0,0,5],
    [9,9,0,7,2,0,9,9,1,8,1,9,9],
    [8,9,2,5,4,9,8,0,4,5,2,8,9,1],
    [9,8,1,8,9,3,9,8,3,0,8,0,9,0,1],
    [0,9,0,9,7,4,2,7,3,4,7,9,0,9,0,1],
    [1,9,9,9,6,2,7,0,1,7,1,7,0,0,0,2],
    [3,9,9,9,3,4,4,2,1,4,4,3,0,0,0,4],
    [7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7]] : List (List Nat)).getD t []).getD i 0
  let tracePairs : Nat → Nat → Nat := fun t i =>
    (([[1,2,7,11,15,16,12,16,15,11,7,2,1],
    [2,4,15,3,12,14,6,14,12,3,15,4,2],
    [4,9,10,8,5,9,14,9,5,8,10,9,4],
    [9,9,0,17,11,9,8,9,11,17,0,9,9],
    [18,18,1,15,3,9,18,9,3,15,1,18,18],
    [9,18,10,7,9,13,8,8,13,9,7,10,18,9],
    [10,8,10,8,17,3,12,16,12,3,17,8,10,8,10],
    [1,9,9,9,16,11,6,10,10,6,11,16,9,9,9,1],
    [3,9,9,9,13,3,14,1,1,14,3,13,9,9,9,3],
    [7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7],
    [14,18,18,18,12,16,16,6,6,16,16,12,18,18,18,14]] : List (List Nat)).getD t []).getD i 0
  let traceClock : Nat → Nat := fun t =>
    ([0,0,0,0,1,1,1,0,0,0] : List Nat).getD t 0
  ((∀ t : Fin 11, orbit 1279996762000 t.val = traceValue t.val) ∧
      (∀ t : Fin 11,
        Canonical (orbit 1279996762000 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
    ((∀ t : Fin 10, ¬ Palindrome (orbit 1279996762000 t.val)) ∧
      Palindrome (orbit 1279996762000 10)) ∧
    (∀ t : Fin 11, orbit 1279996762000 t.val % 11 = 0 ∧
      orbit 1279996762000 t.val % 3 ≠ 0) ∧
    (let s := columnSum (traceDigits 3) 13
    let r := columnSum (traceDigits 4) 13
    let u := columnSum (traceDigits 5) 14
    let q := columnSum (traceDigits 6) 15
    Canonical (orbit 1279996762000 3) (traceDigits 3) 13 ∧
      Canonical (orbit 1279996762000 4) (traceDigits 4) 13 ∧
      Canonical (orbit 1279996762000 5) (traceDigits 5) 14 ∧
      Canonical (orbit 1279996762000 6) (traceDigits 6) 15 ∧
      ((∀ t : Fin 11, 0 < traceWidth t.val ∧ traceWidth t.val ≤ 16) ∧
       (∀ (t : Fin 11) (i : Fin 16), i.val < traceWidth t.val →
         columnSum (traceDigits t.val) (traceWidth t.val) i.val = tracePairs t.val i.val) ∧
       (∀ t : Fin 10,
         carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
         nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
       (∀ (t : Fin 10) (i : Fin 16), i.val < traceWidth (t.val + 1) →
         nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
           columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
       (∀ j : Fin 3,
         carry (columnSum (traceDigits j.val) 13) 13 = 0 ∧
         nextWidth (columnSum (traceDigits j.val) 13) 13 = 13) ∧
       (∀ i : Fin 13, s i.val = ([9,9,0,17,11,9,8,9,11,17,0,9,9] : List Nat).getD i.val 0) ∧
       (∀ i : Fin 13, r i.val = ([18,18,1,15,3,9,18,9,3,15,1,18,18] : List Nat).getD i.val 0) ∧
       (∀ i : Fin 14, u i.val = ([9,18,10,7,9,13,8,8,13,9,7,10,18,9] : List Nat).getD i.val 0) ∧
       (∀ i : Fin 15, q i.val = ([10,8,10,8,17,3,12,16,12,3,17,8,10,8,10] : List Nat).getD i.val 0) ∧
       s 0 = 9 ∧ s 1 = 9 ∧ s 2 = 0 ∧ s 3 = 17 ∧
       carry s 11 = 0 ∧ carry s 10 = 1 ∧ carry s 9 = 1 ∧
       carry s 13 = 0 ∧ nextWidth s 13 = 13 ∧
       r 0 = 18 ∧ r 1 = 18 ∧ r 2 = 1 ∧ r 3 = 15 ∧
       carry r 10 = 1 ∧ carry r 13 = 1 ∧ nextWidth r 13 = 14 ∧
       u 3 = 7 ∧ carry u 11 = 0 ∧ carry u 14 = 1 ∧ nextWidth u 14 = 15 ∧
       q 0 = 10 ∧ q 1 = 8 ∧ q 2 = 10 ∧ q 3 = 8 ∧
       carry q 15 = 1 ∧ nextWidth q 15 = 16 ∧
       carry (nextColumns q 15) 16 = 0 ∧
       carry (nextColumns (nextColumns q 15) 16) 16 = 0 ∧
       carry (nextColumns (nextColumns (nextColumns q 15) 16) 16) 16 = 0) ∧
      step (step (step (step (orbit 1279996762000 6)))) = 7999688338869997 ∧
      Palindrome (step (step (step (step (orbit 1279996762000 6)))))))
#print axioms P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControl.full_three_predecessor_control

end P196.Actual196NongrowthAdjacency.LongerNineNineZeroSeventeenControlAudit
