import P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl

/-!
UNCOMPILED EXPANDED-TYPE AUDIT. No native acceptance is claimed.
Source Git blob: eee29da4bd9f28e52a7a94e5643b75e3fdcf4761.
Source SHA256: ffb6b6c32a2b2d39b4b2c903833b4bc6a047876c1763790816eb9dc56eab5929.

Every local trace definition used by an expected type is expanded below.
All four types retain the same seed, canonical decimal rows, literal
successor transitions, complete profiles, carry cuts, first-hit claim,
and residue conditions from the candidate. No original196 membership
is assumed or concluded. Every finite computation belongs to the source.
-/

namespace P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControlAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.exact_numeric_history :
  let traceValue : Nat → Nat := fun t =>
      ([249097943600,255447734542,500885479094,991860067099,1982620135298,10907930398189,109097234369090,200060667159991,400012433219993,799924767429997] : List Nat).getD t 0
  let traceWidth : Nat → Nat := fun t =>
      ([12,12,12,12,13,14,15,15,15,15] : List Nat).getD t 0
  let traceDigits : Nat → Nat → Nat := fun t i =>
      (([[0,0,6,3,4,9,7,9,0,9,4,2],
      [2,4,5,4,3,7,7,4,4,5,5,2],
      [4,9,0,9,7,4,5,8,8,0,0,5],
      [9,9,0,7,6,0,0,6,8,1,9,9],
      [8,9,2,5,3,1,0,2,6,2,8,9,1],
      [9,8,1,8,9,3,0,3,9,7,0,9,0,1],
      [0,9,0,9,6,3,4,3,2,7,9,0,9,0,1],
      [1,9,9,9,5,1,7,6,6,0,6,0,0,0,2],
      [3,9,9,9,1,2,3,3,4,2,1,0,0,0,4],
      [7,9,9,9,2,4,7,6,7,4,2,9,9,9,7]] : List (List Nat)).getD t []).getD i 0
  (∀ t : Fin 10, orbit 249097943600 t.val = traceValue t.val) ∧
    (∀ t : Fin 10,
      Canonical (orbit 249097943600 t.val) (traceDigits t.val) (traceWidth t.val)))
#print axioms P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.exact_numeric_history

#check (P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.first_hit :
  (∀ t : Fin 9, ¬ Palindrome (orbit 249097943600 t.val)) ∧
    Palindrome (orbit 249097943600 9))
#print axioms P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.first_hit

#check (P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.same_history_fourth_branch :
  let traceWidth : Nat → Nat := fun t =>
      ([12,12,12,12,13,14,15,15,15,15] : List Nat).getD t 0
  let traceDigits : Nat → Nat → Nat := fun t i =>
      (([[0,0,6,3,4,9,7,9,0,9,4,2],
      [2,4,5,4,3,7,7,4,4,5,5,2],
      [4,9,0,9,7,4,5,8,8,0,0,5],
      [9,9,0,7,6,0,0,6,8,1,9,9],
      [8,9,2,5,3,1,0,2,6,2,8,9,1],
      [9,8,1,8,9,3,0,3,9,7,0,9,0,1],
      [0,9,0,9,6,3,4,3,2,7,9,0,9,0,1],
      [1,9,9,9,5,1,7,6,6,0,6,0,0,0,2],
      [3,9,9,9,1,2,3,3,4,2,1,0,0,0,4],
      [7,9,9,9,2,4,7,6,7,4,2,9,9,9,7]] : List (List Nat)).getD t []).getD i 0
  let traceClock : Nat → Nat := fun t =>
      ([0,0,0,1,1,1,0,0,0] : List Nat).getD t 0
  let s := columnSum (traceDigits 2) 12
  let r := columnSum (traceDigits 3) 12
  let u := columnSum (traceDigits 4) 13
  let q := columnSum (traceDigits 5) 14
  Canonical (orbit 249097943600 2) (traceDigits 2) 12 ∧
    Canonical (orbit 249097943600 3) (traceDigits 3) 12 ∧
    Canonical (orbit 249097943600 4) (traceDigits 4) 13 ∧
    Canonical (orbit 249097943600 5) (traceDigits 5) 14 ∧
    ((∀ t : Fin 9,
       carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
       nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
     (∀ (t : Fin 9) (i : Fin 15), i.val < traceWidth (t.val + 1) →
       nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
         columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
     (∀ i : Fin 12, s i.val = ([9,9,0,17,15,9,9,15,17,0,9,9] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 12, r i.val = ([18,18,1,15,12,0,0,12,15,1,18,18] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 13, u i.val = ([9,18,10,7,9,3,0,3,9,7,10,18,9] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 14, q i.val = ([10,8,10,8,16,12,3,3,12,16,8,10,8,10] : List Nat).getD i.val 0) ∧
     s 0 = 9 ∧ s 1 = 9 ∧ s 2 = 0 ∧ s 3 = 17 ∧
     carry s 10 = 0 ∧ carry s 9 = 1 ∧ carry s 8 = 1 ∧
     carry s 12 = 0 ∧ nextWidth s 12 = 12 ∧
     r 0 = 18 ∧ r 1 = 18 ∧ r 2 = 1 ∧ r 3 = 15 ∧
     carry r 9 = 1 ∧ carry r 12 = 1 ∧ nextWidth r 12 = 13 ∧
     u 3 = 7 ∧ carry u 10 = 0 ∧ carry u 13 = 1 ∧ nextWidth u 13 = 14 ∧
     q 0 = 10 ∧ q 1 = 8 ∧ q 2 = 10 ∧ q 3 = 8 ∧
     carry q 14 = 1 ∧ nextWidth q 14 = 15 ∧
     carry (nextColumns q 14) 15 = 0 ∧
     carry (nextColumns (nextColumns q 14) 15) 15 = 0 ∧
     carry (nextColumns (nextColumns (nextColumns q 14) 15) 15) 15 = 0) ∧
    step (step (step (step (orbit 249097943600 5)))) = 799924767429997 ∧
    Palindrome (step (step (step (step (orbit 249097943600 5))))))
#print axioms P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.same_history_fourth_branch

#check (P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.full_history_residue_control :
  let traceValue : Nat → Nat := fun t =>
      ([249097943600,255447734542,500885479094,991860067099,1982620135298,10907930398189,109097234369090,200060667159991,400012433219993,799924767429997] : List Nat).getD t 0
  let traceWidth : Nat → Nat := fun t =>
      ([12,12,12,12,13,14,15,15,15,15] : List Nat).getD t 0
  let traceDigits : Nat → Nat → Nat := fun t i =>
      (([[0,0,6,3,4,9,7,9,0,9,4,2],
      [2,4,5,4,3,7,7,4,4,5,5,2],
      [4,9,0,9,7,4,5,8,8,0,0,5],
      [9,9,0,7,6,0,0,6,8,1,9,9],
      [8,9,2,5,3,1,0,2,6,2,8,9,1],
      [9,8,1,8,9,3,0,3,9,7,0,9,0,1],
      [0,9,0,9,6,3,4,3,2,7,9,0,9,0,1],
      [1,9,9,9,5,1,7,6,6,0,6,0,0,0,2],
      [3,9,9,9,1,2,3,3,4,2,1,0,0,0,4],
      [7,9,9,9,2,4,7,6,7,4,2,9,9,9,7]] : List (List Nat)).getD t []).getD i 0
  let traceClock : Nat → Nat := fun t =>
      ([0,0,0,1,1,1,0,0,0] : List Nat).getD t 0
  ((∀ t : Fin 10, orbit 249097943600 t.val = traceValue t.val) ∧
    (∀ t : Fin 10,
      Canonical (orbit 249097943600 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
  ((∀ t : Fin 9, ¬ Palindrome (orbit 249097943600 t.val)) ∧
    Palindrome (orbit 249097943600 9)) ∧
  (∀ t : Fin 10, orbit 249097943600 t.val % 11 = 0 ∧ orbit 249097943600 t.val % 3 ≠ 0) ∧
  (let s := columnSum (traceDigits 2) 12
  let r := columnSum (traceDigits 3) 12
  let u := columnSum (traceDigits 4) 13
  let q := columnSum (traceDigits 5) 14
  Canonical (orbit 249097943600 2) (traceDigits 2) 12 ∧
    Canonical (orbit 249097943600 3) (traceDigits 3) 12 ∧
    Canonical (orbit 249097943600 4) (traceDigits 4) 13 ∧
    Canonical (orbit 249097943600 5) (traceDigits 5) 14 ∧
    ((∀ t : Fin 9,
       carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
       nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
     (∀ (t : Fin 9) (i : Fin 15), i.val < traceWidth (t.val + 1) →
       nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
         columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
     (∀ i : Fin 12, s i.val = ([9,9,0,17,15,9,9,15,17,0,9,9] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 12, r i.val = ([18,18,1,15,12,0,0,12,15,1,18,18] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 13, u i.val = ([9,18,10,7,9,3,0,3,9,7,10,18,9] : List Nat).getD i.val 0) ∧
     (∀ i : Fin 14, q i.val = ([10,8,10,8,16,12,3,3,12,16,8,10,8,10] : List Nat).getD i.val 0) ∧
     s 0 = 9 ∧ s 1 = 9 ∧ s 2 = 0 ∧ s 3 = 17 ∧
     carry s 10 = 0 ∧ carry s 9 = 1 ∧ carry s 8 = 1 ∧
     carry s 12 = 0 ∧ nextWidth s 12 = 12 ∧
     r 0 = 18 ∧ r 1 = 18 ∧ r 2 = 1 ∧ r 3 = 15 ∧
     carry r 9 = 1 ∧ carry r 12 = 1 ∧ nextWidth r 12 = 13 ∧
     u 3 = 7 ∧ carry u 10 = 0 ∧ carry u 13 = 1 ∧ nextWidth u 13 = 14 ∧
     q 0 = 10 ∧ q 1 = 8 ∧ q 2 = 10 ∧ q 3 = 8 ∧
     carry q 14 = 1 ∧ nextWidth q 14 = 15 ∧
     carry (nextColumns q 14) 15 = 0 ∧
     carry (nextColumns (nextColumns q 14) 15) 15 = 0 ∧
     carry (nextColumns (nextColumns (nextColumns q 14) 15) 15) 15 = 0) ∧
    step (step (step (step (orbit 249097943600 5)))) = 799924767429997 ∧
    Palindrome (step (step (step (step (orbit 249097943600 5)))))))
#print axioms P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControl.full_history_residue_control

end P196.Actual196NongrowthAdjacency.FullNineNineZeroSeventeenControlAudit
