import P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControl

/-!
CORRECTED EXPANDED-TYPE AUDIT. Native intended-type acceptance remains pending.
Source Git blob: 6311b2dad99983bfd7e2382a680f7a92889a2f6f.
Source SHA256: d483bc6a8e7215cc215c7954d561094ef1e2a9deceae85fb8562b4e07eb2da07.
Construction attribution: root researcher93.

All local trace definitions and all imported trace literals used by the
expected types are expanded here. The first two rows are the new supplied
construction; later rows use the explicit index shift from new time 2 to
Longer time 3. The complete expected type retains the actual growing edge,
all ten canonical rows, all nine complete physical transitions, the full
clock 100111000, every residue, first palindrome at time 9, every S/R/U/Q
word and reflected cut, and the same Q future1000 palindrome.
There is no original 196 orbit-membership premise or conclusion.
The source passed strict compilation and same-object official replay in
run51681322925. This corrected audit remains pending native verification.
-/

namespace P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControlAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControl.exact_numeric_history :
  let priorTraceValue : Nat → Nat := fun t =>
    ([1279996762000,1282673761721,2554347524542,5008604959094,9918199027099,19825408945298,109080389398189,1090974372479090,2000717107269991,4000344124439993,7999688338869997] : List Nat).getD t 0
  let priorTraceWidth : Nat → Nat := fun t =>
    ([13,13,13,13,13,14,15,16,16,16,16] : List Nat).getD t 0
  let priorTraceDigits : Nat → Nat → Nat := fun t i =>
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
  let traceValue : Nat → Nat := fun t =>
    match t with
      | 0 => 555327000008
      | 1 => 1355327723563
      | k + 2 => priorTraceValue (k + 3)
  let traceWidth : Nat → Nat := fun t =>
    match t with
      | 0 => 12
      | 1 => 13
      | k + 2 => priorTraceWidth (k + 3)
  let traceDigits : Nat → Nat → Nat := (fun t i =>
    match t with
      | 0 => ([8,0,0,0,0,0,7,2,3,5,5,5] : List Nat).getD i 0
      | 1 => ([3,6,5,3,2,7,7,2,3,5,5,3,1] : List Nat).getD i 0
      | k + 2 => priorTraceDigits (k + 3) i);
    (∀ t : Fin 10, orbit 555327000008 t.val = traceValue t.val) ∧
      (∀ t : Fin 10,
        Canonical (orbit 555327000008 t.val) (traceDigits t.val) (traceWidth t.val)))
#print axioms P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControl.exact_numeric_history

#check (P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControl.full_growing_predecessor_control :
  let priorTraceValue : Nat → Nat := fun t =>
    ([1279996762000,1282673761721,2554347524542,5008604959094,9918199027099,19825408945298,109080389398189,1090974372479090,2000717107269991,4000344124439993,7999688338869997] : List Nat).getD t 0
  let priorTraceWidth : Nat → Nat := fun t =>
    ([13,13,13,13,13,14,15,16,16,16,16] : List Nat).getD t 0
  let priorTraceDigits : Nat → Nat → Nat := fun t i =>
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
  let priorTracePairs : Nat → Nat → Nat := fun t i =>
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
  let priorTraceClock : Nat → Nat := fun t =>
    ([0,0,0,0,1,1,1,0,0,0] : List Nat).getD t 0
  let traceValue : Nat → Nat := fun t =>
    match t with
      | 0 => 555327000008
      | 1 => 1355327723563
      | k + 2 => priorTraceValue (k + 3)
  let traceWidth : Nat → Nat := fun t =>
    match t with
      | 0 => 12
      | 1 => 13
      | k + 2 => priorTraceWidth (k + 3)
  let traceDigits : Nat → Nat → Nat := fun t i =>
    match t with
      | 0 => ([8,0,0,0,0,0,7,2,3,5,5,5] : List Nat).getD i 0
      | 1 => ([3,6,5,3,2,7,7,2,3,5,5,3,1] : List Nat).getD i 0
      | k + 2 => priorTraceDigits (k + 3) i
  let tracePairs : Nat → Nat → Nat := fun t i =>
    match t with
      | 0 => ([13,5,5,3,2,7,7,2,3,5,5,13] : List Nat).getD i 0
      | 1 => ([4,9,10,8,5,9,14,9,5,8,10,9,4] : List Nat).getD i 0
      | k + 2 => priorTracePairs (k + 3) i
  let traceClock : Nat → Nat := (fun t =>
    match t with
      | 0 => 1
      | 1 => 0
      | k + 2 => priorTraceClock (k + 3));
    ((∀ t : Fin 10, orbit 555327000008 t.val = traceValue t.val) ∧
      (∀ t : Fin 10,
        Canonical (orbit 555327000008 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
    ((∀ t : Fin 9, ¬ Palindrome (orbit 555327000008 t.val)) ∧
      Palindrome (orbit 555327000008 9)) ∧
    (∀ t : Fin 10, orbit 555327000008 t.val % 11 = 0 ∧
      orbit 555327000008 t.val % 3 ≠ 0) ∧
    (let p := columnSum (traceDigits 0) 12
    let v := columnSum (traceDigits 1) 13
    let s := columnSum (traceDigits 2) 13
    let r := columnSum (traceDigits 3) 13
    let u := columnSum (traceDigits 4) 14
    let q := columnSum (traceDigits 5) 15
    Canonical (orbit 555327000008 0) (traceDigits 0) 12 ∧
      Canonical (orbit 555327000008 1) (traceDigits 1) 13 ∧
      Canonical (orbit 555327000008 2) (traceDigits 2) 13 ∧
      Canonical (orbit 555327000008 3) (traceDigits 3) 13 ∧
      Canonical (orbit 555327000008 4) (traceDigits 4) 14 ∧
      Canonical (orbit 555327000008 5) (traceDigits 5) 15 ∧
      ((∀ t : Fin 10, 0 < traceWidth t.val ∧ traceWidth t.val ≤ 16) ∧
       (∀ (t : Fin 10) (i : Fin 16), i.val < traceWidth t.val →
         columnSum (traceDigits t.val) (traceWidth t.val) i.val = tracePairs t.val i.val) ∧
       (∀ t : Fin 9,
         carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
         nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
       (∀ (t : Fin 9) (i : Fin 16), i.val < traceWidth (t.val + 1) →
         nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
           columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val)) ∧
      ((∀ i : Fin 12, p i.val = ([13,5,5,3,2,7,7,2,3,5,5,13] : List Nat).getD i.val 0) ∧
       (∀ i : Fin 13, v i.val = ([4,9,10,8,5,9,14,9,5,8,10,9,4] : List Nat).getD i.val 0) ∧
       p 0 = 13 ∧ p 1 = 5 ∧ p 2 = 5 ∧ p 3 = 3 ∧
       carry p 12 = 1 ∧ nextWidth p 12 = 13 ∧
       carry p 11 = 0 ∧ carry p 10 = 0 ∧ carry p 9 = 0 ∧ carry p 8 = 0 ∧
       v 0 = 4 ∧ v 1 = 9 ∧ v 2 = 10 ∧ v 3 = 8 ∧
       carry v 13 = 0 ∧ nextWidth v 13 = 13 ∧
       carry v 11 = 1 ∧ carry v 10 = 0 ∧ carry v 9 = 0) ∧
      ((∀ i : Fin 13, s i.val = ([9,9,0,17,11,9,8,9,11,17,0,9,9] : List Nat).getD i.val 0) ∧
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
      step (step (step (step (orbit 555327000008 5)))) = 7999688338869997 ∧
      Palindrome (step (step (step (step (orbit 555327000008 5)))))))
#print axioms P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControl.full_growing_predecessor_control

end P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenControlAudit
