import P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenPositiveTimeControl

/-!
UNCOMPILED FULL INTENDED-TYPE AUDIT. No native acceptance is claimed.
Frozen source Git blob: eb958493f005e4b8eb2c26079edeceb8764310fe.
Source SHA256: bdde3301e329661710df3876112e0dbb3c003b76cbce338bc132460599c4b560; bytes: 15804.

Every trace definition is expanded. The single expected type retains
all11 canonical rows, the complete ordinary first-hit10 statement,
zero11/nonzero3/nonzero9, all whole paired words 和 inclusive recursive
carry arrays, all ten literal transitions, exact widths 和 growth bits,
the SAME positive-time P→49108→99017→011→future1000 history,
all physical correlated cuts 和 the actual final palindrome.
The finite factor identities are explicit nine-case equalities.
The final let RHS is parenthesized 和 terminated with a semicolon.
-/

namespace P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenPositiveTimeControlAudit

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenPositiveTimeControl.full_positive_time_control :
  let traceValue : Nat → Nat :=
    (fun t => ([699113999229992700700214000330,732114411237000000623213312326,1355327723563000001355327723563,5008604959094000005008604959094,9918199027099000009918199027099,19825408945298000019825408945298,109080389398189000109080389398189,1090974372479090001090974372479090,2000717107269991002000717107269991,4000344124439993004000344124439993,7999688338869997007999688338869997] : List Nat).getD t 0);
  let traceWidth : Nat → Nat :=
    (fun t => ([30,30,31,31,31,32,33,34,34,34,34] : List Nat).getD t 0);
  let traceDigits : Nat → Nat → Nat :=
    (fun t i => (([[0,3,3,0,0,0,4,1,2,0,0,7,0,0,7,2,9,9,9,2,2,9,9,9,3,1,1,9,9,6],
    [6,2,3,2,1,3,3,1,2,3,2,6,0,0,0,0,0,0,7,3,2,1,1,4,4,1,1,2,3,7],
    [3,6,5,3,2,7,7,2,3,5,5,3,1,0,0,0,0,0,3,6,5,3,2,7,7,2,3,5,5,3,1],
    [4,9,0,9,5,9,4,0,6,8,0,0,5,0,0,0,0,0,4,9,0,9,5,9,4,0,6,8,0,0,5],
    [9,9,0,7,2,0,9,9,1,8,1,9,9,0,0,0,0,0,9,9,0,7,2,0,9,9,1,8,1,9,9],
    [8,9,2,5,4,9,8,0,4,5,2,8,9,1,0,0,0,0,8,9,2,5,4,9,8,0,4,5,2,8,9,1],
    [9,8,1,8,9,3,9,8,3,0,8,0,9,0,1,0,0,0,9,8,1,8,9,3,9,8,3,0,8,0,9,0,1],
    [0,9,0,9,7,4,2,7,3,4,7,9,0,9,0,1,0,0,0,9,0,9,7,4,2,7,3,4,7,9,0,9,0,1],
    [1,9,9,9,6,2,7,0,1,7,1,7,0,0,0,2,0,0,1,9,9,9,6,2,7,0,1,7,1,7,0,0,0,2],
    [3,9,9,9,3,4,4,2,1,4,4,3,0,0,0,4,0,0,3,9,9,9,3,4,4,2,1,4,4,3,0,0,0,4],
    [7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7,0,0,7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7]] : List (List Nat)).getD t []).getD i 0);
  let tracePairs : Nat → Nat → Nat :=
    (fun t i => (([[6,12,12,1,1,3,13,10,11,2,2,16,9,9,9,9,9,9,16,2,2,11,10,13,3,1,1,12,12,6],
    [13,5,5,3,2,7,7,2,3,5,5,13,0,0,0,0,0,0,13,5,5,3,2,7,7,2,3,5,5,13],
    [4,9,10,8,5,9,14,9,5,8,10,9,4,0,0,0,0,0,4,9,10,8,5,9,14,9,5,8,10,9,4],
    [9,9,0,17,11,9,8,9,11,17,0,9,9,0,0,0,0,0,9,9,0,17,11,9,8,9,11,17,0,9,9],
    [18,18,1,15,3,9,18,9,3,15,1,18,18,0,0,0,0,0,18,18,1,15,3,9,18,9,3,15,1,18,18],
    [9,18,10,7,9,13,8,8,13,9,7,10,18,9,0,0,0,0,9,18,10,7,9,13,8,8,13,9,7,10,18,9],
    [10,8,10,8,17,3,12,16,12,3,17,8,10,8,10,0,0,0,10,8,10,8,17,3,12,16,12,3,17,8,10,8,10],
    [1,9,9,9,16,11,6,10,10,6,11,16,9,9,9,1,0,0,1,9,9,9,16,11,6,10,10,6,11,16,9,9,9,1],
    [3,9,9,9,13,3,14,1,1,14,3,13,9,9,9,3,0,0,3,9,9,9,13,3,14,1,1,14,3,13,9,9,9,3],
    [7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7,0,0,7,9,9,9,6,8,8,3,3,8,8,6,9,9,9,7],
    [14,18,18,18,12,16,16,6,6,16,16,12,18,18,18,14,0,0,14,18,18,18,12,16,16,6,6,16,16,12,18,18,18,14]] : List (List Nat)).getD t []).getD i 0);
  let traceCarries : Nat → Nat → Nat :=
    (fun t i => (([[0,0,1,1,0,0,0,1,1,1,0,0,1,1,1,1,1,1,1,1,0,0,1,1,1,0,0,0,1,1,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,1,0,0,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,1,1,0],
    [0,0,0,0,1,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,1,1,0,0,0],
    [0,1,1,0,1,0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,1,0,1,0,0,1,1,0,1,0,1,1],
    [0,0,1,1,0,0,1,0,0,1,1,0,1,1,1,0,0,0,0,0,1,1,0,0,1,0,0,1,1,0,1,1,1],
    [0,1,0,1,0,1,0,1,1,1,0,1,0,1,0,1,0,0,0,1,0,1,0,1,0,1,1,1,0,1,0,1,0,1],
    [0,0,0,0,0,1,1,0,1,1,0,1,1,1,1,1,0,0,0,0,0,0,0,1,1,0,1,1,0,1,1,1,1,1,0],
    [0,0,0,0,0,1,0,1,0,0,1,0,1,1,1,1,0,0,0,0,0,0,0,1,0,1,0,0,1,0,1,1,1,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1]] : List (List Nat)).getD t []).getD i 0);
  let traceClock : Nat → Nat :=
    (fun t => ([0,1,0,0,1,1,1,0,0,0] : List Nat).getD t 0);
  0 < 699113999229992700700214000330 ∧
    ((∀ t : Fin 11, orbit 699113999229992700700214000330 t.val = traceValue t.val) ∧
      (∀ t : Fin 11,
        Canonical (orbit 699113999229992700700214000330 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
    ((∀ t : Nat, t < 10 → ¬ Palindrome (orbit 699113999229992700700214000330 t)) ∧
      Palindrome (orbit 699113999229992700700214000330 10)) ∧
    (∀ t : Fin 11, orbit 699113999229992700700214000330 t.val % 11 = 0 ∧
      orbit 699113999229992700700214000330 t.val % 3 ≠ 0 ∧ orbit 699113999229992700700214000330 t.val % 9 ≠ 0) ∧
    ((∀ t : Fin 11, 0 < traceWidth t.val ∧ traceWidth t.val ≤ 34) ∧
      (∀ (t : Fin 11) (i : Fin 34), i.val < traceWidth t.val →
        columnSum (traceDigits t.val) (traceWidth t.val) i.val = tracePairs t.val i.val) ∧
      (∀ (t : Fin 11) (i : Fin 35), i.val ≤ traceWidth t.val →
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) i.val = traceCarries t.val i.val) ∧
      (∀ t : Fin 10,
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
        nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
      (∀ (t : Fin 10) (i : Fin 34), i.val < traceWidth (t.val + 1) →
        nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
          columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
      (step 699113999229992700700214000330 = 732114411237000000623213312326 ∧
       step 732114411237000000623213312326 = 1355327723563000001355327723563 ∧
       step 1355327723563000001355327723563 = 5008604959094000005008604959094 ∧
       step 5008604959094000005008604959094 = 9918199027099000009918199027099 ∧
       step 9918199027099000009918199027099 = 19825408945298000019825408945298 ∧
       step 19825408945298000019825408945298 = 109080389398189000109080389398189 ∧
       step 109080389398189000109080389398189 = 1090974372479090001090974372479090 ∧
       step 1090974372479090001090974372479090 = 2000717107269991002000717107269991 ∧
       step 2000717107269991002000717107269991 = 4000344124439993004000344124439993 ∧
       step 4000344124439993004000344124439993 = 7999688338869997007999688338869997)) ∧
    (∀ t : Fin 9, orbit 699113999229992700700214000330 (t.val + 2) =
      ([1355327723563,5008604959094,9918199027099,19825408945298,109080389398189,1090974372479090,2000717107269991,4000344124439993,7999688338869997] : List Nat).getD t.val 0 * 1000000000000000001) ∧
    (let h := columnSum (traceDigits 0) 30
    let p := columnSum (traceDigits 1) 30
    let a := columnSum (traceDigits 2) 31
    let s := columnSum (traceDigits 3) 31
    let r := columnSum (traceDigits 4) 31
    let u := columnSum (traceDigits 5) 32
    let q := columnSum (traceDigits 6) 33
    (List.range 30).map h = [6,12,12,1,1,3,13,10,11,2,2,16,9,9,9,9,9,9,16,2,2,11,10,13,3,1,1,12,12,6] ∧
      (List.range 30).map p = [13,5,5,3,2,7,7,2,3,5,5,13,0,0,0,0,0,0,13,5,5,3,2,7,7,2,3,5,5,13] ∧
      carry h 12 = 1 ∧
      carry h 15 = 1 ∧
      carry h 18 = 1 ∧
      carry h 30 = 0 ∧
      nextWidth h 30 = 30 ∧
      p 0 = 13 ∧
      p 1 = 5 ∧
      p 2 = 5 ∧
      p 3 = 3 ∧
      a 0 = 4 ∧
      a 1 = 9 ∧
      a 2 = 10 ∧
      a 3 = 8 ∧
      s 0 = 9 ∧
      s 1 = 9 ∧
      s 2 = 0 ∧
      s 3 = 17 ∧
      r 0 = 18 ∧
      r 1 = 18 ∧
      r 2 = 1 ∧
      r 3 = 15 ∧
      u 0 = 9 ∧
      u 1 = 18 ∧
      u 2 = 10 ∧
      u 3 = 7 ∧
      q 0 = 10 ∧
      q 1 = 8 ∧
      q 2 = 10 ∧
      q 3 = 8 ∧
      carry p 29 = 0 ∧
      carry p 28 = 0 ∧
      carry p 27 = 0 ∧
      carry p 30 = 1 ∧
      nextWidth p 30 = 31 ∧
      carry a 31 = 0 ∧
      nextWidth a 31 = 31 ∧
      carry s 29 = 0 ∧
      carry s 28 = 1 ∧
      carry s 27 = 1 ∧
      carry s 31 = 0 ∧
      nextWidth s 31 = 31 ∧
      carry r 28 = 1 ∧
      carry r 31 = 1 ∧
      nextWidth r 31 = 32 ∧
      carry u 29 = 0 ∧
      carry u 32 = 1 ∧
      nextWidth u 32 = 33 ∧
      carry q 33 = 1 ∧
      nextWidth q 33 = 34 ∧
      carry (nextColumns q 33) 34 = 0 ∧
      carry (nextColumns (nextColumns q 33) 34) 34 = 0 ∧
      carry (nextColumns (nextColumns (nextColumns q 33) 34) 34) 34 = 0) ∧
    (step (step (step (step (orbit 699113999229992700700214000330 6)))) = 7999688338869997007999688338869997 ∧
      Palindrome (step (step (step (step (orbit 699113999229992700700214000330 6)))))))
#print axioms P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenPositiveTimeControl.full_positive_time_control

end P196.Actual196NongrowthAdjacency.GrowingNineNineZeroSeventeenPositiveTimeControlAudit
