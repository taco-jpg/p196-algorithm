import P196.Actual196NongrowthAdjacency.GrowingThirteenSmallWidthControls

/- UNCOMPILED expanded imported-type audit of the two research endpoints. -/
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option maxRecDepth 100000

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenSmallWidthControls.WidthTen.full_control :
  let traceValue : Nat → Nat := (fun t => ([629905900,639415826,1267930762,3938328383,7776566776,14553223553,50085459094,99180917099,198252825298,1090781078189,10909482949090,20004411439991,39997822879993,79995645759986] : List Nat).getD t 0);
  let traceWidth : Nat → Nat := (fun t => ([9,9,10,10,10,11,11,11,12,13,14,14,14,14] : List Nat).getD t 0);
  let traceDigits : Nat → Nat → Nat := (fun t i => (([[0,0,9,5,0,9,9,2,6],
    [6,2,8,5,1,4,9,3,6],
    [2,6,7,0,3,9,7,6,2,1],
    [3,8,3,8,2,3,8,3,9,3],
    [6,7,7,6,6,5,6,7,7,7],
    [3,5,5,3,2,2,3,5,5,4,1],
    [4,9,0,9,5,4,5,8,0,0,5],
    [9,9,0,7,1,9,0,8,1,9,9],
    [8,9,2,5,2,8,2,5,2,8,9,1],
    [9,8,1,8,7,0,1,8,7,0,9,0,1],
    [0,9,0,9,4,9,2,8,4,9,0,9,0,1],
    [1,9,9,9,3,4,1,1,4,4,0,0,0,2],
    [3,9,9,9,7,8,2,2,8,7,9,9,9,3],
    [6,8,9,9,5,7,5,4,6,5,9,9,9,7]] : List (List Nat)).getD t []).getD i 0);
  let tracePairs : Nat → Nat → Nat := (fun t i => (([[6,2,18,14,0,14,18,2,6],
    [12,5,17,9,2,9,17,5,12],
    [3,8,13,7,12,12,7,13,8,3],
    [6,17,6,16,5,5,16,6,17,6],
    [13,14,14,12,11,11,12,14,14,13],
    [4,9,10,8,5,4,5,8,10,9,4],
    [9,9,0,17,10,8,10,17,0,9,9],
    [18,18,1,15,1,18,1,15,1,18,18],
    [9,18,10,7,7,10,10,7,7,10,18,9],
    [10,8,10,8,14,8,2,8,14,8,10,8,10],
    [1,9,9,9,13,13,10,10,13,13,9,9,9,1],
    [3,9,9,9,7,8,2,2,8,7,9,9,9,3],
    [6,18,18,18,14,16,4,4,16,14,18,18,18,6],
    [13,17,18,18,10,13,9,9,13,10,18,18,17,13]] : List (List Nat)).getD t []).getD i 0);
  let traceCarries : Nat → Nat → Nat := (fun t i => (([[0,0,0,1,1,0,1,1,0,0],
    [0,1,0,1,1,0,0,1,0,1],
    [0,0,0,1,0,1,1,0,1,0,0],
    [0,0,1,0,1,0,0,1,0,1,0],
    [0,1,1,1,1,1,1,1,1,1,1],
    [0,0,0,1,0,0,0,0,0,1,1,0],
    [0,0,0,0,1,1,0,1,1,0,0,0],
    [0,1,1,0,1,0,1,0,1,0,1,1],
    [0,0,1,1,0,0,1,1,0,0,1,1,1],
    [0,1,0,1,0,1,0,0,0,1,0,1,0,1],
    [0,0,0,0,0,1,1,1,1,1,1,1,1,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,1,1,1,1,0,0,1,1,1,1,1,0],
    [0,1,1,1,1,1,1,1,1,1,1,1,1,1,1]] : List (List Nat)).getD t []).getD i 0);
  let traceClock : Nat → Nat := (fun t => ([0,1,0,0,1,0,0,1,1,1,0,0,0] : List Nat).getD t 0);
  0 < 629905900 ∧
    ((∀ t : Fin 14, orbit 629905900 t.val = traceValue t.val) ∧
      (∀ t : Fin 14, Canonical (orbit 629905900 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
    ((∀ t : Nat, t < 12 → ¬ Palindrome (orbit 629905900 t)) ∧
      Palindrome (orbit 629905900 12) ∧ ¬ Palindrome (orbit 629905900 13)) ∧
    (∀ t : Fin 14, orbit 629905900 t.val % 3 ≠ 0 ∧
      orbit 629905900 t.val % 9 ≠ 0 ∧
      orbit 629905900 t.val % 11 = ([8,5,10,0,0,0,0,0,0,0,0,0,0,0] : List Nat).getD t.val 0) ∧
    ((∀ t : Fin 14, 0 < traceWidth t.val ∧ traceWidth t.val ≤ 14) ∧
      (∀ (t : Fin 14) (i : Fin 14), i.val < traceWidth t.val →
        columnSum (traceDigits t.val) (traceWidth t.val) i.val = tracePairs t.val i.val) ∧
      (∀ (t : Fin 14) (i : Fin 15), i.val ≤ traceWidth t.val →
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) i.val = traceCarries t.val i.val) ∧
      (∀ t : Fin 13,
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
        nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
      (∀ (t : Fin 13) (i : Fin 14), i.val < traceWidth (t.val + 1) →
        nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
          columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
      (step 629905900 = 639415826 ∧
       step 639415826 = 1267930762 ∧
       step 1267930762 = 3938328383 ∧
       step 3938328383 = 7776566776 ∧
       step 7776566776 = 14553223553 ∧
       step 14553223553 = 50085459094 ∧
       step 50085459094 = 99180917099 ∧
       step 99180917099 = 198252825298 ∧
       step 198252825298 = 1090781078189 ∧
       step 1090781078189 = 10909482949090 ∧
       step 10909482949090 = 20004411439991 ∧
       step 20004411439991 = 39997822879993 ∧
       step 39997822879993 = 79995645759986)) ∧
    (let f := columnSum (traceDigits 1) 9
    let g := columnSum (traceDigits 2) 10
    let h := columnSum (traceDigits 3) 10
    let p := columnSum (traceDigits 4) 10
    let r := columnSum (traceDigits 5) 11
    let s := columnSum (traceDigits 6) 11
    let v := columnSum (traceDigits 7) 11
    let u := columnSum (traceDigits 8) 12
    let q := columnSum (traceDigits 9) 13
    (List.range 9).map f = [12,5,17,9,2,9,17,5,12] ∧
      (List.range 10).map g = [3,8,13,7,12,12,7,13,8,3] ∧
      (List.range 10).map h = [6,17,6,16,5,5,16,6,17,6] ∧
      (List.range 10).map p = [13,14,14,12,11,11,12,14,14,13] ∧
      traceWidth 4 = 10 ∧
      p 0 = 13 ∧
      p 1 = 14 ∧
      p 2 = 14 ∧
      p 3 = 12 ∧
      r 0 = 4 ∧
      r 1 = 9 ∧
      r 2 = 10 ∧
      r 3 = 8 ∧
      s 0 = 9 ∧
      s 1 = 9 ∧
      s 2 = 0 ∧
      s 3 = 17 ∧
      v 0 = 18 ∧
      v 1 = 18 ∧
      v 2 = 1 ∧
      v 3 = 15 ∧
      u 0 = 9 ∧
      u 1 = 18 ∧
      u 2 = 10 ∧
      u 3 = 7 ∧
      q 0 = 10 ∧
      q 1 = 8 ∧
      q 2 = 10 ∧
      q 3 = 8 ∧
      carry f 9 = 1 ∧
      nextWidth f 9 = 10 ∧
      carry g 10 = 0 ∧
      nextWidth g 10 = 10 ∧
      carry h 10 = 0 ∧
      nextWidth h 10 = 10 ∧
      carry p 10 = 1 ∧
      nextWidth p 10 = 11 ∧
      carry r 11 = 0 ∧
      nextWidth r 11 = 11 ∧
      carry s 11 = 0 ∧
      nextWidth s 11 = 11 ∧
      carry v 11 = 1 ∧
      nextWidth v 11 = 12 ∧
      carry u 12 = 1 ∧
      nextWidth u 12 = 13 ∧
      carry q 13 = 1 ∧
      nextWidth q 13 = 14 ∧
      carry g 1 = 0 ∧
      carry g 2 = 0 ∧
      carry g 3 = 1 ∧
      carry g 4 = 0 ∧
      carry g 9 = 0 ∧
      carry g 8 = 1 ∧
      carry g 7 = 0 ∧
      carry g 6 = 1 ∧
      carry h 1 = 0 ∧
      carry h 2 = 1 ∧
      carry h 3 = 0 ∧
      carry h 4 = 1 ∧
      carry h 9 = 1 ∧
      carry h 8 = 0 ∧
      carry h 7 = 1 ∧
      carry h 6 = 0 ∧
      carry p 9 = 1 ∧
      carry p 8 = 1 ∧
      carry p 7 = 1 ∧
      carry r 9 = 1 ∧
      carry r 8 = 0 ∧
      carry r 7 = 0 ∧
      carry s 9 = 0 ∧
      carry s 8 = 1 ∧
      carry s 7 = 1 ∧
      carry (nextColumns q 13) 14 = 0 ∧
      carry (nextColumns (nextColumns q 13) 14) 14 = 0 ∧
      carry (nextColumns (nextColumns (nextColumns q 13) 14) 14) 14 = 0) ∧
    (step (step (step (step (orbit 629905900 9)))) = 79995645759986 ∧
      ¬ Palindrome (step (step (step (step (orbit 629905900 9)))))))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenSmallWidthControls.WidthTen.full_control

#check (P196.Actual196NongrowthAdjacency.GrowingThirteenSmallWidthControls.WidthEleven.full_control :
  let traceValue : Nat → Nat := (fun t => ([6199200700,6269230616,12429560242,36636152663,73261316326,135622632563,500858859094,991817717099,1982535435298,10907880788189,109096589659090,200053575349991,399997150699993,799993202499986] : List Nat).getD t 0);
  let traceWidth : Nat → Nat := (fun t => ([10,10,11,11,11,12,12,12,13,14,15,15,15,15] : List Nat).getD t 0);
  let traceDigits : Nat → Nat → Nat := (fun t i => (([[0,0,7,0,0,2,9,9,1,6],
    [6,1,6,0,3,2,9,6,2,6],
    [2,4,2,0,6,5,9,2,4,2,1],
    [3,6,6,2,5,1,6,3,6,6,3],
    [6,2,3,6,1,3,1,6,2,3,7],
    [3,6,5,2,3,6,2,2,6,5,3,1],
    [4,9,0,9,5,8,8,5,8,0,0,5],
    [9,9,0,7,1,7,7,1,8,1,9,9],
    [8,9,2,5,3,4,5,3,5,2,8,9,1],
    [9,8,1,8,8,7,0,8,8,7,0,9,0,1],
    [0,9,0,9,5,6,9,8,5,6,9,0,9,0,1],
    [1,9,9,9,4,3,5,7,5,3,5,0,0,0,2],
    [3,9,9,9,9,6,0,5,1,7,9,9,9,9,3],
    [6,8,9,9,9,4,2,0,2,3,9,9,9,9,7]] : List (List Nat)).getD t []).getD i 0);
  let tracePairs : Nat → Nat → Nat := (fun t i => (([[6,1,16,9,2,2,9,16,1,6],
    [12,3,12,9,5,5,9,12,3,12],
    [3,6,6,2,15,10,15,2,6,6,3],
    [6,12,12,5,11,2,11,5,12,12,6],
    [13,5,5,12,2,6,2,12,5,5,13],
    [4,9,10,8,5,8,8,5,8,10,9,4],
    [9,9,0,17,10,16,16,10,17,0,9,9],
    [18,18,1,15,2,14,14,2,15,1,18,18],
    [9,18,10,7,8,7,10,7,8,7,10,18,9],
    [10,8,10,8,15,15,8,8,15,15,8,10,8,10],
    [1,9,9,9,14,12,14,16,14,12,14,9,9,9,1],
    [3,9,9,9,9,6,10,14,10,6,9,9,9,9,3],
    [6,18,18,18,18,13,1,10,1,13,18,18,18,18,6],
    [13,17,18,18,18,7,4,0,4,7,18,18,18,17,13]] : List (List Nat)).getD t []).getD i 0);
  let traceCarries : Nat → Nat → Nat := (fun t i => (([[0,0,0,1,1,0,0,0,1,0,0],
    [0,1,0,1,1,0,0,0,1,0,1],
    [0,0,0,0,0,1,1,1,0,0,0,0],
    [0,0,1,1,0,1,0,1,0,1,1,0],
    [0,1,0,0,1,0,0,0,1,0,0,1],
    [0,0,0,1,0,0,0,0,0,0,1,1,0],
    [0,0,0,0,1,1,1,1,1,1,0,0,0],
    [0,1,1,0,1,0,1,1,0,1,0,1,1],
    [0,0,1,1,0,0,0,1,0,0,0,1,1,1],
    [0,1,0,1,0,1,1,0,0,1,1,0,1,0,1],
    [0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,0],
    [0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0],
    [0,0,1,1,1,1,1,0,1,0,1,1,1,1,1,0],
    [0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1]] : List (List Nat)).getD t []).getD i 0);
  let traceClock : Nat → Nat := (fun t => ([0,1,0,0,1,0,0,1,1,1,0,0,0] : List Nat).getD t 0);
  0 < 6199200700 ∧
    ((∀ t : Fin 14, orbit 6199200700 t.val = traceValue t.val) ∧
      (∀ t : Fin 14, Canonical (orbit 6199200700 t.val) (traceDigits t.val) (traceWidth t.val))) ∧
    (∀ t : Nat, t < 14 → ¬ Palindrome (orbit 6199200700 t)) ∧
    (∀ t : Fin 14, orbit 6199200700 t.val % 3 ≠ 0 ∧
      orbit 6199200700 t.val % 9 ≠ 0 ∧
      orbit 6199200700 t.val % 11 = 0) ∧
    ((∀ t : Fin 14, 0 < traceWidth t.val ∧ traceWidth t.val ≤ 15) ∧
      (∀ (t : Fin 14) (i : Fin 15), i.val < traceWidth t.val →
        columnSum (traceDigits t.val) (traceWidth t.val) i.val = tracePairs t.val i.val) ∧
      (∀ (t : Fin 14) (i : Fin 16), i.val ≤ traceWidth t.val →
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) i.val = traceCarries t.val i.val) ∧
      (∀ t : Fin 13,
        carry (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceClock t.val ∧
        nextWidth (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) = traceWidth (t.val + 1)) ∧
      (∀ (t : Fin 13) (i : Fin 15), i.val < traceWidth (t.val + 1) →
        nextColumns (columnSum (traceDigits t.val) (traceWidth t.val)) (traceWidth t.val) i.val =
          columnSum (traceDigits (t.val + 1)) (traceWidth (t.val + 1)) i.val) ∧
      (step 6199200700 = 6269230616 ∧
       step 6269230616 = 12429560242 ∧
       step 12429560242 = 36636152663 ∧
       step 36636152663 = 73261316326 ∧
       step 73261316326 = 135622632563 ∧
       step 135622632563 = 500858859094 ∧
       step 500858859094 = 991817717099 ∧
       step 991817717099 = 1982535435298 ∧
       step 1982535435298 = 10907880788189 ∧
       step 10907880788189 = 109096589659090 ∧
       step 109096589659090 = 200053575349991 ∧
       step 200053575349991 = 399997150699993 ∧
       step 399997150699993 = 799993202499986)) ∧
    (let f := columnSum (traceDigits 1) 10
    let g := columnSum (traceDigits 2) 11
    let h := columnSum (traceDigits 3) 11
    let p := columnSum (traceDigits 4) 11
    let r := columnSum (traceDigits 5) 12
    let s := columnSum (traceDigits 6) 12
    let v := columnSum (traceDigits 7) 12
    let u := columnSum (traceDigits 8) 13
    let q := columnSum (traceDigits 9) 14
    (List.range 10).map f = [12,3,12,9,5,5,9,12,3,12] ∧
      (List.range 11).map g = [3,6,6,2,15,10,15,2,6,6,3] ∧
      (List.range 11).map h = [6,12,12,5,11,2,11,5,12,12,6] ∧
      (List.range 11).map p = [13,5,5,12,2,6,2,12,5,5,13] ∧
      traceWidth 4 = 11 ∧
      p 0 = 13 ∧
      p 1 = 5 ∧
      p 2 = 5 ∧
      p 3 = 12 ∧
      r 0 = 4 ∧
      r 1 = 9 ∧
      r 2 = 10 ∧
      r 3 = 8 ∧
      s 0 = 9 ∧
      s 1 = 9 ∧
      s 2 = 0 ∧
      s 3 = 17 ∧
      v 0 = 18 ∧
      v 1 = 18 ∧
      v 2 = 1 ∧
      v 3 = 15 ∧
      u 0 = 9 ∧
      u 1 = 18 ∧
      u 2 = 10 ∧
      u 3 = 7 ∧
      q 0 = 10 ∧
      q 1 = 8 ∧
      q 2 = 10 ∧
      q 3 = 8 ∧
      carry f 10 = 1 ∧
      nextWidth f 10 = 11 ∧
      carry g 11 = 0 ∧
      nextWidth g 11 = 11 ∧
      carry h 11 = 0 ∧
      nextWidth h 11 = 11 ∧
      carry p 11 = 1 ∧
      nextWidth p 11 = 12 ∧
      carry r 12 = 0 ∧
      nextWidth r 12 = 12 ∧
      carry s 12 = 0 ∧
      nextWidth s 12 = 12 ∧
      carry v 12 = 1 ∧
      nextWidth v 12 = 13 ∧
      carry u 13 = 1 ∧
      nextWidth u 13 = 14 ∧
      carry q 14 = 1 ∧
      nextWidth q 14 = 15 ∧
      carry g 1 = 0 ∧
      carry g 2 = 0 ∧
      carry g 3 = 0 ∧
      carry g 4 = 0 ∧
      carry g 10 = 0 ∧
      carry g 9 = 0 ∧
      carry g 8 = 0 ∧
      carry g 7 = 1 ∧
      carry h 1 = 0 ∧
      carry h 2 = 1 ∧
      carry h 3 = 1 ∧
      carry h 4 = 0 ∧
      carry h 10 = 1 ∧
      carry h 9 = 1 ∧
      carry h 8 = 0 ∧
      carry h 7 = 1 ∧
      carry p 10 = 0 ∧
      carry p 9 = 0 ∧
      carry p 8 = 1 ∧
      carry r 10 = 1 ∧
      carry r 9 = 0 ∧
      carry r 8 = 0 ∧
      carry s 10 = 0 ∧
      carry s 9 = 1 ∧
      carry s 8 = 1 ∧
      carry (nextColumns q 14) 15 = 0 ∧
      carry (nextColumns (nextColumns q 14) 15) 15 = 0 ∧
      carry (nextColumns (nextColumns (nextColumns q 14) 15) 15) 15 = 0) ∧
    (step (step (step (step (orbit 6199200700 9)))) = 799993202499986 ∧
      ¬ Palindrome (step (step (step (step (orbit 6199200700 9)))))))
#print axioms P196.Actual196NongrowthAdjacency.GrowingThirteenSmallWidthControls.WidthEleven.full_control
