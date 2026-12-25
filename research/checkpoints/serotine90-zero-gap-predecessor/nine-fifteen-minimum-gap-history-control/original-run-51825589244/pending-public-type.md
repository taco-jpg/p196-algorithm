# Original failed c444 source: complete pending public type

Source: c444d8aec474c8c0bb8827fa3717b5a9da003568
Run/job: 51825589244/160222321593
Candidate: 194129ced12da39e167b2b5e1bcc15181f3cf1b1
Status: compilation failed; no official replay/audit acceptance. One Bool argument and69 top-level fields remain unchanged.

```lean
theorem nine_fifteen_minimum_gap_two_predecessor_controls (choice : Bool) :
    let a := controlRow choice 0
    let b := controlRow choice 1
    let p := controlRow choice 2
    let T := nextColumns p 48
    let g := nextColumns T 48
    let e := nextColumns g 49
    let h := nextColumns e 50
    let k := nextColumns h 50
    let m := nextColumns k 50
    (∀ t, t < 9 → Canonical (controlNumber choice t)
      (controlDigit choice t) (controlWidth t)) ∧
    (∀ t, t < 9 → ∀ i, i < controlWidth t →
      columnSum (controlDigit choice t) (controlWidth t) i = controlRow choice t i) ∧
    (∀ t, t < 9 → Admissible (controlWidth t) (controlRow choice t)) ∧
    (∀ t, t < 8 →
      carry (controlRow choice t) (controlWidth t) = controlClock t ∧
      nextWidth (controlRow choice t) (controlWidth t) = controlWidth (t+1) ∧
      ∀ i, i < controlWidth (t+1) →
        nextColumns (controlRow choice t) (controlWidth t) i = controlRow choice (t+1) i) ∧
    (∀ t, t < 8 → step (controlNumber choice t) = controlNumber choice (t+1)) ∧
    (∀ t, t < 9 → orbit (controlNumber choice 0) t = controlNumber choice t) ∧
    (∀ t, t < 9 → controlNumber choice t % 11 = 0 ∧ ¬ 3 ∣ controlNumber choice t) ∧
    carry a 48 = 0 ∧
    carry b 48 = 0 ∧
    carry p 48 = 0 ∧
    nextWidth p 48 = 48 ∧
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = (if choice then 9 else 4) ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = (if choice then 1 else 0) ∧
    carry p 47 = 1 ∧
    carry p 46 = 1 ∧
    carry p 45 = 0 ∧
    carry p 44 = 0 ∧
    b 0 = 2 ∧
    b 1 = 4 ∧
    b 2 = 17 ∧
    b 3 = (if choice then 14 else 11) ∧
    carry b 1 = 0 ∧
    carry b 2 = 0 ∧
    carry b 3 = 1 ∧
    carry b 4 = 1 ∧
    carry b 47 = 0 ∧
    carry b 46 = 1 ∧
    carry b 45 = 1 ∧
    carry b 44 = (if choice then 0 else 1) ∧
    carry T 48 = 1 ∧
    nextWidth T 48 = 49 ∧
    carry g 49 = 1 ∧
    nextWidth g 49 = 50 ∧
    carry e 50 = 0 ∧
    nextWidth e 50 = 50 ∧
    carry h 50 = 0 ∧
    nextWidth h 50 = 50 ∧
    carry k 50 = 0 ∧
    nextWidth k 50 = 50 ∧
    T 0 = 9 ∧
    T 1 = 9 ∧
    T 2 = 10 ∧
    (∀ i, 3 ≤ i → i < 17 → T i = 9) ∧
    T 17 = 4 ∧
    e 18 = 8 ∧
    e 19 = 9 ∧
    (∀ i, 19 ≤ i → i < 24 → e i = 9) ∧
    e 24 = 10 ∧
    h 24 = 1 ∧
    k 24 = 3 ∧
    m 24 = 7 ∧
    (∀ i, i < 50 → m i ≤ 9) ∧
    (∀ i, i < 48 → T i = sharedRow 0 i) ∧
    (∀ i, i < 49 → g i = sharedRow 1 i) ∧
    (∀ i, i < 50 → e i = sharedRow 2 i) ∧
    (∀ i, i < 50 → h i = sharedRow 3 i) ∧
    (∀ i, i < 50 → k i = sharedRow 4 i) ∧
    (∀ i, i < 50 → m i = sharedRow 5 i) ∧
    (47 : Nat) ≤ 48 ∧
    (6 : Nat) ≤ 17 ∧
    (48 : Nat) = 2*24 ∧
    (24 : Nat) = 17+7 ∧
    (let X := nextWidth T 48
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (17+1) = 8 ∧ E (17+2) = 9 ∧
       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10)
```

Visible errors: source282:10 and286:10, unknown identifier 'congrArg2'. The diagnostic #print includes sorryAx and is not an accepted audit.
