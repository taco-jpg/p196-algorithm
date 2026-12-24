# Ten-layer finite-strip public interface

Status: complete source draft; signature unchanged. Kernel compilation, replay and endpoint audit remain pending. No acceptance claim.

Namespace: `Direct196Overflow.AZeroTenLayerStrip`.
Logical endpoint module: `P196.Direct196Overflow.AZeroTenLayerStrip`.
`FState` is the original `Agent107.FoldedTransducer.State`.
`initial`, `Transition`, `emit`, `Route` and `interval` retain their existing meanings.

```lean
theorem eleven_columns_impossible
    (m b finish : Nat)
    (R P L K J I H G F E D : Nat → Nat)
    (sR sP sL sK sJ sI sH sG sF sE : Nat → FState)
    (hcase : Excluded m b)
    (hR0 : sR 0 = initial 1)
    (hP0 : sP 0 = initial 1)
    (hL0 : sL 0 = initial 0)
    (hK0 : sK 0 = initial 0)
    (hJ0 : sJ 0 = initial 0)
    (hI0 : sI 0 = initial 0)
    (hH0 : sH 0 = initial 1)
    (hG0 : sG 0 = initial 0)
    (hF0 : sF 0 = initial 1)
    (hE0 : sE 0 = initial 0)
    (hRt : ∀ i, i < 11 → Transition (sR i) (R i) (sR (i+1)))
    (hPt : ∀ i, i < 11 → Transition (sP i) (P i) (sP (i+1)))
    (hLt : ∀ i, i < 11 → Transition (sL i) (L i) (sL (i+1)))
    (hKt : ∀ i, i < 11 → Transition (sK i) (K i) (sK (i+1)))
    (hJt : ∀ i, i < 11 → Transition (sJ i) (J i) (sJ (i+1)))
    (hIt : ∀ i, i < 11 → Transition (sI i) (I i) (sI (i+1)))
    (hHt : ∀ i, i < 11 → Transition (sH i) (H i) (sH (i+1)))
    (hGt : ∀ i, i < 11 → Transition (sG i) (G i) (sG (i+1)))
    (hFt : ∀ i, i < 11 → Transition (sF i) (F i) (sF (i+1)))
    (hEt : ∀ i, i < 11 → Transition (sE i) (E i) (sE (i+1)))
    (hRe : ∀ i, i < 11 → emit (sR i) (R i)
      (sR (i+1)).high = P i)
    (hPe : ∀ i, i < 11 → emit (sP i) (P i)
      (sP (i+1)).high = L i)
    (hLe : ∀ i, i < 11 → emit (sL i) (L i)
      (sL (i+1)).high = K i)
    (hKe : ∀ i, i < 11 → emit (sK i) (K i)
      (sK (i+1)).high = J i)
    (hJe : ∀ i, i < 11 → emit (sJ i) (J i)
      (sJ (i+1)).high = I i)
    (hIe : ∀ i, i < 11 → emit (sI i) (I i)
      (sI (i+1)).high = H i)
    (hHe : ∀ i, i < 11 → emit (sH i) (H i)
      (sH (i+1)).high = G i)
    (hGe : ∀ i, i < 11 → emit (sG i) (G i)
      (sG (i+1)).high = F i)
    (hFe : ∀ i, i < 11 → emit (sF i) (F i)
      (sF (i+1)).high = E i)
    (hEe : ∀ i, i < 11 → emit (sE i) (E i)
      (sE (i+1)).high = D i)
    (hRp : ∀ i, i < 3 → R i = ([9,9,11] : List Nat).getD i 0)
    (hPp : ∀ i, i < 3 → P i = ([10,9,1] : List Nat).getD i 0)
    (hLp : ∀ i, i < 4 → L i = ([1,0,11,3] : List Nat).getD i 0)
    (hKp : ∀ i, i < 4 → K i = ([2,1,2,7] : List Nat).getD i 0)
    (hJp : ∀ i, i < 4 → J i = ([4,2,4,14] : List Nat).getD i 0)
    (hIp : ∀ i, i < 4 → I i = ([8,4,9,9] : List Nat).getD i 0)
    (hHp : ∀ i, i < (hPrefix m b).length →
      H i = (hPrefix m b).getD i 0)
    (hGp : ∀ i, i < (gPrefix m b).length →
      G i = (gPrefix m b).getD i 0)
    (hFp : ∀ i, i < (fPrefix m b).length →
      F i = (fPrefix m b).getD i 0)
    (hEp : ∀ i, i < (ePrefix m b).length →
      E i = (ePrefix m b).getD i 0)
    (hDp : ∀ i, i < (dPrefix m b).length →
      D i = (dPrefix m b).getD i 0)
    (hbinary : ∀ i, i < 11 → D i = 0 ∨ D i = 11)
    (hroute : Route 1 (interval I 2 (m+1)) finish) : False
```

`Excluded m b` means exactly
`(m=4 ∧ b=0) ∨ (m=4 ∧ b=11) ∨ (m=6 ∧ b=11) ∨ (m=7 ∧ b=0) ∨ (m=7 ∧ b=11)`.

The five prefix definitions are in the co-located `AZeroTenLayerModel.lean`:

- `hPrefix m b = [16] ++ replicate (m+2) 9 ++ [if b=0 then16 else11]`.
- `gPrefix m b = [7,7] ++ replicate (m+1) 0 ++ (if b=0 then[7,7] else[2,9])`.
- `fPrefix m b = [14,14] ++ replicate (m+1) 0 ++ (if b=0 then[14,14] else[5,9])`.
- `ePrefix m b = [5,10,5] ++ replicate m 0 ++ [5,if b=0 then10 else15]`.
- `dPrefix m b = [11,0,11] ++ replicate m 0 ++ [11,b]`.

The root actual adapter supplies all ten full-column paths through indices0..10, even where a folded-half bound is insufficient. No centre condition or arbitrary independent row is substituted. The certificate will check the retained saved tables, not repeat exploratory search. Exact table projection yields15 distinct lists (including empty),432 encoded positive-time nodes,1504 saved node occurrences, and20 distinct closure obligations across the five cases.
