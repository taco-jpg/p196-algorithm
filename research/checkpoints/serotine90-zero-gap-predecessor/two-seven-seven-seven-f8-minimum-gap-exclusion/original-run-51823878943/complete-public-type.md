# Original F8 minimum-gap exclusion: complete audited source type

Status: original first native result passed; source and full type unchanged.

Source Git blob: 168f4af982caf7f03625e61ab1c123976de1e32c
Candidate: 87ba17052adf57e5e749b876bd0ef59e2f724b85
Run/job: 51823878943/160216876766
Module: P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion
Endpoint: P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion.growth_two_nongrowth_f8_minimum_gap_impossible
Explicit argument count: 40 (32 named parameters/hypotheses followed by eight implications).
Actual observed axioms: propext, Classical.choice, Quot.sound.

```lean
theorem growth_two_nongrowth_f8_minimum_gap_impossible
    (q r p : Nat → Nat) (L W V j v : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ i, i < W → nextColumns q L i = r i)
    (hV : nextWidth r W = V)
    (hrp : ∀ i, i < V → nextColumns r W i = p i)
    (hrprofile : PrefixCarryProfile r W 2 7 7 7 0 0 0 0 0 0 0 0)
    (hpLow4 : carry p 4 = 1) (hpHigh4 : carry p (V-4) = 0)
    (h0 : nextColumns p V 0 = 9) (h1 : nextColumns p V 1 = 9)
    (h2 : nextColumns p V 2 = 10) (h3 : nextColumns p V 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < V-4) (hx : nextColumns p V j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → nextColumns p V i = 9)
    (hfour : nextColumns p V j = 4)
    (hVcentre : V = 2*v) (hgap : v = j+7) :
    let T := nextColumns p V
    let g := nextColumns T V
    let X := nextWidth T V
    let e := nextColumns g X
    let N := nextWidth g X
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    e (j+1) = 8 →
    e (j+2) = 9 →
    (∀ i, j+2 ≤ i → i < v → e i = 9) →
    e v = 10 → False
```

```lean
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion.growth_two_nongrowth_f8_minimum_gap_impossible
```

Scope: the supplied SAME admissible q/r/p history, G/NG/NG clocks, complete finite joins, literal2777 source profile and p fourth cuts, target9910/nine strip/four marker, F8/following-nine/exit10, V=2*v and v=j+7, three later nongrowth clocks and final-low row. This endpoint does not assert actual196 occurrence or a larger-gap exclusion.
