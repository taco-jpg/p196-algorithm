# Exact feasible whole-cycle scalar mass relaxation

## Mathematical outcome

The new exact 240-cycle identities do not contradict the established aggregate row-mass, binary carry-count, normalization-sum, or width-parity charge bounds. A concrete scalar assignment satisfies them at width 23. The same assignment satisfies the stated bounds at every width≥23, choosing the existing charge table for that width parity.

This is an obstruction to the aggregate arithmetic approach, not a returning cap. Existence of common coefficient words, actual normalization correspondence, positional inlet constraints, 和 the temporal coefficient equations remain outside the relaxation.

## Exact assignment

Take r(t) from the already retained root0 PhaseMass residue track, with r(240)=r(0)=0. Define

```text
S(t) = 207 + r(t)
K(t) = (2 S(t) + massCredit(t) - massDebit(t) - S(t+1)) / 9.
```

The division is exact at every phase. The one new integer-only construction produced the complete carry table, without calling norm, rawWindow, edgeB, capsB, any physical classifier, or any consumed graph.

The stored values satisfy 207≤S(t)≤215 和 22≤K(t)≤25. Split K_low(t)=11 和 K_high(t)=K(t)-11, so 11≤K_high(t)≤14. The source copies both 240-entry tables exactly from the retained input/result.

Every phase satisfies the unreduced original scalar ledger:

```text
S(t+1) + massDebit(t) + 9 K(t) = 2 S(t) + massCredit(t).
```

The closure is genuinely240-to0. No 80-period row identification is imposed.

## Actual carry bound

The new source proves the necessary actual bound
`edgeCarryMass t (rows.getD t []) ≤ 2*width`
under the original capsB premise 和 t<240. It uses the already accepted bounds on the actual entering carries. A short list induction shows each direction contributes at most the row length.

The scalar assignment lies strictly inside this aggregate budget at width 23. No converse identifying its carry counts with the normalization of a common word is claimed.

## Both normalization-sum ledgers

For every binary choice of L, c, H, set

```text
U = S + L - c - 9 K_low
V = S + c - H - 9 K_high.
```

The stored assignment satisfies 107≤U≤117 和 87≤V≤111. Consequently 0≤U,V≤9*23. It also satisfies

```text
U + c + 9 K_low = S + L
V + H + 9 K_high = S + c
c ≤ K_low ≤ 22+c
H ≤ K_high ≤ 22+H.
```

The finite inspection retains 1,920 phase/port triples. The Lean proof instead uses the established scalar ranges 和 arbitrary Fin2 ports; it does not enumerate physical transitions. These are digit sums 和 carry-count budgets, not actual digit strings.

## Existing modulo11 charge bounds

For the exact accepted residue q(t) in the width-parity table, set

```text
p = (S+q) % 2
E = (S+q+11p)/2
O = S-E
k = 18+p.
```

The assignment satisfies E+O=S, 104≤E≤118, 93≤O≤107, 和 k∈{18,19}. Therefore both existing split-charge capacity bounds hold for every width≥23, 和

```text
E + 198 = O + 11k + q.
```

The accepted bounded_quotient_iff theorem supplies the modulo11 conclusion. The existing phase-charge recurrence/table is imported unchanged; it is not recalculated or reproved.

## Exact new cycle identities

The saved assignment has

```text
total mass = 50715
total carry = 5638
weighted carry =
40669543057122418378892212086626112518736279048978703099040918898587835691.
```

Thus 9*5638=50715+27. It also satisfies the exact CycleMass weighted equality 和 fixed residue, with S(0)=207. The new source includes finite kernel-proof candidates for these identities; they remain NOT_INVOKED.

Since the witness satisfies every local scalar ledger, taking additional linear weighted combinations of those same equalities cannot exclude this witness. A sharper exclusion needs information absent from this relaxation, such as same-word carry-position correlations or actual coefficient transitions.

## Formal endpoints 和 qualifications

`scalar_relaxation_exists` provides the defined BoundedMassLedger at every width≥23. `scalar_relaxation_unbounded` supplies a feasible width above every requested threshold. These theorems assert scalar feasibility only. Neither theorem assumes or concludes capsB.

The one-module source 有 24 declarations 和 7 printed audit selectors. The complete API retains 34 called or necessity-basis declarations from 8 whole sources. Author static checks cover all source/type/body intervals 和 the exact copied literals. The original arithmetic construction performed 3,123 checks; source-only static comparison performs 375 checks. Source compilation 和 independent mathematical peer remain pending.

Existing Mass, PhaseMass, W20Charge, 和 ChargeQuotient results are credited as foundations. This packet adds a full unreduced scalar witness 和 its quantified width extension; it does not claim the first compatible mass or charge residues.
