# Static contract review: RemainingPredecessorFourth

Status: PASS_STATIC_CONTRACT. The physical algebra, exact author source bytes, 和 both complete expected-type examples were inspected independently. No mathematical or source-interface blocker was found. No native Lean/checker invocation or proof acceptance is claimed.

## Shared contract

The requested branches retain the same actual A→B→C rows, physical widths L,L,L+1, L≥4, A admissibility, terminal carry0 at A, terminal carry1 at B, 和 C3≥16. Existing first-three-coefficient classifications are explicit hypotheses. No predecessor before A is asserted.

All inward cuts below mean the original recursive carry function. Bounds are supplied by admissibility 和 physical-step propagation. In particular each inlet is at most1 和 each physical pair coefficient is at most18.

## A6314 → B1279 → C31016

A's prefix is (6,3,14), B's prefix is (12,7,9). A's low carry at index2 is0; its low carry at index3 is1. The actual nongrowth third output gives

```
9 = 14%10 + (14 + carry A (L-3))%10.
```

The inlet is binary, hence `carry A (L-3)=1`. Put x=A3 和 a=carry A(L-4). The actual reflected quotient 和 fourth emission are

```
1 = (x+a)/10
B3 = (x+1)%10 + (x+a)%10.
```

The separate GrowingPredecessorFourth interface gives B3∈{7,8,9} 和 C3=B3+9. The quotient excludes x≤8. At x=9, a=1 would give B3=0. For x≥10, the fourth emission becomes `B3=2*x+a-19`; x≤18 和 a≤1 keep both residues in their actual intervals. The complete necessary tuples are

| A3 | B3 | C3 | carry A(L-4) |
|---:|---:|---:|---:|
| 13 | 7 | 16 | 0 |
| 13 | 8 | 17 | 1 |
| 14 | 9 | 18 | 0 |

## A689 → B121618 → C31016

A's prefix is (6,8,9), B's prefix is (12,16,18). A's low carries at index2 和3 are0. The actual third output gives

```
18 = 9 + (9 + carry A (L-3))%10.
```

Thus `carry A(L-3)=0`. With x=A3 和 a=carry A(L-4), the reflected quotient gives x+a≤9. The fourth nongrowth emission consequently becomes `B3=2*x+a`.

For B, the low carry at index3 is1. Put y=B3, b=carry B(L-3), 和 d=carry B(L-4). The SAME growth edge 和 reflected quotient supply

```
C3 = (y+1)%10 + (18+b)%10
b = (y+d)/10.
```

For y≤8, the quotient forces b=0, 和 C3=y+9≥16 leaves y=7 or8. The value y=9 gives C3≤9. For10≤y≤18 the quotient forces b=1; the growth emission gives C3=y≥16, leaving y=16,17,18. The complete necessary tuples are

| A3 | B3 | C3 | carry A(L-4) |
|---:|---:|---:|---:|
| 3 | 7 | 16 | 1 |
| 4 | 8 | 17 | 0 |
| 8 | 16 | 16 | 0 |
| 8 | 17 | 17 | 1 |
| 9 | 18 | 18 | 0 |

The quotient binding for b is essential: an independent high bit could falsely permit y=6,b=1,C3=16. That assignment violates the actual reflected recurrence with d≤1.

## Narrow widths 和 scope

Every queried fourth physical coefficient is in range because L≥4. Natural subtractions L-3 和 L-4 remain literal cuts of the actual row; coincident low/high cuts at L4/5 remain correlated. No disjoint halves or independent inverse witnesses are assumed.

These are necessary finite-history correlations. They neither produce an earlier predecessor below A nor establish entry of the original196 orbit into either branch. The separate native gate remains outstanding at this checkpoint.


## Exact source 和 full-type inspection

| Input | Bytes | SHA256 |
|---|---:|---|
| RemainingPredecessorFourth.lean.txt | 7055 | 9d0d3f2cdadf099b4b3e2f3d5be634ae76c4d681be994639a990f7528f697d60 |
| RemainingPredecessorFourth.expected-audit.lean.txt | 2695 | 68f2e7781651fb8b0fa0f17d1f9b8c08f1b3f19915943238e62e3c40bc21f932 |

The direct import is `P196.Prefix10176.GrowingPredecessorFourth`; its separate original gate must be accepted before native use here. The first endpoint applies `physical_growth_fourth_cases` on the actual B→C edge after deriving B admissibility from A→B. The second endpoint correctly derives its separate B121618 growth equation 和 keeps `htB3` from `local_facts B L 3`, retaining the actual B high quotient rather than an independent bit.

Both source theorem propositions match their audit propositions exactly after whitespace normalization. Each audit directly applies its fully qualified target with all14 named binders: A,B,C,L,hL,haA,hAB,hBC,hzA,hgB,hAp,hBp,hCp,hC3. The second endpoint also exposes the derived A3≤9 bound, B high cut at L-2=1, B low carry at3=1, 和 its full growth equation. These additional clauses are derived from actual prefixes 和 the same physical edges; no extra hypothesis is hidden.

The two `#print axioms` commands name the two public endpoints. The file disables implicit variables 和 asynchronous elaboration, retains the finite L≥4 index guards, 和 uses ordinary theorem applications with simp/omega. No source edits were made during review. No proof holes, custom axioms, native decisions, seed enumeration, head-classification reproof, or claim of an earlier A predecessor occurs.

Residual acceptance boundary: static consistency does not establish Lean elaboration, official same-object replay, or the imported full-type/axiom audit. These remain the separately coordinated gate's responsibility.
