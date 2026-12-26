# Full upper mod11 residue at the first Sixteen exit

Status: SOURCE_ONLY_UNCOMPILED. P196 remains undecided. The complete Lean sources contain no holes; no native compile, replay, or axiom-check receipt is claimed.

## Same-history result

The original endpoint keeps exactly the ten inputs of `selected_history_p_one_first_sixteen` and retains its entire return literally first. For the same rows, widths, column maps, index j+1, complete Zero prefix, selected k, lower profile at k, 和 full PNineLowerSixteen predicate, the strengthened witness gives j+1≤k<WP, the full P/L/K/J/I growth profile 和 upper residue through k, current fits for rows1..10, 和 successor fits for rows2..10. No successor P fit, half-width premise, added terminal predicate, or alternate history is supplied.

## Linear full-state score

Let P,L,K,J,I be rows1,2,3,4,5. Define

```
X(s) = P.delay.toNat + P.low + 10*P.high
A(s) = 8*L.low + 4*K.low + 2*J.low + I.low
C(s) = 8*L.high + 4*K.high + 2*J.high + I.high
S(s) = 5*X(s) + A(s) + C(s).
```

Only P grows. For one ordinary physical column, with actual current states s, successor states t, 和 inputs a, the exact identity is

```
S(s)+S(t)+11*aL
  = aH + 11*(A(t)+C(s)+5*(nextP.low+nextP.high)).
```

The selected source reuses Direct's new public growing_column_shifted_balance 和 four_nongrowing_column_conservation, pinned to source c1da9c4b at commit b7e9d4b0. It removes the two independently drafted scalar proofs, preserving their historical bytes and an exact inverse. Current and next P high bounds justify converting Direct's natural shifted balance to X. The final identity is linear algebra on those public conclusions.

Therefore (S(s)+S(t)) mod11 = aH mod11. Neutral input9 cases remain included. No carry mask is discarded or natural subtraction silently truncated.

All three retained P1 successors start at residue0:

| Original alternative | P information | A+C | S |
|---|---:|---:|---:|
| POneNextNine | balance8 | 15 | 55+55*P.high |
| POneNextTen | balance9 | 21 | 66+55*P.high |
| POneNextElevenZeroF | growth1, low0, high1, delay0 | 16 | 66 |

Every complete lower Zero predicate fixes aH=9. Thus residues alternate0/9. The Lean induction retains the disjunction at every index; it uses no parity encoding or finite-state census.

## Separate actual boundary calculation

The prior first-exit theorem supplies k<WH. Original widths give WH=WP+1, so k=WP was still possible. P has no ordinary transition there.

At k=WP, actual P growth gives low1, while carry0 gives high0. Its delay equals its reflected extended digit. The actual P-to-L map is in range because L has width WP+1. It yields

```
aL = 1 + P.delay.toNat,
X(P) = aL,
aL ≥ 1.
```

Each of L,K,J,I has width WP+1 and global nongrowth. At its last column, the accepted full-column transition gives next.low=0 and next.high=0. The quotient forces a+current.low<10 and current.high=0. Hence its actual emission is

```
next input = 2*current input + current.low.
```

Low0 is not inferred from global carry0. Only the later H16-specific equations force the four low bits to vanish.

The four last-column equations and actual P boundary map combine to

```
S + 11*aL = aH.
```

Here S≥5, aL≥1, 和 admissibility gives aH≤18. Consequently 5≤S≤7, contradicting residue0/9. For Hinput16 specifically, they force S5, P delay0, complete L/K/J/I00 cuts, 和 inputs L1/K2/J4/I8; the boundary endpoint returns this stronger special tuple too.

## Fit derivation has no circular premise

Choose the exact k from the retained lower first-exit witness. First obtain k≤WP from k<WH. Every induction step has v<k, hence v<WP. The accepted complete-column P transition is available at each such step. Original width dominance supplies the other source and map fits.

The residue is proved through k before ruling out k=WP. The separate boundary calculation then yields k<WP. Since rows2..10 have width at least WH=WP+1, their successor fits follow. A successor P fit is neither needed nor claimed.

## Original attachment and preserved work

The original wrapper derives admissibility from the same HistoryCanonical witness and reuses HistoryMaps. The literal widths are WP=L−3; WL=WK=WJ=WI=WH=L−2; WG=WF=L−1; WE=WD=L. Existing j<WP proves WH=WP+1. The old canonical, final carry, 和 palindrome inputs pass unchanged to the retained parent. No independent global-D-binary premise is introduced.

The withdrawn quadratic mask invariant remains withdrawn. Its full P/L-compatible input9 counterfixture remains in contract efa97e042396474fa60263aeef78f5731cdeb131. The mask-only path to terminal000 remains in0759aa933e90962c92be0b20eb347a691f719479, with no P/L or orbit-realization claim. No120-edge census is repeated.

The new score includes P delay, both P carry bits, 和 all L/K/J/I carry bits. Existing AZeroTailMod11 / AZeroTailResidue complete-word summaries and Direct's later H-balance4/5 nine-interval carry update are separate suppliers. Direct's newly published unrestricted upper conservation is reused, not independently reproved.

## Verification boundary

The selected three source/audit pairs were fetched back exactly. Five complete audit applications expose38 explicit arguments; all axiom queries are fully qualified. The physical audit received one namespace-open correction, with a full exact inverse. The source mathematical statements did not change.

The same pending source dependencies remain, including Direct-owned ActualHistory c95d3f2b, the two relevant upstream private-reference repairs in c8da91c0, 和 the new Direct public conservation source. Accepted full-column mathematics is reused without re-execution.

The identity and boundary argument passed proof_inventory's independent symbolic check. Source/API review is separate; native verification remains pending. The result removes the last-H-column possibility and supplies actual upper constraints at the same first Sixteen exit. It does not prove or disprove P196.
