# Exact whole-cycle mass identities

## Scope

The sole new module is `P196.W20ScalarT240.CycleMass`. It imports the accepted `P196.W20ScalarT240.Mass` source eb4d9f58a8b4864d5f18224bd8eb208e56a2c447. The new module is source-only; none of its proof terms or printed audits has been invoked. All actual rows, both full normalization carry masses, both physical exit conditions, scalar terms, moving cuts, 和 the genuine 239-to0 edge remain present.

Issue505 scope was reserved in comment8130317666 after reading 375 comments. Existing Mass/PhaseMass/Charge results are reused. This packet does not claim the first local conservation law.

## Exact variables

Let S(t) be the sum of the actual row at t mod240. Let K(t) be `edgeCarryMass t` of that same whole row: the sum of the full forward normalization carry mass with the actual left inlet 和 the full reverse normalization carry mass with the actual scalar inlet. K(t) is not an arbitrary inward bit from a finite prefix search.

The accepted local theorem is

```text
S(t+1) + D(t) + 9 K(t) = 2 S(t) + C(t),  t<240.
```

D is `massDebit`; C is `massCredit`. No local normalization theorem is rederived.

## Prefix identities

Define T(f,0)=0, T(f,n+1)=T(f,n)+f(n). Define W(f,0)=0, W(f,n+1)=2 W(f,n)+f(n). Thus W weights phase t by 2^(n-1-t).

Induction over n≤240 yields

```text
S(n) + T(D,n) + 9 T(K,n) = S(0) + T(S,n) + T(C,n)
S(n) + W(D,n) + 9 W(K,n) = 2^n S(0) + W(C,n).
```

Each induction step calls the exact accepted edge law on the actual row at phase n. S(80), S(160), 和 S(0) are never identified. Only S(240)=S(0) is used at the final closing step.

## Retained schedule arithmetic

The retained PhaseMass export ebe1da26c062cdbc387ee97a4239f6d86cf6e941 supplies 240 debit values, 240 credit values, 和 nine existing mod9 tracks. A single integer-only projection over the first two arrays produced b03b70c9ff00235ae23c2f65a7c9d564763cac8e; no exporter, normalization, physical transition, classifier, or graph was rerun.

Its exact totals are T(D,240)=1233 和 T(C,240)=1260. Their difference 27 is essential. The new source contains kernel-decision proof candidates for the fixed schedule facts, but those candidates remain NOT_INVOKED. The retained export alone is not promoted to a Lean theorem.

With
```text
M = 196316340530931592175921944526990946203053766319513217569067355699179975
R = 32060567219578798476369569538986654704149420839467062243976268857580866
```
the exact fixed facts are 2^240=9M+1, W(C,240)=W(D,240)+9R, 和 0<R<M.

## New cycle consequences

Natural-number cancellation gives

```text
9 T(K,240) = T(S,240) + 27
W(K,240) = M S(0) + R
W(K,240) mod M = R.
```

The weighted identity retains the complete actual carry sequence. It is stronger than discarding all carry terms modulo9, but no independent feasibility claim for that sequence is supplied.

Using the actual row 0 bound from edgeB, S(0)≤18 width, gives

```text
W(K,240) ≤ M (18 width) + R.
```

This is a necessary finite-width inequality involving the actual carry budget. It is not a numerical upper bound on all possible widths. The identities alone do not yield a W20 cap contradiction, an original196 entry result, or a global verdict.

## Failed naive simplification retained

A proposed zero-boundary correction would require equal fixed credit 和 debit totals. The exact retained totals 1260 和 1233 contradict that proposed schedule equality. This is a counterexample to that simplification, not an actual cap witness or a counterexample to the construction.

## Verification boundary

The author comparison checks complete source/API bytes, 18 declarations, 21 retained called records, UTF8 intervals, 8 print selectors, source imports, actual carry/row correspondence, 和 accepted local supplier metadata. The separate observer supplement repairs only source-token checking 和 pin-descriptor comparison. The Lean source is unchanged.

No Lean, Python, AST fixture, native proof, original query, or binary acquisition was invoked. Independent source review 和 later native verification remain required before using the new endpoints as accepted objects.
