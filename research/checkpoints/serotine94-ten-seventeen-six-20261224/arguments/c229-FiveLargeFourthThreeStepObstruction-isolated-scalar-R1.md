# Measured growing-head repair for FiveLargeFourthThreeStepObstruction

## Exact measured subject

The executed source is 0272c9c32db629c72c8ca518dbc1021a4ea2bab7
(11,006 bytes). The saved ordinary compile diagnostic is
fe76a0a88e6708e087f4d3585f11aa6abde0eaef (2,174 bytes).
It reports omega failures at source lines 101:32 and 109:62, both inside
the growing branch of two_large_low_third_incoming.

The complete original job log remains root-owned and was not acquired
by this author. The ordinary immutable evidence commit metadata identifies
110cabf7e5d4ed451704d7307e600bc045b58fa6, tree
dacc76c727ceaafc238782b3be8efdebed703653, with sole parent
a9e9e0cb6e982b2b3c1308949a9135d71857188a.

## Repair at the first failed step

The old proof already has the exact transition at index zero, the total
carry equal to one, and a reflected carry bounded by one. The diagnostic
shows unnormalized reflected carry indices among omega's abstract terms.
The repair explicitly normalizes the reflected quotient before arithmetic:

```
1 = (p 0 + carry p (L - 1)) / 10.
```

This follows from transition0.2 using only Nat.sub_zero and the same
growing equality. No premise or source choice is introduced.

A new private helper receives plain natural X,K,H with

```
H ≤ 1,
1 = (X+H)/10,
2+10*K = X+1.
```

The quotient gives 9≤X≤19. The outer equation then forces K=1 and X=11.
The helper returns exactly the old pHead and lowOne facts, instantiated
with p 0, carry p 1, and carry p (L-1). It has no word or carry function
in its local arithmetic context.

## Repair at the second failed step

A second private helper receives only H≤1. Its two explicit cases
H=0 and H=1 reduce (11+H)%10 to 1 and 2, respectively. Closed kernel
decide proves the required remainder bound. The old delayedBound is
replaced by this exact helper application.

The existing emission rewrite, residueBound, secondBound, and final
contradiction with the same sixteen/eighteen alternatives remain literal.
The nongrowing branch remains literal.

## Conservation and context

There are exactly three source operations: one insertion containing the
two new private helpers, one replacement of the two failed head/low-one
lines by a normalized quotient plus helper application, and one replacement
of the failed remainder line by its helper application.

The source grows by 707 bytes, to 11,713 bytes. The 10,854 bytes outside
the old/new spans are identical. Forward application reproduces the whole
selected source, and reverse application reproduces all 11,006 original
bytes. Both public definitions, all three public headers, the complete
last two public proofs, all imports/options, and the unchanged full6/7/17
audit are preserved.

The historical complete five-module context is retained. Its two prior
dependency source updates are explicit: old acc284 becomes the current
original head5 source850fcc, and old adc23 becomes the actually executed
R2 incoming source0d229. Their public API surfaces remain literal.
The last source record is replaced by this measured repair. Project
imports and the five-node/four-edge topology remain unchanged.

Root reported that source0d229 passed compile, official replay, and its
full6/9 imported audit in this run. This packet does not rebuild it or
create its original descriptor/admission; those remain root intake work.

## Evidence limit

The construction and checks are author evidence only. The new source has
not been compiled, replayed, or imported-audited. Independent source review
is pending. No resource option is raised, no verifier predicate is
changed, and no original endpoint, archive body, object body, or ref is
accessed or mutated.
