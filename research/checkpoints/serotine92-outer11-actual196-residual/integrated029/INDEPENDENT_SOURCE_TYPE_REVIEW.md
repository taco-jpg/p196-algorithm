# Independent integrated actual196 zero/two/nine source review

Status: SOURCE_REVIEW_PASS; not native acceptance. No source, audit, proof,
registry, workflow, or execution branch was changed by this review.

Reviewed source:
https://github.com/taco-jpg/p196-algorithm/commit/34a3ddec72410ab01f59a0d3b7ea5edc877acd58

- Source:6370 bytes, SHA256
  93bfb45094daaa465190f2cb87feaa0be6950e0de4f631fb6271968134ff0683.
- Audit:1696 bytes, SHA256
  861a52878337eb56cde2429f0cded66ece324b8ac684979e79a5fefcf36782be.
- Source Git blob:bdd6ceb427c1b36609d9098b6b233ee08459ed45.
- Audit Git blob:388e956ba1ea5838ef8b939285368363df8de211.

All bytes match the supplied frozen identities. No concrete arithmetic,
same-word, predecessor, time, imported-API, case-order, or full-type defect
was identified. Compilation and the imported full-type check remain the
responsibility of the single existing integrated controller.

## Exact public type

The following is the unchanged public signature, copied from the frozen source.
Every input binder and premise is unchanged from the original9c draft after
whitespace normalization. Only the intended conclusion is strengthened.

```lean
theorem actual196_0001000_residual
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7))) :
    (Q (columnSum d L) L 1 = 0 ∧
      columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      (columnSum d L 2 = 10 ∨ columnSum d L 2 = 11) ∧
      Q (columnSum d L) L 2 ∈ [4,5,6,7,10,13,14,15,16]) ∨
    (Q (columnSum d L) L 1 = 2 ∧
      4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 ∈ [10,11,14]) ∨
    Q (columnSum d L) L 1 = 9
```

The imported example has the identical full type up to alpha-renaming of the
12 unused proof-binder names inside its explicit forall to underscore-prefixed
names. The numeric/function binders t,d,L and all occurrences are unchanged.
Its proof introduces every original argument and passes them explicitly.
No t≥5 assumption, first-hit/minimality premise, alternative canonical word,
or independent inverse-existence hypothesis is introduced.

## Actual word and time transport

Set U=columnSum d L for the original orbit196t. T,R,Q are its successive
three nongrowth column rows, all at the same width L. Q grows to width L+1;
the next three actual nongrowth carries and the supplied t+7 palindrome
remain exactly the original arguments.

History.numeric_0001000_allowed receives this same t,d,L, all seven carries,
and the original t+7 palindrome. Its width≥2 requirement follows from L≥3.
Consequence.numeric_after_one_residual receives seed196, its positive proof,
the original t≥1, and the same target d,L.

The explicit predecessor is orbit196(t−1). From t≥1 the proof obtains
t−1+1=t. The accepted orbit_add identity therefore yields
step(orbit196(t−1))=orbit196t. canonical_exists is applied to that actual
positive preceding iterate; it does not select an arbitrary inverse value.
The resulting hp and the original target representation d,L are reused in
every direct canonical-successor call.

The original t+7 palindrome expands to seven steps from orbit196t.
Replacing its innermost iterate by step(orbit196(t−1)) yields precisely eight
steps from the same predecessor. hpal7 and hpal8 have the intended offsets.

## Six source cases and three output branches

The accepted Remaining definition is exactly [0,2,3,9,11,14].
The six rcases branches follow that order.

### Q1=0

The accepted ZeroThirdProjection endpoint is applied directly at orbit196t,
with the original canonical word, all seven carries and hpal7. It supplies
U0=1,U1=7,U2∈{10,11} and Q2 in [4,5,6,7,10,11,13,14,15,16].

ZeroElevenExclusion.canonical_successor_zero_third_ne_eleven receives the
explicit actual predecessor, its hp, the original target d,L and htarget,
the same three initial nongrowth carries, Q0=11 and Q1=0.
Its type requires no additional future-palindrome premise. It excludes
Q2=11 on that same row. The list simplification removes exactly11, yielding
[4,5,6,7,10,13,14,15,16]; no other element is discarded or introduced.

### Q1=2

The Trace27 projection receives that identical predecessor/target pair,
all seven carries and hpal8. Its exact result is L≥4,U0=1,U1=7,U2=15
and U3∈[9,10,11,14].

The accepted Prefix17159AfterFive.actual196_no_prefix type is:
for arbitrary actual time t, canonical d,L imply
not (L≥4 and U0=1 and U1=7 and U2=15 and U3=9).
It has no t≥5 premise. The integrated call correctly passes the original
t,d,L rather than the predecessor's time. The temporary U3=9 hypothesis
completes exactly the conjunction that this theorem excludes.
The resulting list is [10,11,14].

This frozen branch intentionally still permits U3=14. The distinct new
canonical fourth14 exclusion and its incoming-fifth dependency are not
imported, invoked, or duplicated by this integrated source.

### Q1=3,9,11

The Q1=3 branch calls the exact accepted
SecondThree.numeric_after_one_three_impossible API with196,t,positivity,ht,
the same d,L and three nongrowth carries, Q0=11 and the equality Q1=3.

Q1=9 is returned directly as the third alternative.

Q1=11 contradicts the accepted ResidualComposition canonical-successor
exclusion instantiated with the same actual predecessor, target, seven carries
and hpal8.

### Q1=14

Consequence's exact eight-field tuple is destructured in the correct order:
U1=9,U2=7,T2=14,R2=9,Q2=9, followed by actual U/T/R carries at L−3 equal0.
The retained U and T high carries are therefore precisely those required by
Support.fourteen_fourth_small.

The admissibility and U0=1 facts concern the original columnSum d L.
OuterOneExtremal.actual196_extremal is applied at the same t,ht,d,L,hcan,hL.
Its extremal premise U1=U2+2 follows from9=7+2. Its exact result gives
L≥8 and9≤U3. This width bound supplies the older Support theorem's L≥4 premise.
Support.fourteen_fourth_small receives the same U,T,R rows and their actual
L−3 high carries, and yields U3≤4. The final contradiction concerns one and
the same U3. No rigidity proof is repeated.

## Primary API identities checked

- History numeric_0001000_allowed:
  https://github.com/taco-jpg/p196-algorithm/commit/b1483a877a90c6869cb7e2b7410152e7ef248c65
- Consequence numeric_after_one_residual and Support fourteen_fourth_small:
  https://github.com/taco-jpg/p196-algorithm/commit/3850813c9f393e121e4e33215ca5d97a58c1a74d
- SecondThree numeric_after_one_three_impossible original source:
  https://github.com/taco-jpg/p196-algorithm/commit/62fea42a11bd587f3a4785596cad53393dfbf147
  Accepted carrier:
  https://github.com/taco-jpg/p196-algorithm/commit/9ff68c4a7ed18deb37c0ba407cdeb96e25a7227e
- Prefix17159AfterFive actual196_no_prefix:
  https://github.com/taco-jpg/p196-algorithm/commit/cbb748ddd5e4d6db6839b39d929f3121dc3b5a24
  Original source6820 bytes/SHA256
  888de721e1b42a122390bcbf35c1b9e443cfea4175601c4effca5a4f040a2044.
- OuterOneExtremal actual196_extremal:
  https://github.com/taco-jpg/p196-algorithm/commit/a48cc5060ff1f4300f836390224c17ec20e0da9f
  Original source8849 bytes/SHA256
  ef84a610cc70a67a4f0748c0adea57b5aa84e3c6ed91091180a835c56f982ccc.
- ZeroElevenExclusion canonical_successor_zero_third_ne_eleven:
  https://github.com/taco-jpg/p196-algorithm/commit/fd9af4421cb233211fc3379e7336a729121591aa
  Original source6897 bytes/SHA256
  17036e524daa445d14b487c6b0226ce3ffa1c7629d53ee9b18a8b1f5180a38f7.
- Trace27 canonical_successor_two_fourth_projection accepted carrier:
  https://github.com/taco-jpg/p196-algorithm/commit/e5c76cd0899fcf83427101fa0a9c1e90bcdfea79
- ZeroThirdProjection accepted carrier:
  https://github.com/taco-jpg/p196-algorithm/commit/12d7df3e184124c2f9f8bc05b263172ea60261d1
- ResidualComposition accepted carrier:
  https://github.com/taco-jpg/p196-algorithm/commit/8e399eb549b8f4ed14bfe1568085a22bf6418936

## Scope and verification status

The integrated source has one public endpoint and one complete imported example.
This review found no Lean API mismatch or prospective unused-forall proof-binder
issue. No native process, replacement controller, or wrapper was created.
History retains sole controller authorship; researcher92's integrated14 ownership
is the explicit4700 handoff. The older researcher4/91 results remain imported
foundations with their original credit.

Before native acceptance, the existing controller must authenticate every
original import receipt, including the final Zero11 strict imported-audit
completion. Source review is not a substitute for that gate.
The theorem remains conditional on this actual0001000 history and its supplied
palindrome. It neither proves nor disproves P196.
