# Complete growth-prefix F8/r6 consumer — source only

Complete source:b1e887a939900a4ee48fcacd0ae27f9b15fc68eb,16331 UTF-8 bytes,385 split lines.
Module:P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure.
Sole import:P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure.
Imported source4cba851af47ea82567d074609074f0504035416d is the complete peer-reviewed precursor classification; this consumer does not assume that its future native acceptance has already occurred.

Ordered audits:
1. growth_predecessor_nine_prefix_four_entry
2. physical_growth_f8_seventh_prefix_predecessor

The complete root partiald1c7b4f9118369220df0462ea4c19a65f1e5ed5f is preserved through the entire first public proof. Its one audit is moved to the final ordered pair. No original hypothesis, proof step, import or option was changed. Exact reversible extension:05d7881503039fe13d025ef71a4b20c160ff0450,10034B,exact readback.

## Complete public types

```lean
theorem growth_predecessor_nine_prefix_four_entry
    (p : Nat → Nat) (L j : Nat) (ha : Admissible L p)
    (hc : carry p L = 1) (hj0 : 3 ≤ j) (hj : j+1 < L)
    (h0 : nextColumns p L 0 = 9)
    (h1 : nextColumns p L 1 = 9)
    (h2 : nextColumns p L 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → nextColumns p L i = 9)
    (hfour : nextColumns p L j = 4) :
    p 0 = 18 ∧ p 1 = 0 ∧ p 2 = 9 ∧
    carry p 1 = 1 ∧ carry p 2 = 0 ∧
    carry p (L-1) = 0 ∧ carry p (L-2) = 1 ∧
    (∀ i, 3 ≤ i → i ≤ j → NinePrefixPredecessorState p L i) ∧
    p j = 14 ∧ carry p (j+1) = 1

theorem physical_growth_f8_seventh_prefix_predecessor
    (p q : Nat → Nat) (j : Nat) (hj0 : 3 ≤ j)
    (ha : Admissible (2*j+13) p)
    (hc : carry p (2*j+13) = 1)
    (hnext : ∀ i, i < 2*j+14 → nextColumns p (2*j+13) i = q i)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10)
    (hpre : ∀ i, 3 ≤ i → i < j → q i = 9)
    (hfour : q j = 4)
    (height : q (j+1) = 8+9*carry q (j+2))
    (hfirst : q (j+2) = 7+9*carry q (j+3))
    (hfive : q (j+3) = 5)
    (hnine : q (j+4) = 9)
    (hthirteen : q (j+5) = 13)
    (hcentre : q (j+6) = 2+9*carry q (j+7)) :
    q (j+1) = 8 ∧
    carry q (j+2) = 0 ∧ carry q (j+3) = 0 ∧ carry q (j+7) = 1 ∧
    p j = 14 ∧ p (j+1) = 3+9*carry p (j+2) ∧
    SixPrecursor p (2*j+13) (j+2)
```

## Explicit retained precursor predicate

SixPrecursor p L s contains the complete RegularElevenPrecursor p L s predicate, then the literal coefficient facts
p(s)=4+9*cp(s+1),
p(s+1)=1+9*cp(s+2),
p(s+2)=8+9*cp(s+3),
p(s+3)=5+9*cp(s+4),
p(s+4)=6,
cp(s+5)=0.

The original regular predicate retains all four reflected-cut equalities, its parity constraint 和 its actual extended-output outer tie. The new result does not discard that information or replace any carry with an independently chosen bit.

## SAME physical source 和 target

The physical endpoint supplies one admissible p of width2*j+13, actual terminal carry1, 和 equality of its nextColumns with q on every index below the complete growth width2*j+14. The source prefix theorem is invoked on that same p after transporting q's prefix through this finite equality. Its required j+1<source-width condition is derived arithmetically.

The source prefix theorem yields p(j)=14 和 cp(j+1)=1. It also separately retains its original complete18,0,9 prefix 和 low0/high1 collar conclusion as the first public endpoint. The new consumer uses that existing endpoint directly.

Successor admissibility is derived through NormalizationBridge.admissible_next 和 admissible_congr. This supplies the actual target carry bound at j+2; no extra admissibility or incoming-carry premise is added to the public type.

## The F8 neighbour equation

Write B=p(j+1), a=cp(j+2), z=cp(L-(j+1)), h=cp(L-(j+2)), u=cq(j+2), with L=2*j+13.

Actual carry recurrence 和 folded_carry_transition give
a=(B+1)/10,
z=(B+h)/10.
Actual interior growth emission at j+1 gives
(B+1)%10+(14+z)%10=8+9*u.

Every bit is the actual cut of p or q, with its bound proved from the corresponding complete admissible word. The narrow scalar lemma eight_after_fourteen proves
u=0, B=3+9*a, z=a.
Thus q(j+1)=8. The proof does not introduce a free inlet or assume an independent edge.

## Applying the existing correlated classification

Use k=j+6 和 s=k-4=j+2. The exact source/growth widths are
2*k+1=2*j+13,
2*k+2=2*j+14.

The public physical_growth_correlated_suffix_predecessor_structure endpoint is called with the SAME p,q and complete finite edge. Its selector cuts normalize to
t=cq(j+3),
c=cq(j+7).

All five supplied suffix columns are used at j+2 through j+6. No predecessor existence is inferred from those columns: the public premise already supplies the actual complete growth edge.

## Actual delayed output selects r=6

Source symmetry gives p(j+11)=p(j+1), since
L-1-(j+11)=j+1.
The index j+11 lies strictly inside L. With m=cp(j+11), the delayed extended output is therefore
z_window=(3+9*a+m)%10.

This is the same outer output used by the precursor classification at s=j+2, because s+9=j+11.

The existing alternatives are narrowed as follows.

- Rigid t1/c0 requires a=0,m=1,z_window=7. The actual delayed output is4, a contradiction.
- Exceptional t0/c1 requires m=1 和 a+z_window=2. For the actual binary a, the delayed formula gives a+z_window=4, a contradiction.
- Regular t0/c1 has m=b, where b=cp(s+1), 和 r+a+z_window=9+b. The actual binary a,b make z_window=3-a+b, so the same outer tie forces r=6.

The ordinary-family parity r%2=cp(s+5) then forces the actual SOURCE centre-outgoing carry0; its centre coefficient becomes6. The complete regular predicate is retained unchanged alongside these explicit coefficients.

Consequently the target selectors are t0,c1:
cq(j+3)=0 和 cq(j+7)=1.
These target cuts are distinct from the source centre-outgoing cp(j+7)=0. Both statements refer to their literal words throughout.

## Compatibility 和 limits

For the already supplied j8 positive centre11 model, the necessary source pattern is p8=14, p9=3 when cp10=0, followed by inner coefficients4,1,8,5,6 when the displayed source cuts vanish. This matches the previously supplied row. No new fixed-word calculation, inverse search, realization proof or native certificate is performed here.

This is necessary SAME-source structure. It does not assert a converse, freedom of the remaining source bits, a numerical orbit identity, actual196 occurrence, or applicability of an earlier-history bridge. It does not claim that the entire surviving centre11 family is excluded.

## Prior work, checkpoints 和 review

Root's bounded ownership/API lookup is documented in3b2436fc89b427853d9aab70e63beb4d4d18df2e and Serotine6998; the bounded no-match is not a global novelty claim.
Root partial:d1c7b4f9118369220df0462ea4c19a65f1e5ed5f.
Scalar extension partial:197577a5de95d77dfef33d30c12fdc9d8527c082,10666B,exact readback.
Independent prefix/scalar review:069ee01c6fdd862de40729cbc0e53a685ca13afc,7565B,source-only PASS.
Complete source:b1e887a939900a4ee48fcacd0ae27f9b15fc68eb,exact readback.
Independent complete source/API review:7dc63e3bff4c114f9a6a6948786f8c37e1965bdc,8979B,22 checks,source-only PASS with no correction. Root's first public proof 和 scalar extension prefixes remain byte-exact. Canonical acceptance remains pending.

All new omega calls are confined to small arithmetic/index helpers. Physical assembly uses public actual carry/emission/normalization APIs, literal alias normalization 和 tuple transport. No finite transition table, native_decide, new axiom, sorry, new controller, native execution, payload acquisition or ref mutation was introduced.
