# H-prefix Fourteen room

Status: complete Lean source 和 expanded imported audit; native compilation pending. The proof concerns the SAME H row 和 the SAME physical cut. It neither selects a Fourteen occurrence nor resolves P196.

## Statement

Set q(0)=16 和 q(a+1)=9 for every a<m+2. Suppose the actual Agent107 state at width W 和 cut j satisfies

```lean
(actualState W q j).delay.toNat + 1 =
  4 + (actualState W q j).high
```

Then m+3≤W−j. For the original EarlierAHistory width W=LD−2, the conclusion is j+m+4<LD. Consequently m≥7 supplies j+11<LD, 和 m≥10 supplies j+14<LD.

The high≤1 bound is unnecessary. Neither an upper bound on the coefficients, a canonical representation, a width positivity premise, nor a folded-cut/room premise is introduced.

## Exact same-state proof

Let k=W−j. Natural subtraction gives k≤W. The original actualState definition uses high=carry(q,k) 和, in its overflow arm, delay=Int.ofNat(extended(q,W,k)).

If carry(q,W)=0, the original sentinel is −1. Its natural conversion is 0, so the profile would require 1=4+carry(q,k), impossible.

In the remaining arm, the exact profile is extended(q,W,k)+1=4+carry(q,k). Suppose k≤m+2.

* At k=W, extended(q,W,k)=carry(q,W). The SAME high carry is carry(q,W), so the equation becomes c+1=4+c. This handles the final-carry boundary without assuming j>0 or W>0.
* At k<W 和 k=0, the initial carry is 0 和 the emitted digit is 16%10=6. The equation becomes 7=4.
* At 0<k<W, the literal prefix propagates carry(q,k)=1. Also q(k)=9, so the emitted digit is (9+1)%10=0. The equation becomes 1=5.

These cases exhaust k≤W. Thus m+3≤k. In particular k>0, so natural subtraction does not conceal a cut beyond the width. Substitution W=LD−2 gives LD≥j+m+5 和 therefore j+m+4<LD.

## Exact EarlierAHistory connection

The original accepted FirstHitEarlierHistory source at 5489657dad776ea2b8241b3f4adad6cfe9c4189a supplies H=orbit196(t−4), width LD−2, with the prefix [16] ++ replicate(m+2,9). Its existing producer already derives scalar facts hh0 和 hhnine of precisely the two new hypotheses. ORIGINAL_API_EXCERPTS.json retains those actual source bytes. The new source imports only Agent107TransducerDefs, whose sole project dependency is Foundation.

The caller must still supply the Fourteen equation for actualState(LD−2,q,j) of this identical H row. EarlierAHistory alone is not asserted to produce that profile. No state from a different ordinary control or different orbit row is substituted.

## Remaining mathematical scope

The generic bound holds for every natural m. Existing actual-history production starts at m≥4. The nine-column room consequence leaves m=4,5,6 outside its threshold; the twelve-column consequence leaves m=4,...,9 outside its threshold. No assertion about those cases is made. A selector/existence theorem for the relevant Fourteen profile remains separate.

This result does not reprove AZeroNineRoom, which propagates a supplied room premise. It does not duplicate AZeroLowHSmallStrip, whose arbitrary five-state obstruction contains neither this literal prefix nor this width/cut relation.

## Verification status

Two public endpoints, two private helpers, two complete imported type assertions, 和 two fully qualified axiom queries are preserved. The 32 author checks validate exact provider hashes, source/audit headers, dependency count, explicit boundary cases, 和 absence of proof placeholders. These checks are static; no Lean compiler, kernel replay, artifact download, or accepted provider proof was executed. Independent source review 和 native verification remain pending.
