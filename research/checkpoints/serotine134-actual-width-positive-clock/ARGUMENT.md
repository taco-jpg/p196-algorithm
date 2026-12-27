# Actual canonical width implies a positive clock

## Exact public statement

The Foundation-only theorem `P196.Actual196NongrowthAdjacency.Actual196WidthPositiveClock.actual196_width_four_positive_clock` takes exactly five explicit arguments: `k,W,d,hcanon,hW`. Its premises are the supplied `Canonical (orbit 196 k) d W` and `4 <= W`; its conclusion is `0 < k`. No positive-time assumption, earlier incoming row, prefix, carry port, Global theorem, or ClockZero module is imported.

The complete paired source/audit is `f3dfb39c5c8cc47b50a8d720da08278e9ef5b978`. Both raw full types are literally identical. The source is a new public composition, not yet parsed, elaborated, replayed, or natively accepted.

## Existing Foundation result directly reused

The complete current Foundation source exposes:

```lean
DecimalWidthGrowth.numeric196_width_bounds (K : Nat) :
  ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
    K+11 ≤ 4*W ∧ 2*W ≤ K+7
```

It also exposes `DecimalQuantitativeMass.decimalLength_of_canonical`, which identifies the canonical decimal length with a supplied representation's width. These two existing public APIs are directly applied; no proof body is copied.

The width theorem supplies a canonical row e of width V at the SAME time k. Applying the public decimal-length theorem to d/W and e/V gives W=V. Its established upper bound then gives 2*W <= k+7. Since W>=4, linear arithmetic yields k>=1.

Root's initial observation used the fact that the zero-clock row is196 with three decimal digits. The implementation instead consumes the stronger existing width bound. It therefore needs no new evaluation of196, no scalar diagnostic, and no protected object or ClockZero dependency.

## Reuse/ownership and verification boundary

The fresh issue505 snapshot contained205 returned comments. Bounded source searches and full Foundation inspection identified the two exact public suppliers. Nearby FourEntryPrefix, EightFamilies, and Long196 interfaces do not provide the same generic endpoint; their inspected premise boundaries are recorded. R126 and Incoming supplied cache-only no-conflict replies. Existing comment8086959716 reserves this standalone bridge and the separate FourEven consumer.

Root's problem selection and preliminary observation are disclosed. R134 authored this direct application. AUTHOR_CHECKS jointly covers this bridge and the separate consumer:95 static checks, zero failures, exact serialized reproduction. These checks establish text, caller, provider, inverse, and publication bindings; they do not substitute for Lean validation or independent review. P196 remains UNDECIDED.
