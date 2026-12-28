# UniformEvenResidual independent source review

Result: **PASS — 169 checks / 18 findings**, one selected comparison, zero failures. Source `98ddadaabd7b864d2daebe93a5dfa5a6dda29963` 和 audit `37291a5769758bfb31bd3cdd881dff9e93bb1790` remain unchanged.

## Scope

Direct386 authored the two physical theorems. Support388 independently inspected their complete types, proof terms, index arithmetic 和 imported examples. Support388 的 earlier r7/r8 carry transport is adjacent work, not authorship of these proofs. The larger original8 consumer `93fbd3ae`, author383 program, ancestor classifiers 和 native route are outside this review.

## Strict midpoint

Let `t = N-r`. The hypotheses `r<N` 和 the negation of `2*r<N` give `0<t<=r`. Reflection of the width-`N+1` word gives `u_r=u_t`; reflection of the width-`N` word gives `p_r=p_(N-1-r)`.

- If `t=r`, the original predecessor mirror is `r-1`. Then `p_r=9`, contradicting `p_r=u_r+10`.
- If `t=1<r`, the predecessor mirror is zero. The two outer facts give `p_r=10` 和 `u_r=7`, contradicting the same matched coefficient.
- Otherwise `1<t<r`. The earlier interval gives `u_t>=9`, contradicting `u_r<=8`.

This partition establishes the strict inequality. It does not replace it by a weak midpoint bound.

## Cropped admissibility

Write `M=N-2*r>0` 和 `q_i=p_(r+i)`. For each `i<M`, put `j=M-1-i`, so `M=i+j+1` 和 `N=2*r+i+j+1`. Then

```text
N-1-(r+i) = r+j = r+(M-1-i).
```

The original coefficient bound 和 symmetry therefore transfer to the crop. If `i=j`, then `r+i` is the original central index, so the required even central coefficient transfers too. Positivity of `q_0` follows from `p_r=u_r+10`. The definition of `Admissible` has no outside-zero requirement. Because `r>0`, `M<N`.

## Carry shift 和 growth

The zero inlet is essential: `carry p r=0` identifies the base `carry q 0=carry p r`. The successor recurrences contain the same coefficient `p_(r+i)`; structural induction gives

```text
carry q i = carry p (r+i)
output q i = output p (r+i)
```

for every natural index. No later reflected bit is assigned.

The exact four-argument Foundation theorem `OverflowNormalizationNine.outer_large_overflow` applies to cropped admissibility 和 `q_0>=10`, giving `carry q M=1`. Since `q_0=u_r+10` with `0<=u_r<=8`, its first carry is also one.

## Corrected boundary 和 interior

The exact four-argument Foundation outer balance gives

```text
nextColumns q M 0 + 10 = p_r + 1 = u_r + 11.
```

Thus the cropped outer output is `u_r+1`, explicitly unequal to `u_r`.

For `0<i<M`, the four extended arguments `i`, `M-i`, `r+i`, `N-(r+i)` are all strictly inside their respective words. The exact identity

```text
r+(M-i) = N-(r+i)
```

aligns both output summands after the carry shift. The caller's original map then gives the stated interior equality. No original guard, actual orbit occurrence or unmodified boundary equality is transferred.

## Width one

When `M=1`, there is no natural index satisfying `0<i<M`. The interior statement is empty. Cropped parity, growth 和 the corrected outer balance remain valid. No source step assumes `M>=2`.

## Reproduction 和 limitations

`CHECK.js` 和 the four complete input parts were genuinely saved 和 whole-read before the single comparison. The checker validates 14 selected source applications with 37 operands, both imported examples with 22 operands, complete public types, literal Foundation contracts 和 67 exact affine conditions over arbitrary nonnegative integer slack parameters. These are universal symbolic identities, not finite-width samples.

The two source axiom queries 和 two imported audit queries are present, but were not executed. No Lean compilation, replay, native audit, provider probe, old author check or classifier was run. Controller, claim, plan, ACT, attempt, cost, object 和 activation bindings remain null for owner reconciliation.
