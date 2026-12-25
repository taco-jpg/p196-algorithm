# Fifth-column zero-four restrictions

Status: SOURCE_ONLY_UNCOMPILED. The new module has two intended endpoints with complete imported-type examples 和 axiom-print commands. No Lean compiler, replay, imported audit, enumeration, inverse census, or native mathematical process has run for this new work. It remains outside the current six-module verification scope.

## Two exact contracts

`P196.Actual196NongrowthAdjacency.ZeroFourFifth.shared_future_fifth` starts with one admissible Q of width L>=5 和 the literal prefix Q(0..3)=11,0,4,14. Q grows to A of width L+1; A 和 B do not grow; the same actual third successor S satisfies S(2)<=9. It concludes:

```lean
Q 4 ∈ [4,13,18]
```

No terminal-carry premise on S, whole-S smallness, final-palindrome assumption, or earlier history is added to this generic endpoint.

`P196.Actual196NongrowthAdjacency.ZeroFourFifth.same_history_fifth` retains the entire preceding frame. The public type supplies only P 和 K independently, with admissibility 和 K>=4, then literally defines:

```lean
let U := nextColumns P K
let L := nextWidth P K
```

The remaining premises are exactly those of the preceding composition: actual terminal carries of U/T/R are0; Q(0)=11; U(1)=7; U(2)=10 or11; Q(1)=0 和 Q(2)=4; Q grows; its next two rows do not grow; 和 the actual S(2)<=9.

The result retains the previous fourth tuple (3,14,1,1,0), then gives one of these three six-tuples:

| P(4) | U(4) | Q(4) | carry U (L-5) | carry T (L-5) | carry R (L-5) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 15 | 4 | 0 | 1 | 1 |
| 6 | 16 | 13 | 1 | 0 | 0 |
| 7 | 17 | 18 | 0 | 0 | 1 |

Every case is a literal tuple equality in the public type. The same U/T/R/Q functions 和 their actual carries are used throughout.

## Source dependencies

The sole direct import is `ZeroFourWithPredecessor`, source SHA256 `cba5bb3a07aa2261cbc2fa2a29eba27541bb06e551b8c76fddcc75d83317bbe5`. Its reviewed dependency uses the corrected ImmediatePredecessor source `5f15e660f836b2a34d41874664369865f77fc84e83c90e5d85fba6194c2f42ca`, not the historical source with the unavailable `by_contra` tactic.

The proof directly reuses the public `same_history_with_predecessor` 和 `same_word_past_future_fourth` results. The latter supplies the existing third-column profile needed for the new low carries. The accepted original Foundation APIs supply admissibility transport, carry bounds, reflected transitions, delayed digits, 和 overflow/nongrowth emission. The new file contains no new axioms or placeholders.

## Generic future calculation

Write W=L+1, A=nextColumns Q L, 和 B=nextColumns A W. Let gamma=carry Q(L-4). The actual carry bound gives gamma<=1.

The literal Q prefix fixes the low carries through column4. In particular, low carry at4 is1. The original reflected transition at column3 gives carry Q(L-3)=(14+gamma)/10=1; the two outward transitions give carries at L-2 和 L-1 equal to0. Original overflow emissions then give A(0..3)=2,2,4,9 和

```text
A(4) = (Q(4)+1)%10 + 4 + gamma
gamma = (Q(4)+carry Q(L-5))/10.
```

These equalities use the delayed digit at the actual previous column. A(4)<=14 follows from the original digit remainder 和 gamma<=1.

Let k=carry A(W-3) 和 l=carry B(W-3). The original A prefix gives B(0)=B(1)=4, B(2)=8+k, 和 zero low carry for B at2. Hence the actual S(2) is

```text
(8+k)%10 + (8+k+l)%10.
```

Its bound by9 forces k=l=1. Since A(3)=9, the original reflected transition forces carry A(W-4)=1. Its nongrowth emission then gives B(3)=9, 和 the reflected B transition forces carry B(W-4)=1.

Set a=A(4), alpha=carry A(W-5), b=B(4), 和 beta=carry B(W-5). All carry bits retain their original bounds. The zero low carry of A at4 和 the two just-forced high carries give:

```text
(a+alpha)/10 = 1
b = a%10 + (a+alpha)%10
(b+beta)/10 = 1
a <= 14, alpha <= 1, beta <= 1.
```

These scalar relations force a=9 or14. Substituting the actual expression for A(4), the original bound Q(4)<=18, 和 the actual quotient for gamma gives Q(4)=4,13,or18.

## SAME preceding-column calculation

The existing same-history theorem gives U(3)=3 和 reflected carries at L-4 equal to (1,1,0). The public earlier profile gives U(2)=10, T(2)=0, R(2)=1. Actual carry bounds at2 therefore fix the low carries at3 to (1,0,0). Original emissions at3 give T(3)=8 和 R(3)=17; actual low carries at4 are consequently (0,0,1).

Let x=U(4), y=T(4), z=R(4), 和 let a,b,c denote the SAME original reflected carries at L-5. The actual transition/emission equations are:

```text
(x+a)/10 = 1
y = x%10 + (x+a)%10
(y+b)/10 = 1
z = y%10 + (y+b)%10
(z+c)/10 = 0
Q(4) = (z+1)%10 + (z+c)%10.
```

The actual predecessor supplies x>=9. The new generic future theorem restricts Q(4) to4,13,18. These shared scalar equations yield:

| x | y | z | Q(4) | a | b | c |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 15 | 10 | 1 | 4 | 0 | 1 | 1 |
| 16 | 13 | 6 | 13 | 1 | 0 | 0 |
| 17 | 14 | 8 | 18 | 0 | 0 | 1 |

The source proves the corresponding five-tuples of x,Q(4),a,b,c. It uses original physical equations, then an isolated scalar helper; no independent choice of carries replaces the actual functions.

## Predecessor coefficient 和 width boundary

The public predecessor profile supplies P(0)=10, P(1)=6 or15, P(2)=13, P(3)=9, 和 carry P(K-4)=0. Original symmetry excludes K=4, so K>=5 before the proof reads P(4). Growth fixes the actual successor width L=K+1; all U/T/R/Q column4 reads are therefore within their original widths.

The actual low carry of P at4 equals1. The original delayed digit from P(3), with high carry at K-4 equal to0, is9. Thus

```text
U(4) = (P(4)+1)%10 + 9.
```

The reflected P transition at4 also gives
`(P(4)+carry P(K-5))/10=0`,
hence P(4)<=9. Combining the exact emission with U(4)=15,16,or17 yields P(4)=5,6,or7 in the corresponding cases. The final theorem retains these correlations in a single six-tuple disjunction.

## Verification boundary

Both complete intended types are duplicated exactly in the imported audit. Its only printing commands are the two `#print axioms` commands; there is no standalone theorem print that would conflict with the existing strict axiom-output parser. The source uses documented core/Std tactics, contains no `by_contra`, 和 introduces no `sorry`, `admit`, `native_decide`, or custom axiom.

This remains a source-level necessary restriction. It does not establish that any case is realizable, exclude the full zero arm, assert actual196 ancestry, or claim a proof of P196. No original table or inverse census was rerun. The previous reviewed source modules 和 the current six-module native scope are unchanged. The earlier saved future-only checkpoint is superseded by this complete two-endpoint source.
