# Zero-four shared past/future fourth column

Status: SOURCE_ONLY_UNCOMPILED. No Lean compiler, replay, imported audit, enumeration, inverse search, or native mathematical process has been run for this new module. The complete intended public type is repeated in the separate imported audit. The source uses no `sorry`, `admit`, custom axiom, or `native_decide`.

## One endpoint, SAME actual words

The public endpoint is
`P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth.same_word_past_future_fourth`.

The accepted Support definitions fix the rows:
`T = nextColumns U L`,
`R = nextColumns T L`,
`Q = nextColumns R L`.
The theorem retains the original admissibility of U, L >= 4, terminal carries of U/T/R equal to zero, Q(0) = 11, U(1) = 7, U(2) in {10,11}, Q(1) = 0, 和 Q(2) = 4.

Its future premises are the SAME literal Q future as the frozen necessary-filter theorem: Q grows to A of width L+1, A 和 B do not grow, 和 the actual third successor S satisfies S(2) <= 9. No independent future witness replaces Q, A, B, or S. No terminal-carry premise on S is added.

The conclusion includes the forced third-column profile:
`U(2)=10, T(2)=0, R(2)=1`,
with reflected carries at L-3 equal to `(0,0,1)`.
It also gives U(3) in {1,2,3}, together with one of these exact five-tuples:

| U(3) | Q(3) | carry U (L-4) | carry T (L-4) | carry R (L-4) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 9 | 1 | 1 | 1 |
| 2 | 5 | 1 | 0 | 1 |
| 3 | 9 | 0 | 0 | 1 |
| 3 | 14 | 1 | 1 | 0 |

Each table entry occurs in the public result as a literal tuple equality. The result is necessary; it does not assert realizability of each case.

## Dependencies 和 reuse

Only two direct imports are used.

1. The new, uncompiled `ZeroFourFutureFourth` source, SHA256 `75a148e136228b2f4884105334b6f77438fa024805ca46dab07e77d46fe7ac12`, supplies `shared_future_fourth`. The consumer applies it once to the actual `Q U L`, proving Q(3) in {5,9,14}. This dependency is pending native verification; its source review is not an acceptance receipt.
2. The accepted `OuterElevenSupport` source, SHA256 `5b3fce97f0485b9d0671730e112a797849a8d173bfbb0bb7f336141b44171b9f`, Git blob `43ff575884599b80f003ea4a2bb0412d2df5c6fd`, supplies `T`, `R`, `Q`, `outer_chain`, `second_column_data`, 和 `third_column_data`.

The Support import supplies the existing Foundation APIs transitively. Foundation source SHA256 is `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. The proof uses `NormalizationBridge.admissible_next`, `carry_bounded`, `folded_carry_transition`, 和 `folded_emission_no_overflow`; it does not reproduce those results.

## Exact shared-column argument

The public second-column data give the actual values b = T(1), c = R(1), 和 actual reflected carry bits h, k, j at L-2:
`b = 7%10 + (7+h)%10`,
`c = b%10 + (b+k)%10`,
`(c+j)/10 = 1`,
`0 = c%10 + (c+j)%10`.
The original coefficient bound c <= 18 和 carry bounds force
`b=15, c=10, h=1, k=0, j=0`.
The first private scalar helper performs only this arithmetic; all its inputs are obtained from Support for the SAME U/T/R/Q.

At column 2, Support supplies the actual reflected quotient relations 和 emissions. Substituting U(1)=7, T(1)=15, R(1)=10 reduces the low quotient terms to 0, 1, 1. The original assumption U(2)=10 or 11 和 Q(2)=4 force
`U(2)=10, T(2)=0, R(2)=1`,
with actual reflected carry bits at L-3 equal to `(0,0,1)`.

The original carry recursion, starting from the low carries at 1 supplied by `outer_chain`, then gives actual low carries at 3 equal to `(1,0,0)`.

For column 3, write
`x=U(3), y=T(3), z=R(3)`
和
`a=carry U (L-4), b=carry T (L-4), c=carry R (L-4)`.
These are abbreviations for existing quantities, not new witnesses. The original reflected carry transitions 和 nongrowth emission identities give exactly:

```text
(x+a)/10 = 0
y = (x+1)%10 + (x+a)%10
(y+b)/10 = 0
z = y%10 + (y+b)%10
(z+c)/10 = 1
Q(3) = z%10 + (z+c)%10
a,b,c <= 1
```

The future theorem restricts Q(3) to 5, 9, or 14. The remaining private arithmetic helper yields the four literal tuples. It explicitly splits this three-value conclusion. The quotient equations first restrict x <= 9; the x=9 case contradicts the three allowed outputs. Thus x <= 8, so y = 2*x+1+a 和 z = 2*y+b. Q(3)=5 gives the second tuple; Q(3)=9 gives the first or third tuple; Q(3)=14 gives the fourth tuple.

## Width boundary 和 scope

No fresh distinctness hypothesis is introduced for reflected indices. The only new index fact is L-1-3 = L-4 under L >= 4, with column 3 < L. The same accepted formulas apply at L=4, retaining any coincidences between low 和 reflected positions. The theorem does not treat those carries as independent variables in the physical application: every scalar argument is filled with the same original carry function at its actual index.

The four cases agree with the previously saved four surviving old rows, but that table is neither imported nor executed nor used as proof. No old 2393-row enumeration, inverse computation, zero-seven classification, ancestry result, or arbitrary zero-arm exclusion is claimed. This new consumer remains outside the frozen two-module ZeroFour source package 和 outside any active native gate.
