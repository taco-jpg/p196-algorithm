# Exact next exit after every shortest X07 return

**LEAN-VERIFIED · base 10 · all original widths `h >= 3`.**

This package converts the final next-exit paragraph of
[`AgentY13FirstExitRepunitRigidity.md`](dynamics/repunit-quotients/repunit-quotient-three-step-return.md), Section 5,
and the three-addition-to-three-addition part of
[`AgentY13X07Renewal.md`](dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md), Section 6.
It imports the already verified universal three-addition classification from
[`PaperX07Rigidity.md`](PaperX07Rigidity.md).

## Exact statement and time convention

Write `L=10^(h-1)`, `m=h+1`, and `p(t)=11t(L-1)+110`.
Every actual three-addition return to a larger X07 guard has exponent `m`
and quotient `11L`. Beginning at that returned integer, the quotients are

| Additions after the return | Quotient | Status |
|---|---|---|
| 0 | `11L` | guarded |
| 1 | `p(1)` | guarded |
| 2 | `p(2)` | guarded |
| 3 | `p(4)` | guarded |
| 4 | `p(8)=88L+22` | guarded |
| 5 | `p(16)=176L-66` | first exit |

Each corresponding ordinary integer is `(10^m-1)` times its quotient.
All six integers are nonpalindromic. The last guarded input has complement
`A=10^m-p(8)`, and its actual padded mirror difference satisfies

`R_m(A)-A = 76L-67`, hence `(R_m(A)-A)%10=3`.

The universal three-addition theorem requires that difference to end in five.
Consequently the next exit cannot make a three-addition return to any larger
guard. The target quotient is arbitrary subject only to that actual guard.

`no_consecutive_three_returns` starts from an arbitrary actual guarded source,
its actual nonpalindromic exit, and an actual three-addition return. It concludes
that original time ten cannot be a guarded return to an exponent larger than
the first target exponent. This is the next exit's third addition: the first
return occurs at original time three, its last guarded input at time seven,
and its next exit at time eight.

## Proof and semantic bridge

The proof parameterizes `h=n+3` with unrestricted `n : Nat`. For every
`1<=t<=8`, it constructs the literal complement block with leading pair
`(9-t),(9-t)`, then `n` nines, then trailing digits `t-1,t`.
Padded block reversal proves

`R_(n+4)(10^(n+4)-p(t))+1=11t(10^(n+2)-1)`.

Numeric bounds establish the actual decimal length, so this becomes the
genuine quotient-step equality `quotientStep(p(t))=p(2t)`. The first transition
uses the exact padded reversal `R_(n+4)(89*10^(n+2))=98`.
The existing guarded-orbit theorem transfers the whole chain to ordinary
reverse-and-add. Guarded nonpalindromicity handles the first five integers;
the exact exit palindrome criterion handles the sixth. No row identity,
mirror difference, decimal length, or recurrence is assumed as a hypothesis.

## Files and registered endpoints

| Module | Role |
|---|---|
| `Blocks` | Literal complement blocks, reversal, and decimal-length bridge |
| `Quotients` | Actual scalar transitions, guard bounds, and first-exit timing |
| `Orbit` | Actual integer orbit, next-exit difference, nonpalindromicity, and no three-addition restart |
| `Main` | Every original width and composition with every actual prior three-addition return |

The registry contains four modules and twelve public endpoints. All modules
build under Lean 4.19.0 using the existing repository libraries. The public
theorem axiom reports contain only the permitted Lean axioms.

## Remaining source claims

This package does not claim the finite predecessor-prefix exclusions used to
rule out a doubling-family input after two guarded steps, the thirteen-step
backward exclusion for three-addition inputs, the preceding-return length
bound, or the doubling-to-either-return restriction. They are now independently formalized in
[PaperX07Predecessors](PaperX07Predecessors.md), including the literal borrow
semantics, actual necessary prefixes, symbolic inverse completeness, and
ordinary integer orbit connections from Renewal Sections 6–7.
[PaperX07PalindromicSources](PaperX07PalindromicSources.md) now supplies the
full arbitrary palindromic-count construction and extends those actual
nonrestart conclusions to every guarded realization of its signed word.
No repeatable all-time renewal or decimal Lychrel existence follows from this
finite exact transition theorem.
