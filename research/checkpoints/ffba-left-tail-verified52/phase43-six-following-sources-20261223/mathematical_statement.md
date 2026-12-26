# Actual phase43 second6: complete same-word sources

Status: source-only. The three new endpoints have static source/API checks; native compile, kernel replay 和 in-module audit acceptance remain pending.

## Exact premises 和 retained producer

The physical theorem keeps the accepted585 producer premises:
- `ReturningLeftCap 0 Q`;
- `(Q 37).tail.headD 0=6`;
- `(Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6`;
- the new branch premise `(Q 43).tail.headD 0=6`.

Its conclusion starts with the entire prior accepted585 result: `Head12CompleteTrace Q`, `FortyThreeSixSourceTrace Q`, 和 the actual `FiveSixSecondRows` relation. It also retains `FiftyHeadTrace Q` 和 `FortySevenPortTrace Q`.

The accepted six-row producer selects its actual row
`(Q39.second, exit Q39.tail.tail.reverse1, Q41.second, exit Q41.tail.tail.reverse1, Q43.second)=(6,0,6,1,6)`.
There is no separate choice of a carry.

## Same full words

The new physical relation exposes actual suffixes A, B, C, N, L 和 U:

| Actual word | Complete identity |
|---|---|
| Q39 | 11::6::A |
| Q40 | 2::13::B |
| Q41 | 10::6::C |
| Q42 | 1::14::N |
| Q43 | 6::6::L |
| Q44 | 12::aligned (6::L) 0 0 |
| Q45 | 8::U |
| Q46 | aligned U 0 1 ++ [14] |
| Q47 | phase46Prefix (aligned U 0 1) |

B is aligned A 0 1; N is aligned C 0 1. The actual outlets are A.reverse inlet1 outlet0, C.reverse inlet1 outlet1, 和 C.forward inlet0 outlet1.

The exact complete equations remain:
`phase40Prefix (2::13::B)=(10::6::C)++[10]` 和
`phase42Prefix (1::14::N)=(6::6::L)++[4]`.
The raw endpoint removes only the displayed prefix cells, retaining both terminal equations as `phase40AfterThirteen B=C++[10]` 和 `phase42AfterFourteen N=L++[4]`.

## Earlier source restriction

The same C is nonempty with head a in 9..13. Write C=a::P, d=exitCarry P.reverse 1, N=n::D, r=exitCarry N.reverse 0, 和 l=L.headD 0. The exact relation is:

| Source condition | Correlated cells 和 carry |
|---|---|
| a=9 | d=1, n=9, l=4+r |
| 10≤a≤13 | n+20=2*a+d, r=0, l+15=2*a+d |

D is exactly aligned P (a/10) 1. The a=9 arm retains its true low inlet0. No inlet1 is substituted in that neutral arm. Both rows yield 4≤l≤12. Actual L.reverse0 outlet1 implies a≥12; actual L.reverse0 outlet0 implies a≤12.

B, C, N 和 L are nonempty. B=[] would make the complete residual [9], incompatible with terminal10. The length equalities retain B.length=C.length 和 N.length=L.length.

## Later source restriction

Let c=exitCarry L.reverse 0 和 M=aligned L 0 0. The full phase44 equation gives
`U=(6+c)::W`, with c≤1, 和 retains
`sixFollowingResidual M c=W++[16]`.

W.forward inlet0 outlet1 follows from the actual U.forward outlet1. Thus W is nonempty; the exact length equalities also make M 和 L nonempty. The U witnesses from the phase43 source 和 the accepted phase47-port supplier are identified by the SAME equation Q45=8::U before any port is transferred.

For c=1, U.head=7, so the accepted U7 following-port theorem supplies W.reverse inlet1 outlet0. The c=0 arm is retained without that extra outlet premise.

## Verification boundary

The packet binds 19 full exact supplier sources, 29 API contracts 和 3 private macro declarations/targets. The retained accepted583 core supplies the earlier source/object/import tuples. The separate accepted585 record is the exact published original compile/replay/audit metadata from commit0a9ff19b. Its raw receipt/result paths were not successfully fetched; that distinction is preserved.

The 220 author checks are source-text, identity, header, tuple 和 API checks. They do not execute Lean, a checker, a proof, an accepted object or a numerical census. No whole K6 exclusion is asserted.
