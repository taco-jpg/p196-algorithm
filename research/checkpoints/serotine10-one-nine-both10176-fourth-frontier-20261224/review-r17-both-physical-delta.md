# Both actual 10176 frontier: physical/time delta review

**SOURCE/API REVIEW PASS** for source `e40398e3f2dc8e5f5d4b52142038d7554e1051ecb817e3665c6746a12ef1392a` (11830 bytes), immutable source carrier `a94178ad08127a49a0ac5a8b994d3a3546ccf9c5`. The four theorems remain uncompiled. This review performs no Lean invocation, kernel replay, scalar enumeration, or proof rebuild.

## Exact original rows 和 branch selection

The accepted original `canonical_after_four_exact_history` statement was read from the unchanged source `dcfe4ba0c87a55aa6b828dc81b7d3b6f2b8835c2584915c69b22f5da2c98108f`. Its call uses time `u = t-3`, seed196, rows `g,r,f,d,c`, widths `W,R,F,D,C`, 和 their supplied canonical witnesses. Since `9 ≤ t`, the original four-step history bound is available. The six existing time rewrites identify those rows with `t-3,t-4,t-5,t-6,t-7,t-8,t-9`; none selects a separate inverse history.

The returned final disjunction has actual `Prefix d D 7 1 9` or `Prefix d D 7 1 14`. In each arm, projection `.2.1.2.2.2` reads the third paired coefficient of the same supplied row `d`. The new result explicitly retains that equality as its tag. The old conditional premise `columnSum d D 2 = 9` is removed from the universal conclusion, with both derived alternatives preserved.

## Original consumer argument identities

The9 arm passes the original seven rows `g,r,f,d,c,b,a`, widths `W,R,F,D,C,B,A`, into the unchanged719 consumer. Its output uses the same five paired rows `c,d,f,r,g` 和 the literal next row `nextColumns (columnSum g W) W`.

The14 arm passes only `g,r,f,d,c` 和 `W,R,F,D,C` into the unchanged592c7114 consumer. Its complete `JoinedFourth` receives rows `c,d,f,r,g,nextColumns(g)` 和 widths `C,D,F,R,W`, matching the original `L0,L1,L2,L3,L4` result exactly. In particular, the earlier nongrowing widths 和 the later growing widths remain explicit in the imported predicate. No width is silently identified before that predicate derives its equalities.

Both arms receive the same terminal growth, same three actual later zero carries, same post second coefficient9, 和 `Palindrome (orbit 196 (t-3+4))` transported from the original `t+1` hypothesis. The new exact-history call has no future-label-set or additional branch premise.

## Unchanged global scope

The complete finite supplied-`e` transport, including `L=W+1` 和 every coefficient below `L`, is byte-identical to the previously reviewed568b implementation. The private three-carry bridge is byte-identical. After the intended symbol renaming 和 comment removal, the complete previous-record structure 和 every global wrapper are identical. All earlier111000, k1/k2/k4, A, B, 和 other incoming branches remain present.

The saved audit contains the explicit tagged predicate expansion, preservation of the previous record, 和 all four theorem examples. This review checks those bodies as source; their actual elaboration remains a separate required gate.

## Reproducible data-only check

`review-r17-both-physical-delta.py` hashes the exact source/audit/original APIs, compares the unchanged transport 和 wrappers, 和 checks the literal row/width/projection bindings. Its actual receipt records the assertion count 和 zero native invocations. The original conditional719 source is preserved. Neither branch emptiness nor the original196 conjecture is established here.
