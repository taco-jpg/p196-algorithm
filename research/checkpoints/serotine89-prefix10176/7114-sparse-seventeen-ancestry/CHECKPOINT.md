# Sparse Q3=17 ancestry: exact physical checkpoint

Status: SOURCE_ONLY_UNCOMPILED. Complete source 和 expanded expected-type audit exist. No native Lean/checker execution, seed search, external publication, or active-gate mutation was performed in this lane. Publication 和 any later native gate belong to root.

## Exact contract

Module P196.Prefix10176.SparseSeventeenAncestry exports one theorem, physical_sparse_ancestor_fifth_cases. Its30 named binders retain A,B,C,D,E,F,Q; L>=5; Admissible L A; all six consecutive PhysicalStep edges; clock010010; supplied earlier head branches; C31016,D7114,E1439,F5813,Q10176; C3=18 和 Q3=17. Widths are L,L,L+1,L+1,L+1,L+2,L+2.

The earlier head disjunction is exactly A639/B1279, A6314/B1279, or A689/B121618. No preceding row before A is introduced. Admissibility of B 和 C is obtained through the same first two physical edges. The Fifth theorem is applied to the same C,D,E,F,Q functions, using Q3=17 to supply its explicit four-value premise. Its case table then gives C4=14 or16.

Direct imports: P196.Prefix10176.FifthChain7114 和 P196.Prefix10176.RemainingPredecessorFourth. The former source is frozen but this checkpoint makes no claim about its pending native acceptance; the latter is accepted at run51679364195. GrowingPredecessorFourth is available transitively 和 its exact verified endpoints are reused.

## Original fifth-column bindings

Put T=A4,S=B4,X=C4,a=carry A(L-5),b=carry B(L-5),e=carry B(L-4). L>=5 guards every fifth physical query, including overlapping reflected cuts. The physical consumer derives

```
carry A(L-4) = (T+a)/10
B4 = (T+carry A4)%10 + (T+a)%10
e = (S+b)/10
C4 = (S+carry B4)%10 + (B3+e)%10.
```

All carries remain the original recursively computed values; no scalar witness is independently chosen. Bounds on T,S,a,b,e come from the same A/B admissibility.

For B1279, the accepted fourth theorem supplies B3=9 和 e=0. Its low carry at4 is0, giving X=S%10+9 和 0=(S+b)/10. Thus (S,X)=(5,14) or(7,16).

For B121618, the accepted A689 table supplies B3=18 和 low carry B3=1. Hence low carry B4=1. The actual quotient e=(S+b)/10 remains attached to the growth expression X=(S+1)%10+(18+e)%10. The resulting (S,X,e) cases are (5,14,0),(7,16,0),(14,14,1),(16,16,1).

## Branch-linked conclusion

| Earlier head | A3 | carry A(L-4) | (A4,B4,C4) | carry A(L-5) | carry B(L-4) |
|---|---:|---:|---|---:|---:|
| A639/B1279 | 9 | 1 | (12,5,14) or(13,7,16) | 1 | 0 |
| A639/B1279 | 14 | 1 | (12,5,14) or(13,7,16) | 0 | 0 |
| A6314/B1279 | 14 | 0 | (2,5,14) or(3,7,16) | 0 | 0 |
| A689/B121618 | 9 | 0 | (2,5,14) or(3,7,16) | 1 | 0 |
| A689/B121618 | 9 | 0 | (7,14,14) or(8,16,16) | 0 | 1 |

Consequently A639 contributes A4 in{12,13}, A6314 contributes{2,3}, 和 A689 contributes{2,3,7,8}. The source retains the stronger matched triples 和 actual carry values, not just the union of possible A4 values. The independent scalar fragment records all six arithmetic helper proofs. The main source inlines them privately; there is no scalar endpoint credit or separate native gate.

The accepted first-12 control has Q3=9 和 therefore does not obstruct an exclusion of this Q3=17 branch. Root/18 own a separate prospective Q4-to-future exclusion. If that excludes the whole branch, this file remains a necessary-condition checkpoint; it must not be presented as a competing exclusion or extended without coordination.

## Verification boundary

The single audit example reproduces the full30-binder theorem type 和 branch-linked conclusion, directly applying every named binder to the fully qualified endpoint. The axiom query names the same endpoint. No sorry, admit, custom axiom, native_decide, or dependency reproof occurs. Source status remains uncompiled until the separately coordinated strict compile, official same-object replay, 和 imported expected-type/axiom audit succeed. Independent physical adapter review returned PASS_STATIC_CONTRACT on the exact source/audit pins. The separate Fifth dependency received a two-body arithmetic repair without changing its public statement; no Sparse source change was required.
