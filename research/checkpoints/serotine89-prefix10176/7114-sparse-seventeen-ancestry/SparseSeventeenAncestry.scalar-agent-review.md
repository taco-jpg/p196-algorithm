# Independent static adapter review

Verdict: PASS_STATIC_CONTRACT. No concrete elaboration or specification blocker identified. No Lean/checker invocation, external write, source edit, or proof-acceptance claim. The six scalar proofs were reused without reproof.

| Reviewed artifact | Bytes | SHA256 |
|---|---:|---|
| SparseSeventeenAncestry.lean.txt | 16580 | 69b70e570a8f5771d143b8085b9c7dbc82166d3edf077d27babe0d0e94290900 |
| SparseSeventeenAncestry.expected-audit.lean.txt | 3194 | b4c202592fe76b37650cfcd7469e8286301eb1853a93065f37fdfc8043e04121 |

## Actual-row binding 和 widths

All six PhysicalStep edges share the declared A,B,C,D,E,F,Q functions: A→B at L,L; B→C at L,L+1; C→D 和 D→E at L+1,L+1; E→F at L+1,L+2; F→Q at L+2,L+2. Admissibility propagates A→B→C before the Fifth call. Its W=L+1 specialization matches the later widths because (L+1)+1 is definitionally equal to L+2.

The explicit L≥5 premise puts index4 inside A 和 B. It also supplies every carry-bound guard. High quotients at index4 correctly read output cut L-4 和 input cut L-5. The A→B nongrowth emission uses A4 和 inlet carry A(L-5). The B→C growth emission at input3/output4 uses B4's low carry 和 B3's reflected inlet carry B(L-4). No reflected halves are assumed disjoint; L=5 retains the original cut0.

## Imported contracts 和 projections

The exact Fifth source62e17aa6, Growing source0ed32f21, 和 Remaining source9d0d3f2c theorem headers were inspected. The Q3=17 premise is injected into the correct third alternative of the Fifth set. Its five output alternatives are then reduced using C3=18 和 Q3=17, leaving precisely C4=14 or16.

Growing's projection hg.2.2.1 is C3=B3+9; hg.2.2.2.2 is the B3=9 implication fixing carry B(L-4)=0. Both uses match the actual imported tuple. The A639 和 A6314 consumers extract the last surviving C3=18 cases in the respective branch tables. The A689 decomposition preserves all five leading fields before its case disjunction, including the imported carry B3=1. Its last case correctly supplies A3=9,B3=18,carry A(L-4)=0.

The scalar calls use exactly the requested argument order. Their quotients 和 emissions are instantiated with the original A/B functions, not independent carry witnesses. The final branch joins compare the same B4 in both scalar conclusions, preserving the A4/B4/C4 triples 和 inward-cut correlations.

## Complete expected type

Exactly one public theorem occurs. Its full proposition 和 the audit example are identical after whitespace normalization. The audit directly applies the fully qualified endpoint with all30 binders, in order, without omissions or unrelated witnesses. Its axiom query names that same endpoint. Source namespace boundaries 和 the two direct imports match the intended module.

The result is a conditional necessary classification. No predecessor before A or realizability of any branch is introduced. A separate later obstruction could make a continuation empty without changing this finite conditional contract.

The remaining acceptance boundary is the actual strict compile, same-object replay, imported expected-type/axiom audit, 和 dependency evidence. This review did not execute or certify those stages.
