# Fifth-column attachment to the same p0bc11 history

Status: SOURCE_ONLY_UNCOMPILED. No Lean run, object, replay, provider restoration, or acceptance is claimed.

## Exact new conclusion

For the actual input prefix `[15,0,6,17,2+u+9*f]`, with `u<2`, `f<2`, and own width `6≤n`, the attachment retains the original SAME witnesses `e,z,x,y,v,R`. Its expanded predicate is the entire old predicate body followed by exactly four fields:

```lean
6≤R ∧
carry (columnSum z R) (R-4)<2 ∧
columnSum v R 4=carry (columnSum z R) (R-4) ∧
columnSum v R 4≤1
```

The public `fifteen_zero_six_seventeen_fifth_of_history` consumes an already supplied original history. The public actual-row wrapper obtains that history from the original ancestry theorem exactly once. Neither theorem constructs a different predecessor chain.

## Physical scalar propagation

The retained source prefixes give the fourth cuts directly. In the five predecessor rows, the low carry after four columns is respectively `1,0,1,0,0`. At the four nongrowing edges, their exact fourth output cells fix the far fourth carry to `1,0,0,0` for `e,x,y,v`. The growing row's far carry is the actual bit `r=carry(columnSum z R)(R-4)`.

The fifth growing emission retains the actual next far carry `k=carry(columnSum z R)(R-5)`, with both values allowed, and uses both equations:
`E=Z%10+(8+r)%10` and `r=(Z+k)/10`.
The other four fifth cells use the unchanged accepted NgCell definition, including both the forward quotient, reverse quotient, and full integer balance. No neutral-nine alternative is silently dropped; its original history remains literal.

The original-equation check yields these eight parameter rows. Every row admits both values of the final bit k in the local relation, giving16 retained scalar fibers. This is a local consistency calculation, not an actual-orbit or full-width occurrence claim.

| u | f | r | Current fifth | e fifth | z fifth | x fifth | y fifth | v fifth |
|---|---|---|---|---|---|---|---|---|---|
| 0 | 0 | 0 | 2 | 10 | 2 | 0 | 0 | 0 |
| 0 | 0 | 1 | 2 | 10 | 11 | 5 | 2 | 1 |
| 0 | 1 | 0 | 11 | 15 | 7 | 3 | 1 | 0 |
| 0 | 1 | 1 | 11 | 15 | 16 | 7 | 3 | 1 |
| 1 | 0 | 0 | 3 | 11 | 3 | 1 | 0 | 0 |
| 1 | 0 | 1 | 3 | 11 | 12 | 5 | 2 | 1 |
| 1 | 1 | 0 | 12 | 15 | 7 | 3 | 1 | 0 |
| 1 | 1 | 1 | 12 | 15 | 16 | 7 | 3 | 1 |

In particular, the current fifth12 correctly gives e fifth15. The final fifth is r in every row.

## Width and witness linkage

The old history already gives `5≤R`. If R=5, reflection in the SAME final row identifies its second and fourth sums, contradicting the retained values1 and3. Thus `6≤R`; no new caller width guard is imposed. The old `5≤t`, every consecutive clock, every admissibility statement, all five complete maps, all width equalities, and modes0/1/0/0/0 remain unchanged.

## Dependency and verification scope

The plan retains all124 inherited provider records literally, including their original historical qualifications. The c72 G15 draft and selected6c635 ancestry draft remain pending with null objects. The new closure has127 project nodes and195 project import edges; standard Lean/Std roots are listed separately. Two literal theorem audits and one expanded predicate audit are provided, along with a separate imported axiom audit.

Actual author validation executed472 metadata/source/equation checks with0 remaining failures. A pre-native proof-tactic cleanup and the initial341/4 graph-schema check are preserved. The latter distinguished the inherited graph's explicit standard-import labels from its project-only counts; the new target's Lean edge was added to match its literal imports. No compiler failure is asserted for either preparation correction.
