# First J six-column target membership
Status: SOURCE_ONLY_UNCOMPILED. One author comparison passed184 checks/14 findings; source/audit unchanged.

The public theorem global_not_nine_fifteen_sixteen_first_j_six_targets keeps all original8 callers 和 the whole ec30e286 result. The new ActualFirstJSixTargetChain keeps the same14 witnesses 和 all58 previous chain fields, then appends only:
```lean
(wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →
      wordPrefix (columnSum x B) 6 ∈ FirstJSixColumnPredecessors.frontierTargets)
```

The first disjunct of ThreeFourthCarryProfile contains I=[13,7,8,2,9], J=[6,13,13,10,14], the existing front/reflected carry words, 和 J5<=9. A private full3 helper unfolds only wordPrefix/segment, producing the same six-column list [6,13,13,10,14,J5]. The Nat bound gives exactly the interval0..9. Those ten literal targets agree with frontierTargets from the saved Root table.

A private full5 helper consumes the whole retained three-arm profile. The first arm supplies the prefix/bound. In the two other arms, only the local first-I antecedent contradicts the retained I prefix. The original theorem still retains all three arms; no first-arm exclusion or occurrence is asserted.

The actual proof returns the same14 witnesses and59 facts, reusing all58 old facts verbatim. Canonical J at (t-6)-7, B>=25, all predecessor maps, the terminal-zero fact, width equality, the three-pair relation, and all following carry freedoms remain intact. No current or following carry is fixed by the new field.

Author comparison checks the full8 type/audit, exact whole-parent/header and chain inverses, all25 proof-call operands plus8 audit operands, the first-profile projections, literal ten target rows, and complete existential constructors. It does not evaluate prefixPredecessors, checked_rows, an orbit, or a rank certificate.

The exact parent536/9 independent binding is reused separately. Root's table is consumed through its target definitions only; this packet does not review or compile its inverse-row certificate. Native/independent target review remain pending.
