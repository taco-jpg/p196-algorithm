# Original LEFT root pair-two third-cell restriction

For an original rotation-zero returning LEFT cap of width at least three, conditioned on the actual root penultimate coefficient being two, the actual root third coefficient lies in [0,7] or [10,16]. The conclusion excludes 8, 9, 17 and 18 only in that branch. The three opening edges 0-to1-to2-to3 and their coherent physical carries are retained. The checker wrapper uses the unchanged complete original row checker.

This is a necessary condition, not a cap construction or an exhaustion result. P196 remains undecided. No shorter row period or equal-lap premise is added. The exact source is subject to the repository's unchanged Lean compilation, official kernel replay and axiom gate before canonical publication.

## Exact source map 和 current verification

[The registry](../lean/registry.d/UniformLeftRootPairTwo.json) owns three endpoints in [RootPairTwo.lean](../lean/P196/UniformLeftRootThird/RootPairTwo.lean). `root_two_third_of_opening_edges` takes the three original `TwoTailStep` relations. `returning_left_rotation_zero_root_two_third` assumes exactly `ReturningLeftCap 0 Q`, `3 ≤ (Q 0).length` 和 `tail1 (Q 0) = 2`; the actual `tail0 (Q 0) = 2` follows from the existing root-domain theorem. `checked_left_rotation_zero_root_two_third` derives the same conclusion from `leftRowsB 0 rows = true` with the same width 和 branch condition.

The actual low carry entering each omitted prefix is `exitCarry (prefix3 (Q t)) (tableFrame t).lowIn`; it is not chosen independently. The source proves only the necessary root-third restriction in the pair-two branch. Other root pairs 和 rotations are not covered by this endpoint.

The exact source subsequently passed the original canonical gate at `3ba5c2c903d9b7de563205a02b98fd0303fc27ab`, run `51567404980`, job `159377381175`. Its combined changed-source scope is 11 modules 和 29 endpoint entries: OuterThird51 contributes two modules/two entries, the twenty-one-state packet eight/24, 和 this package one/three. All 11 selected modules received fresh official kernel replay. [Current verification](../docs/VERIFICATION.md#current-active-verification) binds the exact retained receipt separately from the whole-tree composition. The source-review/verification-pending wording above 和 [original intake checkpoint](../research/checkpoints/f86-root-pair-two-20261224/README.md) preserve the bootstrap stage; no cap witness or numerical exhaustion follows from the passed gate.
