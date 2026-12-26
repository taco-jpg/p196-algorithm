# Odd-P centre: exact local fixture

Status: SOURCE_ONLY_UNCOMPILED. This is a local obstruction to a proposed centre argument, not a counterexample to original P196.

The P width is9. The inspected state index is5, the fixed point n-j+1=j for odd n=9. The initial P column vector is

    [10,9,9,6,8,6,9,9,10].

Every subsequent row is the literal original nextColumns result, with its width enlarged exactly when the original carry equals1. The saved ten rows have widths

    [9,10,10,10,10,10,11,11,12,12]

和 global carries

    [1,0,0,0,0,1,0,1,0,1].

All ten rows satisfy the original Admissible predicate: positive width, positive outer column, bound18, reflection symmetry, 和 even value at any single middle column. In particular, the single P middle column is8.

## Exact state table at index5

| Row | State (overflow, low, high, Int delay, started) |
|---|---|
| P | (1,0,0,8,true) |
| L | (0,1,1,-1,true) |
| K | (0,1,1,-1,true) |
| J | (0,0,0,-1,true) |
| I | (0,0,0,-1,true) |
| H | (1,1,1,0,true) |
| G | (0,0,0,-1,true) |
| F | (1,0,0,0,true) |
| E | (0,0,0,-1,true) |
| D | (1,1,0,7,true) |

The upper score is5*8+12+12=64, hence residue9. UpperGrowth, UpperResidue, 和 the complete existing ZeroFLowerProfile hold at index5. Every P..D current row fits there.

The current D column is0, so even the sampled current binary alternative holds. The complete D vector is

    [12,18,17,6,17,0,0,17,6,17,18,12].

Its outer value is12. The Lean conclusion explicitly includes qD(0)=12 和 failure of the global in-range binary-D predicate.

Therefore parity, the actual upper/lower centre states, all ten admissible rows, all nine actual maps, 和 a sampled current binary-D column do not by themselves exclude this odd-centre configuration. The original theorem's global binary-D condition is absent here. No original orbit history, R predecessor, H-prefix, UpperTrackedFirstSixteen predicate, or first-Sixteen exit is asserted.

## Lean certificate

The single public endpoint odd_centre_local_fixture has no premises. Its full0 audit repeats the complete conjunction 和 prints the qualified theorem's axioms.

The rows 和 expected states are literal finite definitions. Closed forall-Fin certificates cover all admissibility columns, all nine maps including newly grown outer columns, all current fits, 和 all ten full actual states. A short checked adapter converts the finite admissibility certificate to the original Nat-indexed Admissible predicate. The remaining profile 和 score conclusions reuse those exact state equalities.

The source uses ordinary decide on closed finite goals, omega for index arithmetic, 和 the existing public definitions. There is no native_decide, sorry, admit, new axiom, private constant lookup, provider edit, resource increase, or accepted-proof replay. Compilation 和 the axiom audit remain pending; the separate JavaScript calculation is independent exact single-fixture evidence, not a native Lean receipt.
