# Zero-arm high-second chain obstructions

Status: complete Lean proof sources and complete imported audits are prepared in memory during the GitHub quota pause. They are not compiled, independently accepted, or yet remotely published. The earlier dependency ZeroArmIncomingObstructions is remotely sealed but also native pending.

## First chain: [10,13,5,11]

At actual widthW>=5, all three immediately preceding steps are forced nongrowing:
[10,13,5,11] <- [5,6,12,15] <- [2,13,5,17] <- [1,6,12,18].
Each canonical witness is obtained from the immediately later actual row. Each width equality follows from the actual nextWidth join and proven nongrowth. The final row contradicts the dependency's actual [1,6,12] fourth<=17 bound. Growing alternatives are excluded explicitly, not omitted.

This yields c<=b for an actual [10,13,5+9b,2+9c] with binary b,c.

## Second chain: [10,13,14], regardless of fourth

An incoming [1,6,14,U] must be growing. Its second source column is5+9a. The third-output14 and reflected carry equation force the reflected contribution to the fourth output to be at least8; hence U>=8. This is retained as a full actual theorem.

For any actual [10,13,14] row, the first predecessor starts[5,6,17]. Its reflected carry at L-3 is0, so high_transition directly forces its fourth<=9, without using the original fourth at all. Its next actual nongrowing predecessor starts[2,13,8] with fourth<=4. The third starts[1,6,14] with fourth<=1, contradicting the just-proved lower bound8.

Thus the entire actual prefix[10,13,14] is excluded at width>=5. The previous fourth4/9 boundary is not collapsed; inequalities retain both possibilities and suffice for the contradiction.

## Correlated high-second consequence

For the actual zero-arm family[10,13,5+9b,2j+9c], with binary j,b,c and the already-retained j0=>c<=b condition, the second chain forces b=0. If j=0, the retained relation forces c=0. If j=1, the first chain's c<=b selector forces c=0. The final complete theorem states b=c=0 on this same actual row.

## Remaining verification

All five endpoints have full imported examples and #print axioms commands. Twelve standard private utility declarations are literal reuse. Fixed scalar cells are direct omega proofs, not enumeration. Publish the actual core, bind all four complete type maps to that commit, obtain a genuine source review, and run strict compile/replay/audit together with the source-only dependency. The conjecture remains undecided.
