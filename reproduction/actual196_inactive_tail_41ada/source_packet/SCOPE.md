# Original folded-DFA inactive-tail canonicalization

Status: source preparation, not compiled or kernel accepted. Claim: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8051334758 .

One new module exports fourteen proposed endpoints. It imports the fifty exact existing accepted modules recorded in `import_inventory.json`; no old module is a verification target. The working source is `lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTail.lean`.

For an existing `ReachableNormal M K`, the construction keeps N states and the same unknown cutoff K. It changes only inactive valid-letter transitions to state0 and inactive final flags to false. Active transitions and final flags stay exact. The proof comparison is restricted to pair letters below19; arbitrary optional centers remain permitted. It does not claim all-raw-Word equivalence for the total Nat transition alphabet.

Original `Admissible` folds have valid pair letters. The existing `admissible_next` theorem supplies the same property for the actual successor fold, permitting exact original `Closed` and `Safe` transport. Native anchors, the reachable normal form, and the same old prefix-seen assignment are preserved. The final existence equivalence retains original Closed/Safe/actual196 seed premises.

The native forms are `active(q) OR transition(q,a,0)` and `active(q) OR NOT final(q,c)`. They constrain redundant choices only in the unreachable tail. No new native query, invariant witness, numerical state bound or P196 verdict is asserted. Frozen36 and all completed constructors remain unchanged.

The harness is a three-edit derivation of the reviewed bridge compile harness. It has not run. First compilation, official same-object replay and fresh endpoint audits remain pending independent source and execution-boundary review.

The immutable source body in this packet is `sources/P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTail.lean.txt`.
