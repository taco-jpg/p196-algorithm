# All saved-centre residue query

The numerical query exhausts all 73533 reachable augmented states and 104404 augmented transitions over exactly the saved 16055 physical nodes and 25526 edges. All saved nodes were tested for exact odd-centre closure. The four closing nodes are 9700/9724 (centre digit1) and 9762/9794 (centre digit5). Every reachable occurrence of these nodes has source-pair length12, hence m=10; none satisfies m>=12. The physical graph is still open.

One saved path to node9762 has normalized residue6 and centre digit5, so its source is divisible by11. Its seed is 2080092000705690099996989, first palindrome is at13, m=10, and the 14 residues modulo9 are [8,7,5,1,2,4,8,7,5,1,2,4,8,7]. It joins the earlier complete control at time5. BTwelfthResidueZeroControl.lean.txt supplies nine complete pending endpoints, computing only the first five new transitions and transporting the later tail.

BTwelfthResidueSignature.lean.txt is copied unchanged from c7c6933808b534e62a17a2d67194c8562d2a96c8 and states the exact accumulator and centre test used by this query. All sources remain pending native verification. The exhaustive finite data are a candidate certificate: the saved-graph transition closure, parent reachability and four exact closure classifications have been evaluated numerically, but their concrete Lean certificate proof is not claimed. There are no new axioms, sorry or admit declarations in the pending source.

The raw snapshot preserves every augmented state, parent, transition, processed node, frontier and exact script/command/log. The query called no ordinary next12/feed expansion and added no physical graph edge. The original finite graph remains open, so this result does not exclude the twelfth branch in P196.
