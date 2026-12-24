# Independent source/API review of maximal exterior nine runs

Result: SOURCE/API PASS. Native compilation, official replay 和 endpoint audit remain pending. The review performed zero native runs 和 zero source edits.

Exact reviewed source: Incoming1000MaximalNine.lean.txt, SHA256 dc139459c09f06438340569e641a517a32099286cfd094e5a1880aa326e94255, 6257 bytes, five public endpoints. Exact dependency hashes are recorded in maximal-review-r25.json.

The raw proof uses the actual boundary state5 at k+1 from incoming1000_nine_boundary. Its accepted outgoing mask has labels9,14,15,16,17, so the explicit next-coefficient-not9 hypothesis forces at least14. Under evenk, the original same-history alternating prefix puts q(k) in {1,10}. The exact original emission retains the reflected inlet at L-1-(k+1); its independently bounded coefficient is at most11. Those inequalities contradict one another.

The strict original source bound k+1<L is supplied by the earlier nonempty-core inequality2*(k+1)<L+1. It is stronger than the input post-width bound 和 is essential when calling next_eq_emission. The proof has this inequality in context. Reindexing the prefix throughi-1 is safe because every suchi satisfies1≤i≤k. No arbitrary carry inlet or new predecessor is selected.

The canonical wrapper uses canonical_incoming1000_iff in the correct direction, producing the literal post-growth full path from all four original carry decisions 和 the given fourth-output palindrome. closed_path_sound.2.2 is precisely the needed small coefficient row. The actual196 adapter keeps orbit196(t+4); the final theorem is its ordinary even-run contrapositive. Both original width parities 和 arbitrary untouched cores remain covered.

No blocking issue was found. This review does not claim compiler acceptance, first-hit minimality, actual occurrence of a configuration, or a resolution ofP196.
