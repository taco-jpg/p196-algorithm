# Noncancellative matrix-unit chase over the chronological square monoid

This checkpoint uses the same original physical source/target squares and true Bad paths as the neighboring chronological-physical-edge-group presentation, but does NOT use inverses or cancellation. The representation is a matrix-unit semigroup with absorbing zero and an adjoined global identity. The unrestricted finite color count is inferred from equality constraints, not selected by a dimension sweep.

## Representation and exact chase

Each of the twelve designated true head potential generators maps to the identity. Every other generator maps either to zero or to one matrix unit E_(a,b), with colors a,b in an arbitrary finite set. Multiplication is E_(a,b) E_(c,d)=E_(a,d) if b=c, and zero otherwise. This is associative, noncancellative, and can be viewed as the monoid of matrix units over a finite color set with zero and adjoined identity.

Use the original positive square relations X_source V_right = V_left X_target, actual terminal relations T_source=V_end X_extra T_target, and the Bad graph potentials W_left X=W_right, W_end T=0. These positive relations guarantee actual row-word equality over every complete real reverse-add transition by multiplying the squares, with no cancellation. Every Bad word is zero by the Bad potential relations. Therefore a physically valid positive row with nonzero monoid product would prove a real finite Lychrel seed.

To require a product to be nonzero, mark all its nonidentity factors as nonzero and equate each consecutive right/left endpoint. The product's outer endpoints are those of its first and last factor. Initially every nondesignated generator is unmarked, with distinct endpoint colors. Whenever either side of an equality is forced nonzero, require the other side nonzero and equate their outer endpoints. A forced nonzero Bad-zero relation is a conflict. The operations are monotone: they only add marks or merge endpoint colors. They are necessary for every proposed matrix-unit assignment extending the initial requirements. If the chase closes without conflict, assign unmarked generators to zero, and marked generators to their matrix units on the quotient endpoint colors. Every equality then has both products zero or both nonzero with identical outer endpoints, so it is a concrete exact model. This is therefore a decision procedure for the specified representation with a required nonzero product, for any finite color set (indeed any color set).

The genuine source row graph is exactly that of the positive nonempty folded words in the preceding group checkpoint. Width is at least two, first raw sum positive, carry cuts full and terminal genuine. First test each of the 44 possible genuine terminal generators as nonzero; retain those whose individual chases close. Next, start at each true head and extend a genuine ordinary row path, requiring its product nonzero. A physical extension adds its generator mark and the one adjacent endpoint equality, then runs the chase. A true terminal extension does the same with its actual terminal generator. If any terminal extension closes, reconstruct and check the actual finite decimal seed.

For a fixed current phase/cut and last generator, the closure state consists of the nonzero marks and canonical endpoint equivalence classes. Reaching the same such state by another prefix does not alter any possible future extension: the earlier chosen prefix is already nonzero, and future marks/unions cannot destroy this. Thus this exact finite-state memoization is valid at all widths and all row lengths.

## Efficient exact worklist

The first implementation used full equation rescans and hit the prescribed 20-million equation-evaluation cap (UNKNOWN; not a negative result). The final implementation keeps the same cap and same search but indexes each equation by its incident generators. A newly marked generator queues its incident equations. When two endpoint classes merge, every newly true equality of endpoints uses one member of each former class, so queuing equations incident to the smaller old class suffices to catch every affected product predicate. Outer endpoint equalities that already held remain true. Copies are previously closed states with only the new marks/unions queued by the extension. This event-driven worklist is therefore exactly the same monotone fixed point as the full-pass implementation, without rescanning unrelated equations. The independent model check compares the two products of each equality whenever a positive model is returned.

## Complete result

The exact underlying presentation has 1122 variable generators, 12 designated true-head identities, and 14078 remaining positive relations. All 44 genuine terminal-only chases are individually live, so terminal survival alone says nothing about a finite seed.

The exact indexed all-width row search completes:
- 380 expanded row states, all 380 queued states exhausted;
- 8294 chase calls;
- 2,113,275 equation evaluations;
- 1034 dead branches;
- no actual nonzero complete row and no witness.

No resource cap is hit in this final run. Thus every genuine complete positive row is zero in every representation of the specified matrix-unit/zero kind satisfying these chronological and Bad relations. In particular, the unbounded finite color set is not enough for this representation to distinguish a decimal Lychrel seed. This does not exclude other noncancellative monoids (for example, more general compatibility multiplication), extra phase/spatial labels, or other exact invariants. No all-time safety or Lychrel existence follows. This is an exact finite JavaScript certificate with actual physical carries and centers, not a Lean kernel theorem.
