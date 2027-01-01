# Return-coalescence rigidity of ordered group scores

**Verified obstruction to one invariant architecture, not a Lychrel result.**

At a genuine growth checkpoint write the unchanged numeric state as (11K), with its paired quotient alphabet: 0–9 are equal reflected digit pairs; 10 is low/high ((0,9)); 11 is ((9,0)). The two-growth offset `Return ... 2 ...` is the original repository definition.

The fourteen actual finite collision pairs in `GrowthGroupCollisions.lean` have explicit original decimal roots: a true G then F gives each source checkpoint (11K); the next true G and following addition give the same destination checkpoint for the two sources. The source paired words have the same true center, prefix and suffix and differ in just two adjacent paired letters. All numeric returns, root orbit equalities, root widths, and rooted numeric collisions are proved in Lean. The actual integer trajectories and folded symbols are in `collisions.json`.

In `GrowthGroupRigidity.lean`, let (G) be any group, not assumed finite or commutative. Assign a group element (X_i) to each paired symbol and score the word by the ordered product, optionally with arbitrary width/true-center correction. If an update of that score across every genuine rooted h=2 return is injective (allowed to depend on the two widths), same-target returns must have equal source scores. Cancelling the common contexts of the fourteen collisions gives:

```
4 9 = 9 4      4 10 = 9 4
0 5 = 5 0      0 5 = 5 11      10 5 = 5 0
4 0 = 11 4     4 5 = 9 11
4 1 = 11 5     0 6 = 5 1
4 2 = 11 6     0 7 = 5 2
4 3 = 11 7     0 8 = 5 3
4 4 = 8 10
```

Here juxtaposition means multiplication of the corresponding group elements, not decimal concatenation. These relations force a commuting pair (A,D) with (D^9=1), and the letter elements

```
X0=A, X1=A·D², X2=A·D⁴, X3=A·D⁶, X4=A·D⁸,
X5=A·D, X6=A·D³, X7=A·D⁵, X8=A·D⁷,
X9=X10=X11=A.
```

Thus the ordered product factors through the number of pairs and the ordinary digit mass modulo nine. In particular this architecture cannot retain extra noncommutative information about ordering or orientation.

The exact endpoint assumptions and conclusions are those of `rigid_of_transfer` and `mass_only_of_respects`. This does not exclude noninjective updates, position/history-dependent letter scores, arbitrary automata or nonregular invariants, and says nothing about existence of any decimal Lychrel seed.

Both source modules independently passed strict Lean 4.19.0 and official kernel replay with standard axioms only. Original definitions are unchanged; see dependency and verification manifests.
