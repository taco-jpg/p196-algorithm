# A stock-lattice criterion for an unbounded safe reverse-add component

This criterion is conditional; it does not exhibit the missing second physical stock relation.

Let (f:mathbb N_{>0}\tomathbb N_{>0}) be the original decimal reverse-add operation. Form the undirected graph with the edge ({n,f(n)}) only when (n) is not a palindrome. Assume all reverse-add operations in the statements below use the actual integers (not merely an unglued local trace).

## Component principle

If a vertex (n) eventually reaches a palindrome, define its terminal palindrome (P(n)) to be the first such iterate, including time zero. Across any safe edge, the two vertices either both terminate with the same first palindrome, or neither terminates. Indeed, the edge starts at a nonpalindrome and advances exactly one actual step. Therefore a component containing one terminating vertex contains only terminating vertices sharing one first palindrome (P). Since (f(n)>n) for every positive integer (n), each such vertex is at most (P). An unbounded component necessarily contains a positive decimal Lychrel seed; in fact every vertex of it is nonterminating.

In particular, a finite common-future certificate (f^a(n)=f^b(m)) with all rows strictly BEFORE the common endpoint nonpalindromic places (n,m) in the same component. If only the full folded words at the endpoints agree, apply one further original step to get equality of actual integers; then both endpoint rows must also be known nonpalindromic. This distinction is essential. Neither the relative times (a,b) nor the direction of either path need be favorable.

## Lattice certificate

Let a positive-integer family (N(z)), (z\in\mathbb N^d), have width
[
   \operatorname{width}(N(z))=L_0+\sum_i w_i z_i,
]
where (w_i\ge0) are fixed physical widths per stock cell. Suppose a finite list of exact stock bridges has increments (d_j\in\mathbb Z^d) and fixed coordinatewise thresholds (b_j\in\mathbb N^d). Specifically, for every (z\ge b_j) with (z+d_j\in\mathbb N^d), there are genuine finite safe common-future paths between (N(z)) and (N(z+d_j)). The lengths may depend on (z); a uniform time gain is not needed. The bridge can use an intermediate second family, provided both paths are complete actual safe sequences from the two displayed (N) words.

If there exist integers (a_j), positive or negative, such that
[
    v=\sum_j a_j d_j\ge0 \text{ coordinatewise},\qquad
    \sum_i w_i v_i>0,
]
then there is a decimal Lychrel seed.

**Proof.** Expand the coefficients (a_j) into one finite ordered list of signed increments (e_1,\ldots,e_s), each (d_j) or (-d_j). Let (u_0=0), (u_k=\sum_{i=1}^k e_i). Choose a finite vector (z_0\in\mathbb N^d) large enough in each coordinate that *every* (z_0+u_k\ge0), and the appropriate bridge threshold is met at every step: for (e_i=d_j) require (z_0+u_{i-1}\ge b_j); for (e_i=-d_j) require (z_0+u_i\ge b_j). Such a (z_0) exists because the list of inequalities is finite. (Explicitly, take the coordinatewise maximum of zero, all (-u_k), and the relevant (b_j-u_{i-1}) or (b_j-u_i).)

The ordered list is thus a finite undirected safe connection from (N(z_0)) to (N(z_0+v)). For a negative increment use the original certified bridge in reverse at its smaller argument; no inverse arithmetic is asserted. Since (v\ge0), every threshold stays satisfied at (z_0+t v+u_i) for every integer (t\ge0). Repeating the list connects **the same finite initial vertex** (N(z_0)) to each (N(z_0+t v)). Their widths grow without bound by the strict weighted inequality. The component principle proves that (N(z_0)) is nonterminating. ∎

A finite union of threshold domains can likewise be handled by choosing one fixed valid domain along the ordered list. An arbitrary finite contact guard cannot be replaced by a coordinatewise lower threshold without proof. Independent stock pumps used to represent bridges must preserve the complete original physical carry, true center and nonpalindromicity across both paths.

## Exact current application boundary

The existing nested timer [genealogy](../nested-nine-boundary-crossover/) and the 24-clock protected (N) drift have stock order (9,18,9,0,9,18,9,0), physical per-cell weights2, and signed vector
[
  d_1=(6,-6,6,-6,6,-6,6,-3).
]
Its forward use increases width by6 while depleting all four extreme reservoirs. Its reverse use decreases width by6 while depleting all four nine reservoirs. No nonzero integer multiple is coordinatewise nonnegative. The known single affine (N\leftrightarrow S) five-pump common-future bridge adds no second independent (N\to N) translation; reversing and reapplying that same bridge cancels it. The short path does permit redistribution between two initial nine runs separated by a two-cell cap because both insertions reach the same final high run, but this does not yet change any coordinate of the (N)-to-(N) lattice. A **second exact feasible stock translation** whose subgroup with (d_1) contains a nonnegative weighted-positive vector would suffice. None is being claimed here.
