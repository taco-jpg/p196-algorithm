# Chronological physical edge group: complete universal collapse on genuine row words

This is a scoped **noncommutative group-invariant obstruction**, not a Lychrel proof or general DFA impossibility. It is stronger than merely testing abelian charges in this particular representation.

## Physical square group

A folded ordinary cell has raw pair sum q in 0..18, incoming cut (l,h), outgoing cut (l',h'), with binary carries and actual emitted digits

    d=q+l-10l',  e=q+h'-10h

both in 0..9. The head cut is (0,g), where g is the real overflow bit. At an even terminal the two carry bits are equal. At an odd terminal a raw center c=2a in {0,2,...,18} is admissible exactly when h=floor((c+l)/10), emitting center digit c+l-10h.

Take horizontal group generators X indexed by source overflow g, source width parity p, first-cell flag, source cut, raw q, and destination cut. Take terminal generators T indexed by g,p, terminal cut, and true center (none for even). The row word is the product of its ordinary generators followed by its terminal generator. Restrict to positive width at least two (nonempty ordinary word and first q positive). This width condition persists under original reverse-and-add.

For each synchronized source/target transition graph, its vertical generator V records (g,p,g', source cut, target cut, G pending high digit, first-cell flag). The target parity is p xor g, and its true head is (0,g'). When g=0 the emitted target raw label is d+e. When g=1 it is d+pending; the next pending is e and the initial pending is 1. All source and target horizontal transitions use the same genuine physical cell gate.

Keep only graph states reachable from the true head and backward-reachable to a true terminal. Every actual transition of a complete physical row is included in this graph. Impose the square relations

    X_source V_right = V_left X_target.

Impose V_start=1 at the real head. At the real terminal:
- F even to even: no extra ordinary target cell, both terminals matched.
- F odd to odd: the source emits its actual center digit z; the target center is raw 2z.
- G even to odd: target raw center is 2 times the last pending high digit.
- G odd to even: the source center emits z; the one extra ordinary target label is z+pending, and the resulting target cut must be matched.

For each such admissible terminal relation impose T_source=V_end X_extra T_target, omitting X_extra if none. These are the literal shifted-reversal boundary rules. Multiplying the column relations cancels the vertical factors by group multiplication, proving equality of the row words at each actual reverse-add. No fixed calendar, stationary seam, or width bound is used.

## Killing all Bad words

The exact Bad language here consists of genuine source rows whose *next actual number* is palindromic. For F, ordinary emitted pair equality is d=e. For G, shifted pair equality is d=pending; at an odd source center the emitted z must also equal the last pending. Real head, actual terminal and positive first raw label are retained as above. For G-even source the target center is unpaired and adds no equality condition.

For every backward-live state of these finite Bad path graphs introduce a group potential W, with W_start=1 at the real head, W_left X=W_right along its edges, and W_end T=1 for every actual terminal. This implies every complete Bad row word is identity by telescoping. Conversely for any assignment of horizontal/terminal labels to a group that kills every complete Bad word, the potentials exist: all prefixes reaching a given live state have a common accepted suffix, and right cancellation makes their products equal. The construction is therefore exact for group assignments killing all Bad paths.

A nonidentity group value on any genuine row would prove that no future raw row can lie in Bad. Its next numerical state (which is positive and nonpalindromic) would be an actual Lychrel seed. No such value exists in the presentation studied here.

## Exact finite reduction

The whole square-plus-Bad presentation has 1122 generator variables, 420 horizontal/terminal row labels, and 14090 relations. The source/target synchronized graphs by (source g, source parity, next g') have these live counts and square/terminal relation counts:

| g | parity (0 even) | g' | live | square edges | terminal relations |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 17 |319|4|
| 0 | 0 | 1 | 17 |323|4|
| 0 | 1 | 0 | 17 |319|40|
| 0 | 1 | 1 | 17 |323|40|
| 1 | 0 | 0 |155|2960|40|
| 1 | 0 | 1 |155|2929|40|
| 1 | 1 | 0 |155|2960|390|
| 1 | 1 | 1 |155|2929|390|

Free/cyclic reduction and canonical relation rotation/inversion remove duplicates. A deterministic Tietze step selects a relation with a generator appearing exactly once, solves it for that generator, and substitutes the resulting word throughout all other relations. Every such step is an exact presentation isomorphism, not a heuristic group-order bound.

The complete run eliminates 1106 generators, with substitution work199421, maximum intermediate word length21, and **16 remaining free generators, no relations**. No resource cap was hit. It is important that the residual group is not itself trivial.

Resolve every original row label by the recorded acyclic substitutions in this free group. For the genuine complete-row graph, choose one prefix word to each backward-live state; compare every alternative incoming path using ordinary free reduction, and check the product of each terminal path with its terminal generator. If alternatives conflicted, their common real suffix would yield a finite actual nonidentity row. None conflicts. All genuine terminal words are identity. Exact final checks cover 20 live row states, 376 ordinary graph edges and 44 terminal gates, across both parities and both true overflow bits. Thus the residual free generators carry only gauge-like degrees of freedom and every complete genuine row has identity value.

**Conclusion.** Every group quotient of this particular time-constant chronological square presentation killing all exact Bad words also kills every admissible positive row of width at least two. This includes nonabelian groups of arbitrary size, not just one chosen finite group. The conclusion does not exclude a different representation (time-dependent conjugations, noncancellative monoids, additional spatial/temporal labels, or other invariants), and gives no general denial of Lychrel existence. The checker is exact finite JavaScript with original carry equations and true centers, not a Lean kernel certificate.
