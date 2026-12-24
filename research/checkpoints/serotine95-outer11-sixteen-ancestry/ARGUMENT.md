# Earlier ancestry excludes the head (11,16)

## Status

SOURCE_ONLY_UNCOMPILED. This packet contains complete candidate Lean proof bodies for exactly three public endpoints, an explicit imported-type audit, the full mathematical argument, dependency pins, 和 a small calculation of the new scalar equations. No Lean native execution, official gate, imported audit execution, axiom-output review, or replay was performed by this child.

The files are excluded .lean.txt checkpoint artifacts. No active Lean source, branch ref, registry, workflow, or frozen cohort is modified. The earlier generic second-column correlations packet remains unchanged, including its generic 100 alternatives (7,9,9) 和 (16,9,9). P196 remains unresolved.

## Exact public statements

Module: P196.Actual196NongrowthAdjacency.OuterElevenSixteenAncestry

1. output_outer_five_second_le_seventeen:
   for any q 和 L, Admissible L q, 2 <= nextWidth q L, 和 nextColumns q L 0 = 5 imply nextColumns q L 1 <= 17.
2. two_step_outer_eleven_second_ne_sixteen:
   for any q 和 L, Admissible L q 和 (iterPairs q L 2).2 0 = 11 imply (iterPairs q L 2).2 1 != 16.
   There is no supplied width lower bound.
3. actual196_after_two_no_head_eleven_sixteen:
   for every t >= 2 和 every supplied Canonical (orbit 196 t) d L,
   columnSum d L 0 = 11 implies columnSum d L 1 != 16.
   There is no first-hit, palindrome, incoming-clock, finite-range, or particular-digit-function hypothesis.

The audit spells out all quantifiers 和 all hypotheses for these three exact types. Both source 和 audit contain #print axioms for these same three endpoint names.

## Why a genuine output starting with five has second coefficient at most seventeen

Write N for the input width 和 c_i for the actual carry q i. In the nonoverflow branch, the existing folded transition 和 emission APIs give

c_N = (q_0 + c_(N-1))/10 = 0,
next_0 = q_0 % 10 + (q_0 + c_(N-1)) % 10 = 5,

with q_0 <= 18 和 c_(N-1) <= 1. They force q_0 = 2, c_1 = 0, 和 c_(N-1) = 1.

For N >= 2, put a = q_1 和 j = c_(N-2). The actual reflected carry is linked to the second coefficient:

(a+j)/10 = 1,
next_1 = a % 10 + (a+j) % 10,

where a <= 18 和 j <= 1. These equations give next_1 <= 17. The source proves this directly by omega with the original exact physical equations in context. It does not treat j or the preceding high carry as arbitrary external data.

In the overflow branch with N >= 2, the source calls the already accepted
OuterElevenAutomaticHistory.overflow_outer_five_second_le_fourteen.
That bound is consumed directly 和 is not reproved.

If N < 2, admissibility forces N = 1. The hypothesis 2 <= nextWidth together with nextWidth <= N+1 gives output width exactly two. Admissibility of the actual output preserves symmetry, hence its second coefficient equals its first coefficient five. This handles the short-width case without assuming a nonexistent interior column.

## The exact inverse of (11,16)

A growing output has outer coefficient at most ten, by the original overflow outer equation 和 the exact low carry q_0/10. Therefore an output beginning (11,16) must be nongrowing.

The nongrowth outer transition 和 emission force q_0 = 5, c_1 = 0, 和 c_(N-1) = 1. The output width bound transfers to N >= 2. For the second coefficient a = q_1 和 actual j = c_(N-2), the equations are

(a+j)/10 = 1,
a % 10 + (a+j) % 10 = 16,

with a <= 18 和 j <= 1. They force a = 18. The private inverse lemma retains the SAME q 和 proves

carry q N = 0, N >= 2, q 0 = 5, q 1 = 18.

The source uses the full high-carry linkage. It does not apply the even_no_overflow_inverse theorem whose high-carry-zero hypothesis is unavailable here.

## Two actual predecessors are impossible

Let T = iterPairs q L 1 和 R = iterPairs q L 2. Admissibility is propagated from the same q along both actual transitions.

An admissible row with outer coefficient eleven cannot have width one, because its only coefficient would be a central coefficient 和 therefore even. Thus R has width at least two without adding a statement hypothesis.

Supposing R begins (11,16), the private inverse applied to the actual transition T -> R forces T to begin (5,18) 和 gives T width at least two. But the first public bound applies to the actual transition q -> T 和 gives T's second coefficient at most seventeen. This is a contradiction.

This argument needs an actual earlier predecessor. It does not remove the generic single-stage admissible input head (11,16) from the separate clock-classification theorem.

## Transfer to the original 196 orbit

For t >= 2, let n = orbit 196 (t-2). The original orbit_positive theorem gives n > 0; canonical_exists supplies canonical digits for that actual integer. Their column sums form an admissible initial pair row.

The original iterPairs_representation theorem produces canonical digits of orbit n 2 together with the exact physical two-step pair representation. The original orbit_add theorem identifies orbit n 2 with orbit 196 t. Finally, canonical_columns_agree identifies only the physical columns of that produced representation with the caller's arbitrary canonical d 和 its width L.

The odd outer coefficient again supplies L >= 2, so both physical columns zero 和 one can be transferred. Applying the second public endpoint completes the original196 consumer. No claim is made about irrelevant infinite digit tails, 和 no search or census of orbit prefixes enters the proof.

## Independent scalar calculation 和 intended-type review

The saved scalar-equation-check.json enumerates only the new first/second coefficient equations with coefficients bounded by eighteen 和 the actual high transition enforced. It finds nineteen scalar solutions for the nongrowth outer-five equations, with largest emitted second coefficient seventeen. The inverse equations for output (11,16) have the single scalar solution input0=5, input1=18, low1=0, high1=1, high2=0.

This is computational scalar evidence, not complete-word realization or Lean verification. The candidate Lean proof uses the physical equations with omega, rather than importing the calculation.

Source inspection found no sorry, admit, custom axiom, native_decide, unbounded heartbeat option, or unfinished proof body. All theorem hypotheses have the intended original widths 和 row functions. The first endpoint alone assumes output width at least two; the second 和 third derive it from the odd outer coefficient 和 the retained center condition. The source uses a finite maxHeartbeats value of 4000000.

## Exact dependencies 和 saved boundary

The single direct import is the accepted OuterElevenAutomaticHistory module, read at immutable commit
411262013f7d3d9c9ae8134b63919050575d7fd0:

- Path: lean/P196/Actual196NongrowthAdjacency/OuterElevenAutomaticHistory.lean
- Git blob: 275ff45a342f12e507c4d74adb084f237555b8c4
- Reused public endpoint: overflow_outer_five_second_le_fourteen

Its PrefixObstruction import supplies canonical_columns_agree. The inspected exact PrefixObstruction blob is bddb63494cb05566e4013ecc37bb0ad00c35c7d6. The original Foundation supplies canonical_exists, orbit_positive, orbit_add, iterPairs_representation, iterPairs_admissible, canonical_admissible, admissible_next, 和 the physical carry/emission equations.

The source packet is complete for handoff. The remaining verification obligation is real Lean compilation with the exact accepted dependency objects, execution of the complete imported audit, axiom validation, 和 the parent's strict/official gates. This task was explicitly source-only; no native error has been observed because no native attempt was authorized for this child.
