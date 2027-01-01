# Uniform-carry rigidity for stateful tag macros

Independent analytical pivot after the productive A->B->C family failed to give a closed finite state set. Not an all-time existence proof and not Lean-checked.

## Theorem (backward functional stock)

Consider a fixed physical rule with T ordinary clocks, g growth clocks, input and output caps P_s,P_t, deletion length r and retained raw-letter map f: A -> {0,...,18}, not necessarily injective. Let delta=r+|P_s|-|P_t| be the true alignment shift. Suppose there is an ordinary interior interval on which both physical carry streams are spatially constant separately at each of the T clocks (their low and high values may differ and may change with time). Use only indices whose entire g-step shift cone and tag comparison remain in this interval. If g+delta>0, the corresponding interior stock has a periodic prefix and a bounded terminal exceptional part, with period and exceptional length bounded in terms of |A|^(g+max(0,delta)), independent of width.

Proof. At F the exact bulk equation is q'_i=2q_i-9(l+h). At G it is q'_i=q_i+q_(i-1)-9(l+h), with l,h the constant incoming/outgoing carries on the respective digit streams. The shift in G is the actual new leading digit shifting the high stream. All constant offsets can be propagated through the composition, giving
q_i^(T)=2^(T-g) sum_{j=0}^g binom(g,j) q_(i-j)+K,
where K is an integer determined by the uniform phase carries and macro calendar, not by i. The tag comparison is
f(q_(i+delta))=2^(T-g) sum_{j=0}^g binom(g,j) q_(i-j)+K.
Because delta>-g, the f argument is not the oldest variable q_(i-g). The oldest variable has nonzero coefficient 2^(T-g). Hence q_(i-g) is uniquely determined over the integers by the later window q_(i-g+1),...,q_(i+max(0,delta)), without any invertibility assumption on f or reduction modulo 9.

Take the consecutive windows of length d=g+max(0,delta). A permitted transition between overlapping windows satisfies the displayed equation. Every vertex has at most one predecessor, since the dropped oldest letter is uniquely determined by the successor. There are at most |A|^d vertices. A finite path with no repeated vertex is bounded by this cardinality. If it repeats a vertex, the intervening segment is a directed cycle. A path cannot enter that cycle from an outside vertex (each cycle vertex already has its cycle predecessor). It may depart the cycle once, after which it cannot enter any cycle or repeat a vertex. Consequently it begins on a periodic cycle, with at most |A|^d subsequent nonperiodic transitions. Translating back to letters adds at most a fixed d boundary margin. All assertions apply to the ordinary interval on which the exact uniform-carry equations hold.

This is not a graph scan. It rules out unbounded genuinely aperiodic stock in any fixed macro of this kind even if the head state changes and the retained-letter map is noninjective. For a finite stateful rule list the bounds are uniform over rules satisfying these hypotheses. It does not rule out periodic-stock Lychrel constructions, nonuniform carry interiors, repeated carry-domain walls, tag maps on richer variable-length blocks, or effective shift delta<=-g. In particular a finite phase state cannot obtain genuine nonperiodicity solely from a uniform-carry pointwise retained map with forward deletion.

## Constructive consequence

The exact two-growth productive rules in README use periodic stock; they demonstrate physical transfer but not a renewal. A genuine nonperiodic tag construction should use spatially varying carry words as internal stock, or a multi-column map whose exact oldest-variable equation is not uniquely solvable. The cut-monoid theorem in README permits both noninvertible maps and state-dependent variable deletions, but physical guard coverage must actually be exhibited. No closed system is supplied.
