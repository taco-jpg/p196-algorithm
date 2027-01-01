# Adjacent-width exact reverse-and-add aliases

`AdjacentWidthAlias.lean` exact source blob ee63646ba076a792fa27896d31ca406a72adfaab. Independently recompiled with Lean 4.19.0, warnings as errors, and official lean4checker; all seven printed endpoints standard axioms only (alias_width propext, other endpoints propext and Quot.sound). Only import FactorSkipRaw, exact public source 96ba92418b1160b8bfd46378a8d172fea9889763 in ../factor-modulus-skip/.

General soundness: an alias walk carries signed cut values a,b and cumulative V. Each step emits longer raw x=9V−b′−a and shorter raw y=9V−b′−10a′ with V′=V+b′−a′. The two true parity terminals are incorporated. Outer-pair telescoping proves
fv(long)−fv(short)=(9V−a)10^width(short)−a,
where fv is the numerical value of all original symmetric column sums. At initial (0,0,0), any actual Realizes witnesses have EQUAL LITERAL reverse-and-add value and widths differing by one. This is stronger than equality merely of folded successor pair sums.

A concrete full two-stock alias family:
longer odd [1] 2^(u+1) [0,18] 16^(v+1), doubled center16;
shorter even [11] 11^(u+1) [9,7] 7^(v+1).
Every actual realization of each pair has the same literal next integer. This raw physical family is the earlier ScalarAliasTwoStocks, now numeric alias soundness verified directly through the general relation. Arbitrary u,v independent.

Mathematical characterization (separate from formal sufficiency): for equal actual next value and adjacent source widths L,L−1, symmetric raw coefficient difference uniquely has d_i=10s_(i+1)−s_i, s endpoints0, s∈{-1,0,1}; symmetry gives the displayed a=s_i,b=s_(L−i),V recurrence. True positivity/growth forces first longer q1 and shorter q11. Interior V∈{0,1,2}; computational reachable graph has 11 states/31 ordinary arcs. Root independently exhaustively checked all small-width numeric overlaps L≤5 and sample nonpal overlaps beginning L7.

Use for constructive time-skew: if a real source safely evolves to a shorter alias of a larger word, first-hit times differ by the elapsed positive time (after their common literal next). Repeating a genuine time-skew recurrence with a fixed finite root would prove existence. That recurrence HAS NOT been established. No decimal Lychrel conclusion is asserted.

Finite diagnostics: FFF head1→head11 alias time-skew has disjoint second-head source/output sets. Candidate fixed calendars with prefix equality were exact acyclic (R8, R13, R14, mixed R8/R13); shortest all-calendar head4 self-compatible T25 has exact empty fifth-column recurrence. All-calendar head3/head4 viability is necessary only. Targeted 360 one-stock / 560 complementary two-stock alias template autonomous samples had no alias reentry before stock contact; not an all-width or all-horizon exclusion. These diagnostics are not Lean certificates. 
