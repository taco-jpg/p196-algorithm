# SAME [1,0,11,2] incoming fourth-column refinement

Status: SOURCE_ONLY_NOT_RUN; P196 UNDECIDED.

For one admissible p at width L>=4, retain the complete caller nextColumns(p,L)[0..3]=[1,0,11,2]. The copied accepted first-three private closure gives growing source [10,9,1], low carries (1,1,0), reflected first/second carries (0,0), and nextWidth=L+1. This first-three classification is not claimed as new research.

Set N=p(3), c=carry(p,4), h=carry(p,L-3), H=carry(p,L-4). On the SAME physical predecessor, the new fourth equation and exact transition quotients are c=N/10, h=(N+H)/10, N%10+(1+h)%10=2, with N<=18 and H<=1. The new scalar Lean lemma yields exactly (N,c,h)=(1,0,0) or (10,1,1). H is retained as a bounded carry. Thus the full source prefixes are [10,9,1,1] or [10,9,1,10].

The theorem retains admissibility, fitted width, all four original output equalities, zero carry, growth and width identities, first-three correlation and both fourth alternatives. No arbitrary prefix witness is identified with orbit196. A separate actual constructor must apply this result to the canonical predecessor of the already retained SAME [1,0,11,2] row, then use the accepted TenNineOne public endpoint with its positive-clock and width premises and both original predecessor alternatives.

The 10-declaration first-three closure is copied byte-for-byte from accepted source5a32c1cbfc6e175f293d1e24c09443a19173fdb8; historical resource options are not copied. The new source uses current default proof limits. A bounded38-assignment check corroborates only scalar arithmetic; no prefix query, census, or original-orbit computation was run.
