# Generic bounded 10618 ancestry

Status: COMPLETE SOURCE, UNCOMPILED. This checkpoint contains no native verification result. The accepted earlier exact-fourth cases remain established independently.

## Intended result

For every positive starting number n, time t≥4, and canonical digit representation d of orbit n t with width L≥4, paired columns 0,1,2 equal to 10,6,18 force paired column3 to equal18. Equivalently, every fourth coefficient from0 through17 is impossible under those hypotheses. There is no clock, first-hit, palindrome, residue or finite-graph assumption.

The module is P196.Direct196Nongrowth.Prefix10618Ancestry. Its six public endpoints are three raw actual-carry inverse statements, the exact-four-step obstruction, its later-time transport, and numeric_after_four.

## Bounded carry argument

For one nongrowing cell, write x for the actual source coefficient, l and b for its low and high incoming carries, and u and v for the next low and high carries. The existing exact equation is
out+10*(u+b)=2*x+l+v, with u=(x+l)/10 and b=(x+v)/10.
Every carry and coefficient comes from the same admissible word.

1. An output beginning10,6,18 cannot grow. The accepted first-three-coordinate argument forces the unique nongrowing source prefix5,3,9 and both carries at cut3 equal0. The fourth cell has b=0, hence x+v<10 and u=0. If out≤17, its equation gives x≤8.

2. An output beginning5,3,9 cannot grow. Its unique nongrowing source begins2,11,14, with cut3 low carry1 and high carry0. If u=0, out=2*x+1+v≤8 gives x≤3. If u=1, the two quotient constraints force x=9,v=0 and out=9, contradicting out≤8.

3. An output beginning2,11,14 with fourth≤3 cannot grow. In its growing branch the third source coefficient is5 with low/high carries0/0, or14 with carries1/1. The corresponding fourth emissions are at least5 and4, respectively. The nongrowing branch instead forces source prefix1,5,17.

Thus the bounded raw chain is
(10,6,18,≤17) <- (5,3,9,≤8) <- (2,11,14,≤3) <- (1,5,17).
The final prefix is impossible for a positive one-step output because accepted OuterOneSupport requires second inner coefficient≤first inner coefficient+9, whereas17>5+9.

## Width and number binding

Each raw proof derives source width≥4 from the accepted input_width_ge_four theorem on its distinct first-three output coefficients. Therefore every fourth cell is taken at actual index3<L, including short-width cases. No unsupported width7 or disjoint-mirror premise is introduced.

The canonical transport uses representation_next and canonical_columns_agree for the same source number n and its successor step n. It preserves the full fourth inequality, rather than selecting an unrelated abstract predecessor. The exact-four-step proof uses the canonical rows at times0,1,2,3,4. Three raw pullbacks reach time1; accepted canonical_output_support is then applied to the time0→time1 edge. The later-time theorem shifts by t−4 with the exact orbit_add identity.

## Reused accepted work

The private NGCell/OuterCell/GCell definitions, their three actual extraction lemmas, twenty private coordinate proofs including the first-three carry analysis are copied unchanged from accepted Remaining13 source5c24158d39273ad61af04fb972f54e3c7374353b, accepted at cbb748ddd5e4d6db6839b39d929f3121dc3b5a24. They were private in that module. Their immutable source, byte hash and copied-body hashes are recorded in provenance.json. No new result credit is claimed for these repeated private dependencies.

The sole direct import is the unchanged accepted P196.Direct196Nongrowth.OuterOneSupport. No new inverse queries, graph expansion, orbit computation or native process was performed.

## Audit and continuation

The imported audit contains six full intended-type examples and six axiom prints. PrefixFourLE and Prefix are expanded in the examples, so the width and every numeric coordinate are visible. The source contains no sorry, admit, new axioms or native_decide.

The next verification must use the existing strict target compilation, official same-object replay and imported full-type/axiom audit, retaining the original accepted imports. This checkpoint itself neither activates a branch nor claims Lean acceptance.
