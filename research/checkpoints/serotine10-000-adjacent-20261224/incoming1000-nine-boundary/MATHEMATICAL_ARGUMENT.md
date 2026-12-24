# Same-history fixed boundaries

All statements below describe the frozen Lean source. Native verification is pending.

Let s be the full actual coefficient row after an overflow, of width N=L+1. The next two additions have terminal carry0, 和 the resulting second coefficient row is at most9 in every position. The profile state at boundaryi packs the low/high carry pair for s 和 the low/high pair for its actual first update. It is therefore a single fixed function of the original history.

Suppose k>0, k+1<N, 和 s(j+1)=9 for every j<k. The actual outer product state is0. Apply the accepted exact E9 description to the first nine edge together with the preceding positive outer edge. The only possible interface is outer label1 和 product state5. The accepted same-endpoint contraction of any positive nine run reduces every prefix to an E9 edge from5. The accepted E9 table has only the self-loop from5. Thus every boundary1 throughk+1 is exactly5, including the interfaces used by the untouched middle.

Reflection i→N−i swaps the two carries in each layer. State5 encodes first pair(0,1) 和 second pair(0,1); its reflected state is10, encoding(1,0) in each layer. This identity uses the actual carry functions 和 N−(N−i)=i. It does not require a new reflected-history choice or a parity premise.

The two boundary intervals cannot overlap: a common position would have to be both5 和10. Hence 2(k+1)<N. Every original middle edge from boundaryk+1 to boundaryN−(k+1) remains present, with its original coefficient. No middle word is replaced or independently realized.

If N=2k+3, the middle is one physical center column x. Its edge is exactly5→10. Ordinary quotient guards allow x∈{15,16,17}; the physical odd center has an even coefficient, so x=16. The new finite scalar check has only19 possible input symbols. The boundary check consumes the already accepted ten-edge E9 description; no transition graph is regenerated.

For an original incoming1000 row q of width L, s is literally nextColumns q L. The existing Incoming1000Prefix theorem gives q(0)∈{10,11}; the exact overflow outer formula gives s(0)=q(0) mod10+1. Since the boundary theorem gives s(0)=1, q(0)=10. The canonical bridge reuses canonical_next_overflow 和 canonical_three_nongrowth_small. The actual196 statements use precisely orbit196(t+4) 和 retain the original carry sequence1000.

No sufficiency statement, seed196 occurrence, orbit closure, or first-hit exclusion is claimed. Root researcher10's separate original-source parity pullback is complementary work, not a premise silently added here.
