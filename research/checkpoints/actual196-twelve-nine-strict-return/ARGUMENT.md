# Complete actual pair return — preliminary proof with Lean source

Status: SOURCE_ONLY_UNCOMPILED. This is not a proof of the full 196 conjecture.

For every canonical representation d of orbit(196,k) of width W≥5, the candidate theorem excludes the outer pair [12,9], without restricting the third or later coefficients. Here entries are symmetric decimal digit sums, not individual digits.

1. Head12 rules out a growing incoming edge. The unique nongrowing first two cells force the SAME actual predecessor at k−1, width W, with pair[6,4].
2. A growing incoming edge into [6,4] would contribute delayed residue5 or6 to emitted second4. Its unique nongrowing inverse therefore is the SAME actual predecessor [3,2], still width W.
3. The nongrowing inverse of [3,2] has pair[1,11]. Accepted Actual196OuterOneGlobal bounds the actual head-one second coefficient by10, excluding this arm on that identical actual row.
4. The growing inverse of [3,2] has head12. Writing a=carry(L−1), b=carry(L−2), x=second source coefficient, the equations are a=(x+b)/10 and 2=(x+1)%10+(12+a)%10, with x≤18 and a,b≤1. They force x=9,a=0,b=0. The low second carry is1. L≥4 follows from the accepted actual-predecessor theorem; L=4 identifies carry2 with carry(L−2), contradicting1=0. Hence L≥5 and L+1=W.
5. Composing the exact actual predecessors gives the SAME pair[12,9] at k−3 and a strictly smaller width L≥5. Strong induction on width excludes this case for every W, not only for a bounded collection. The three-two and six-four exclusions are immediate consumers on their actual predecessors.

The Lean source references eight already accepted private constants through the official Lean4.19 private-name constructor. Their proofs are not restated. New work consists of the three small scalar consequences, the three exact actual pair inverses, the strict width return, and the well-founded closure.

Existing checkpoint150/153 exclusions handle [12,9,0], [12,9,2], and [12,9,4]. They do not provide the stated complete pair exclusion. R126's recorded k−7 ancestry also includes [12,9,3c]; the present result would remove that complete pair if verified. M193 checked the historical coordination for an existing pair-cycle claim. No separate agent currently owns this exact obligation.

Remaining obligation: compile this exact source and imported audit under original Lean4.19.0, kernel-replay the produced object, and accept only permitted dependency axioms. No native execution has occurred for this module. No actual occurrence, global closed invariant, or all-time nonpalindromicity result is inferred.
