# FiveThreeSeven: exact incoming profiles for three residual rows

## Status and scope

This is an R134-authored, Foundation-only source packet. It has three public endpoints with 9, 9, and 11 explicit callers. Every endpoint starts from the supplied SAME canonical actual row at time k, with k>0 and W>=5. The third additionally retains the given bit b<=1. No incoming clock is assumed. Independent source review and native acceptance remain pending.

The source obtains one actual predecessor at k-1, its admissibility, its width L, the exact nextWidth equality, and equality at every output column. All subsequent arithmetic uses that predecessor. Each result exports its actual low and reflected carry cuts, so a later consumer can use the full canonical join without selecting another witness.

## Reuse boundary

Twelve complete private declarations are copied byte-for-byte from authenticated accepted source versions: eight Foundation adapters from TenNineOne, the head-five and growing-small-head lemmas from FiveNineSmall, the small nongrowing second-cell lemma from corrected SixteenNine, and the exact-nine wrap lemma from accepted FiveNineNine. The two saved acceptance receipts in the author inputs bind those exact source bytes to successful original compile/replay/audit stages. Those accepted operations are not repeated.

Two new scalar statements adapt existing private proof bodies with three complete, reversible substitutions each. The source retains the entire original proof bodies while changing the new arithmetic statements. Three further new scalar statements are small quotient/emission implications. Only these five new statements were checked by a bounded program once: 992 assignments, 27 satisfying antecedents, zero failures. This diagnostic is not a Lean proof, a search for actual orbit occurrences, or a replay of an accepted scalar census.

The public TwoEleven clock theorem was inspected from its immutable source. It requires two earlier admissible rows and their whole-column join. The present one-step k>0 theorem does not provide those extra clocks. No copy of its public proof is included, and the theorem is not imported here. R126 coordinates the separate later direct-public-API composition with the stronger history guards retained.

## Nongrowing arithmetic

A nongrowing head5 forces predecessor head2, low1=0 and reflected1=1.

For target [5,3,0], the second cell forces predecessor second11, low2=reflected2=1. The third zero cell then forces predecessor third9, low3=reflected3=1. Hence the predecessor is [2,11,9] with low[0,0,1,1] and reflected[0,1,1,1].

For target [5,7,10], the second cell instead forces predecessor second13, with the same second cuts. The third ten cell forces predecessor third14, low3=reflected3=1. Hence the nongrowing arm is [2,13,14] with the same two cut arrays.

For target [5,7,9+5*b], the second cell again gives13. If b=0, the source directly applies the accepted exact-nine wrap helper at incoming low=1. Its retained inequality forces outgoing low3=1; the column is14 and reflected3=0. If b=1, the new fourteen-cell implication gives column16 and low3=reflected3=1. The combined nongrowing arm is [2,13,14+2*b], low[0,0,1,1], reflected[0,1,1,b]. The actual carry bit remains correlated with the actual column.

## Growing arithmetic

A growing head5 forces predecessor head14 and low1=1. The same reflected first bit enters the delayed second contribution, which is4 or5. This immediately rules out target second3; consequently [5,3,0] has only a nongrowing predecessor.

For target second7, the quotient and emission identities force predecessor second2+9*a and reflected1=low2=a. At the third cell the delayed contribution is (2+9*a+c)%10, with c the same reflected second bit used in the quotient identity. It is at most3. The other remainder is at most9, so a third output14 is impossible.

For third output10, the exact quotient/emission implication gives predecessor third8+9*c and reflected2=low3=c. For third output9, it gives7+9*c with the same cut equality. A growing predecessor of [5,7,9+5*b] therefore forces b=0. Its remaining reflected third cut h is retained as an arbitrary actual bit; no unsupported correlation is imposed.

The growing arms are respectively [14,2+9*a,8+9*c] and [14,2+9*a,7+9*c], each with low[0,1,a,c], reflected[1,a,c,h], and L+1=W. All three witnesses a,c,h are actual carries of the single canonical predecessor.

## Width corners

For [5,3,0], nongrowth gives L=W. If W=5, predecessor column2 is the central column and must be even. Its derived value9 contradicts that condition. The endpoint therefore derives W>=6.

In either growing arm of a [5,7,*] target, L=4 would identify predecessor columns1 and2 by reflection. Neither 2+9*a=8+9*c nor 2+9*a=7+9*c is possible for the retained bits. Thus L>=5.

At L=5, column2 is central. It forces c=0 for8+9*c, and c=1 for7+9*c. The reflected third index L-3 is exactly2, so h=a. At L=6, L-3 is exactly3, so h=c. These are conditions in the public results, not additional caller assumptions.

In the nongrowing affine arm with b=0, reflected3 is0. At L=5 it coincides with low2=1, and at L=6 it coincides with low3=1. Since L=W>=5, those two collisions derive W>=7. The proof explicitly normalizes the indices to2 and3 before using their equalities.

## API and proof-engineering details

The literal imported audit applies all 9, 9, and 11 caller arguments in the source order. Every raw type is byte-identical between source and audit; trimmed full types are retained separately. The source uses an explicitly oriented W=L equality before its one nongrowing width substitution. All other width changes remain equalities rather than ambiguous substitutions. Numeric carry indices are typed explicitly before the small-width contradictions.

All three source axiom prints occur inside the module namespace; the audit uses fully qualified names. No sorry, admit, new axiom, native_decide, unavailable by_contra tactic, accepted-proof execution, original endpoint access, binary read, production intake, or ref mutation is part of this packet.

## Participation and limits

R134 wrote the source, audit, static checker and documentation. Root assigned the precise residual scope and required preservation of the stronger TwoEleven history premise. R126 separately checked the local symbolic cases and width collisions, with no source/API approval, new census or runtime execution. That feedback is recorded as a contribution, not an independent review.

The results are necessary incoming profiles. They do not assert that any listed row occurs, and they do not exclude all three target families. Both permitted modes of the [5,7,*] families remain visible. The current fixed THREE retry and frozen original archive proposal are unchanged.
