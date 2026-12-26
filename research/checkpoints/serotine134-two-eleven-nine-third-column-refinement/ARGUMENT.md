# TwoElevenNine third-column refinement

## Result and exact scope

This source refines the accepted public TwoEleven clock on the very same admissible folded-column functions v and q that the caller supplies. It imports Foundation and ZeroGapTwoElevenIncomingClock. It does not choose an actual predecessor or introduce an orbit witness.

The single public endpoint preserves the clock's eleven caller types literally and adds only nextColumns q Q 2 = 9. In particular, it retains admissibility of both rows, the complete v-to-q join, the width equation nextWidth v V = Q, the emitted width guard 4 <= nextWidth q Q, and the emitted first two columns 2 and 11. There is no new width, selected-bit or growth caller premise.

The conclusion gives V >= 6, Q >= 7 and V+1=Q. The same q is nongrowing, with prefix [1,5,9+5*b], low cuts [0,0,0,b], and reflected cuts [0,0,1,1]. The bit b is the actual carry q 3, not an independently chosen scalar. The growing v has the following two alternatives.

| Actual q bit | v prefix | Low cuts of v | Reflected cuts of v | Additional condition |
| --- | --- | --- | --- | --- |
| b=0 | [10,4+9*a,5+9*c] | [0,1,a,c] | [1,a,c,h] | a,c,h <= 1; V=6 implies h=c |
| b=1 | [10,4,9] | [0,1,0,0] | [1,0,1,1] | V>=7 and Q>=8 |

The second line is a necessary wrap alternative. The theorem retains it and does not assert occurrence or exclusion of the entire emitted [2,11,9] family.

## Direct use of the accepted public clock

The proof applies two_incoming_two_eleven_clock once to the input v, q, V and Q, with every original premise in its original order. It neither copies that public proof nor executes an accepted proof or native validator.

The clock yields V>=4, Q>=5, V+1=Q, carry v V=1 and carry q Q=0. It fixes q's first columns to [1,5], its low cuts at 1 and 2 to zero, and its reflected cuts at 1 and 2 to [0,1]. It also fixes v 0=10 and carry v 1=1. Its two second-column cases are correlated: v 1=4 with low2=high1=0, or v 1=13 with low2=high1=1. The new proof packages these cases as v 1=4+9*carry v 2 and carry v (V-1)=carry v 2. It preserves that correlation before examining the third column.

The original public type and expanded profile definition are included in the exact input bundle and public-API inspection. The authenticated clock source at de62 has Git blob 5207a3b59edc247497c92b80195729de356335ed. Its accepted status is attributed to the saved issue notification; later saved native metadata supplied by R126 is labeled as a separate handoff. A portable original-object locator is still unresolved. Root's reported request to owners257/179 in issue505 comment8101464514 remains separate from this packet; no original object was acquired or rebuilt here.

## The same nongrowing third cell

At q index 2, the clock supplies low2=0 and reflected2=1. The added emitted-third premise is exactly 9. The byte-identical accepted ng_0_1_9 implication therefore gives

    q 2 = 9 + 5*carry q 3
    carry q (Q-3) = 1.

The proof names the actual low cut b=carry q 3 and obtains b<=1 from carry_bounded on the same admissible q. It retains both b values. The nongrowing width identity nextWidth q Q=Q follows directly from the actual overflow carry zero.

This arithmetic is reused, not re-proved or enumerated. The copied NgCell definition and its ng_cell adapter are identical to the accepted low-level donors, so the old scalar's premise has exactly its original meaning.

## The growing third-column relation

On the supplied v, the low and reflected quotient transitions at index 2 give

    low3 = (v 2 + low2) / 10
    reflected2 = (v 2 + reflected3) / 10.

The growing emission at the same index, rewritten through the full input join and the established second-column correlation, is

    (v 2 + a) % 10 + (4 + 9*a + h2) % 10 = 9 + 5*b,

where a is the actual low2, h2 is the actual reflected2, and reflected3 remains present in the second quotient relation. Every carry is bounded on the same admissible row. No reflected cut is silently set to zero or detached from its quotient.

For b=0, the accepted private growing_five_nine_third is reused byte-for-byte. It yields v 2=5+9*low3 and reflected2=low3. Naming c=low3 and h=reflected3 produces the first public alternative. The remaining high cut h is retained as a bit.

For b=1, only one scalar statement is new: growing_four_thirteen_fourteen. It splits the bounded a and reflected2 into their four bit cases. If a=1, the delayed remainder is at most four, so the sum with another decimal remainder cannot reach fourteen. If a=0 and reflected2=0, the delayed remainder is four and the same upper bound excludes fourteen. The surviving a=0, reflected2=1 case requires v 2 modulo ten to be nine. With v 2<=18 this gives v 2=9. The low quotient is then zero. The reflected quotient 1=(9+reflected3)/10, together with the reflected3 bit bound, forces reflected3=1. Thus the only new scalar antecedent is the retained [10,4,9] wrap alternative.

The complete new declaration, its five exact reversible adaptation frames from the accepted output-nine proof, and a separate bounded diagnostic program/result are provided. The diagnostic was executed once: 304 assignments, one satisfying antecedent, zero failures. Its witness is x=9, low3=0, a=0, reflected2=1, reflected3=1. The static reproducer does not rerun this diagnostic. These finite observations are not Lean acceptance, an orbit search or a replacement for the formal proof.

## Widths come from equal cuts

All stronger widths are derived internally from the actual carry arrays. The initial clock gives Q>=5 and V+1=Q.

| Excluded corner | Equal indices | Incompatible values on the same row |
| --- | --- | --- |
| Q=5 | Q-3=2 | q reflected3=1, but q low2=0 |
| b=0 and Q=6 | Q-3=3 | q reflected3=1, but q low3=b=0 |
| b=1 and V=5 | V-3=2 | v reflected3=1, but v low2=0 |
| b=1 and V=6 | V-3=3 | v reflected3=1, but v low3=0 |

After Q=5 is excluded, Q>=6 and V>=5. In the b=0 case, excluding Q=6 gives Q>=7 and V>=6. At V=6, the reflected3 and low3 indices coincide, yielding the exported h=c corner. In the b=1 case, excluding V=5 and V=6 gives V>=7 and Q>=8. Hence V>=6 and Q>=7 hold uniformly.

Each contradiction is expressed in the source as a typed carry equality, then an explicit equality (0 : Nat)=1 and elimination of that equality. The proof does not ask omega to identify differently written carry indices implicitly. These explicit terms were part of source construction before pairing; there has been no native failure or repair of this candidate.

## Exact reuse and authorship

Six private declarations are copied literally: NgCell, ng_cell, growing_emission and high_transition from accepted TenNineOne; ng_0_1_9 from accepted FiveNineSmall; and growing_five_nine_third from accepted FiveNineNine. Complete donor texts, origins and saved accepted-source ties are in REUSE_AND_DEPENDENCY_BINDINGS and AUTHOR_INPUTS. SOURCE_ASSEMBLY reconstructs the complete current source from its header, these six blocks, the one new scalar, the public proof and footer.

Root assigned the disjoint refinement and proposed preliminary third-column alternatives. R134 authored and checked the current source. R126 owns the separate actual-history composition and confirmed that no competing exact third-column supplier was retained in his authenticated cache; he did not author or approve this refinement. This packet's author checks are not a genuine independent review.

The bounded occupancy record contains the 153-comment snapshot, five default-source queries, cached reuse inspection and exact readback of the appended existing issue505 claim. It records no exact supplier in that inspected scope, not global novelty.

## Interface and downstream boundary

The full public type has twelve explicit callers and is copied literally into the imported audit. Raw and trimmed type maps, hashes, original caller comparison, exact application order and both axiom-print commands are recorded. The source contains one public theorem and seven private declarations: six literal donors and the one new scalar.

The endpoint is generic in admissible folded-column functions. R126's actual-history composition may supply columnSum functions for its unchanged canonical q and v rows, under its own k>=3 history guard. This module returns the full v-to-q column join it received. The actual composer must also retain its external q-to-r full join, canonical identities and time/width equations; none of those are implicitly reconstructed by this generic theorem.

The packet is source-only, with genuine review and native acceptance pending. The imported clock's portable object custody remains a separate unresolved dependency. No original endpoint, binary, production intake, native proof execution or ref action was performed, and the frozen archive and current native cohort are unchanged.
