# G42/G47 eighth lower bounds — Root distinct source/API review

Status: CLOSED_SOURCE_API_ONLY; SOURCE_ONLY_UNCOMPILED.
Author: native_and_width. Reviewer: Root.
Selected source e8c50b0b492e8eb9828aad391840e3f7094bd819; full47e21df5b00d055bc5e20a0a48e04ae9005f0860; importedb5ba4fb2aa99c3e535d8ff009570064029e43abb; planf0e147369db96850c0c8cb80a8fa629654dd1a88.
Replay:38 checks,zero failures. All source and audit text, complete provider plan, and source proof were inspected. No Lean execution occurred.

## Public statements

For an actual canonical196 row whose first seven folded coefficients are [10,15,1,16,7,16,2] or [10,15,1,16,16,16,11], coefficient7 is at least9.
Endpoints: Direct196Overflow.COneAOneG42G47EighthLower.actual_g42_eighth_lower and actual_g47_eighth_lower.
Both public types require only the actual canonical row and its head. They impose no width,clock,paired-nine,future-row,or saved-mask hypothesis.

## Fourteen source assessments

1. The Boolean helper is instantiated false for G42 and true for G47; the full audit includes each complete public type and application.
2. Symmetry at indices strictly within the current width excludes widths3through12. The proof uses only n>=13.
3. The established actual numeric width bound supplies t>=19, enough for two actual predecessors and the original filter.
4. Both H and J are obtained from the SAME original orbit history, with full transition maps and exact actual times.
5. Complete raw inverse equalities give H42=[5,7,10,17,13,7,11] and H47=[5,7,10,17,17,17,15].
6. The original4194-filtered raw inverse is retained. The source's universal finite ports check includes every filtered J; it does not assume a computationally pruned mask.
7. The J ports are first14 and seventh8/17 for H42, or6/15 for H47. The common weakened lower bound H7>=5 is sufficient.
8. H starts5 and is flat with A=n. J starts14 and grows with B+1=A. All carry locations use the corresponding row's own width.
9. The accepted growing-emission theorem at J index7 and the exact seventh ports imply H7>=5. Its finite alternatives are explicitly rewritten before arithmetic.
10. The literal H heads give ordinary carry6=0/1 respectively and ordinary carry7=1 in both cases.
11. The SAME H-to-G emission6 forces H's reflected incoming carry7=0.
12. The exact reflected recurrence at7 bounds H7+far8 below10. The private Nat lemma combines H7>=5,far8<=1,and the SAME flat emission7 to prove G7>=9; its five coefficient cases are valid.
13. The predecessor-filter helper is literal from the previously reviewed G46 module after only its private macro-name substitution. This foundational argument is reused, not reproved.
14. The85 qualified provider records are literal from G46, with no pending providers. The graph has86 project nodes,149 project edges, and ordered native events2/0/4/2. Standard Lean imports are not counted as project nodes.

## Observer correction and limits

The initial reviewer checker reported35 passes and3 failures because it counted standard Lean roots as project nodes/edges and cut the reference helper at the wrong textual boundary. Its complete checker/result is preserved separately. Correcting those observer defects gives38/0; no mathematical source, audit, or plan changed.

Root authored the related G46 bound and supplied its comparison bytes. The new G42/G47 source was authored by native_and_width. No inverse search, pruning, original-table evaluation, or scalar enumeration was performed in this review. Both finite kernel checks and the new actual proofs still need Lean compilation. Under a separately accepted paired-nine alternative G7 in{7,16}, these bounds force16; they do not exclude every occurrence or resolve P196.
