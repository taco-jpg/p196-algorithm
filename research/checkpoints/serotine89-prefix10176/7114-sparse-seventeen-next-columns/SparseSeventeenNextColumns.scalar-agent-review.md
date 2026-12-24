# SparseSeventeenNextColumns static binding review

**PASS_STATIC_BINDING.** Source remains **SOURCE_ONLY_UNCOMPILED**. No concrete binding, specification, or evident elaboration defect identified. This review did not invoke Lean or a checker.

Source: `SparseSeventeenNextColumns.lean.txt`, 12618 bytes, SHA256 `2d4aa63f6446b77bad443f9143179d25f93a03ee445c105396f81cc30a6f3ee6`.

Audit: `SparseSeventeenNextColumns.expected-audit.lean.txt`, 1734 bytes, SHA256 `0306b4af02a4623a8795befe474f1ad62c5b45dbbb8e3315be07c0a7c493ec3c`.

## Physical binding

The same C→D→E→F→Q edges are retained throughout, with widths W,W,W,W+1,W+1. Imported fourth correlations select C3=D3=E3=18,F3=8 from Q3=17. For W=5, symmetry identifies C1=C3; for W=6, C2=C3. Their prefix values exclude both cases, establishing W≥7 before index6 is accessed. All subsequent original cuts remain valid when reflected indices overlap.

The low carries at index4 are (1,1,1,0) for C,D,E,F. Under Q4≠18, the accepted fifth refinement gives the same carries at index5. The first propagation result then gives E's low carry at6 equal to1 和 F's equal to0.

At index5, C/D/E high quotients use output W−5 和 inlet W−6; F uses output W−4 和 inlet W−5. At index6, E uses output W−6/inlet W−7 和 F uses output W−5/inlet W−6. The growth emissions correctly pair E5 with E4, then E6 with E5. Both zero-propagation calls preserve these original cuts; the second uses the first call's actual inward-cut conclusions.

The remaining helper applications bind D5/E5/F5/Q5 和 C5/D5/E5/F5 in their declared orders. The public ten-refinement requires **Q4=17 和 Q5=10**. E's inward cut at W−6 stays free. No unconditional Q5=10 or future adjacency is asserted.

## Contract checks

The three private helpers are copied verbatim from the frozen 4141-byte fragment. The entire source declaration type equals the audit example type after whitespace normalization. All22 expected named arguments are explicitly applied in order.

Read only the relevant accepted interfaces: SparseSeventeenForward (`ab8a0a90…`, root-reported run51684400477), FourthChain7114's correlation type/public header, 和 PhysicalTransport's original local/transition headers. No dependency proof was repeated. Actual elaboration, kernel acceptance, axiom output, 和 resource sufficiency remain the separate native gate's responsibility.
