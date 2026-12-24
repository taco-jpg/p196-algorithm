# rec0 returns and reachability from 196

Status: complete Lean draft; compilation, official kernel replay and endpoint axiom audit are pending. P196 remains unresolved.

## Exact mathematical argument

Write P(q,C)=template 0 q C and N(q,C)=val 10 P(q,C), using the existing P8UniversalPump definitions and literal phase tables. The imported cap has coefficient sum386 and the tile sum180. Thus sum(P(q,C))=772+360q+sum(C). The complete raw return

    wordIter T (P(q,C)) = P(q+e,C)

therefore fixes the actual ordinary seed modulo9. Exact raw-word/ordinary semantics are imported from orbit_wordIter. A nonzero time residue modulo6 forces3|N; when T=160 this also forces sum(C)=2 modulo3. Divisibility by3 is preserved at every ordinary step, while every actual196 iterate is nonzero modulo3. Hence every such160-step returned seed orbit is disjoint from every196 iterate, at independent times. No coefficient bounds, symmetry or reserve lower bound is needed for this necessary residue result.

For the physical clock, nextCore absorbs two20-coefficient tiles and the actual marker, which has length1 at even phases and0 at odd phases. Thus

    length(coreIter 0 C T) = length(C)+40T+(T+1)/2.

Under the existing eight-phase return format and sufficient reserve, reference_core_return identifies the same word with (T+e) tiles around C. The lengths give T=80e. A proved sharp RawShield supplies the same result by the existing exact lifting theorem. If the ordinary seed orbit intersects196, forward divisibility preservation gives3 not dividing N, so6|T. Consequently240|T and3|e.

## Scope

This excludes a connection from the rec0T160 construction to the actual196 orbit. It does not exclude decimal Lychrel existence in that family. T240 remains compatible with the modular restriction; no returning centre or reachability witness is supplied. The clock theorem retains boundedness, the existing8|T format, and either conservative reserve or an actual proved shield.

## Source correspondence

- lean/P196/P8ReturnReachability/Residues.lean: literal return, ordinary residues and complete orbit separation.
- lean/P196/P8ReturnReachability/Clock.lean: exact centre length and period/gain accounting.
- lean/P196/P8ReturnReachability/Bridge.lean: necessary240-step period for an actual orbit intersection.
- lean/registry.d/P8ReturnReachability.json: exact endpoints and hypotheses.

The underlying paper mass filter is credited to reports/Agent14ChargeSaturation.md and docs/CERT_SPEC_Q01.md; paper overflow accounting is credited to results/P8Rec0_T14_Refund_Ledger.md. Existing P8UniversalPump, P8SharpShield, PaperLength, Agent315 and Agent423 formalizations are imported unchanged. The distinct N152 separation theorem provided an established composition pattern.

## Checkpoint and verification

Claim: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021377587
Base: f0226331937874c910faa84d6bf48c4f426e94a3
Research branch: research/494839-p8-return-reachability

The local execution environment went offline before compilation. A branch-specific GitHub Actions workflow invokes the unchanged canonical tools/verify.py --changed gate, with one compiler/replay worker and replay batches of one. It uses the pinned toolchain and official checker through the repository verifier. The successful receipt and generated catalogs will be committed to the research branch only after the gate passes. A draft is not a checked theorem.

Remaining work: collect the actual compiler/replay result, fix any errors, review exact theorem statements, and publish only accurately labelled results. The full centre-return existence problem remains open. No old UNKNOWN SAT query was restarted.

Independent mathematical scope review found the residue argument and ordinary-seed indexing sound; source-level review and kernel verification remain separate obligations.
