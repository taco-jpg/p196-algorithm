# rec0 return certificates and reachability from 196

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source 906458d586bf16d6b0717afaa9f8c3516a873377. P196 remains unresolved.

## Exact mathematical argument

Write P(q,C)=template 0 q C and N(q,C)=val 10 P(q,C), using the existing P8UniversalPump definitions and literal phase tables. The imported cap has coefficient sum386 and the tile sum180. Thus sum(P(q,C))=772+360q+sum(C). The complete raw return

    wordIter T (P(q,C)) = P(q+e,C)

therefore fixes the actual ordinary seed modulo9. Exact raw-word/ordinary semantics are imported from orbit_wordIter. A nonzero time residue modulo6 forces3|N; when T=160 this also forces sum(C)=2 modulo3. Divisibility by3 is preserved at every ordinary step, while every actual196 iterate is nonzero modulo3. Hence every such160-step returned seed orbit is disjoint from every196 iterate, at independent times. No coefficient bounds, symmetry or reserve lower bound is needed for this necessary residue result.

For the physical clock, nextCore absorbs two20-coefficient tiles and the actual marker, which has length1 at even phases and0 at odd phases. Thus

    length(coreIter 0 C T) = length(C)+40T+(T+1)/2.

The first two cap coefficients uniquely distinguish all eight phases. A conservative-reserve trajectory or an actual RawShield supplies the terminal phase template, so the complete returned word forces phase zero again and8|T. With sufficient reserve, reference_core_return identifies the same word with (T+e) tiles around C. The lengths give T=80e. A proved sharp RawShield supplies the same result by the existing exact lifting theorem. If the ordinary seed orbit intersects196, forward divisibility preservation gives3 not dividing N, so6|T. Consequently240|T and3|e.

## Scope

This excludes a connection from the rec0T160 construction to the actual196 orbit. It does not exclude decimal Lychrel existence in that family. T240 remains compatible with the modular restriction; no returning centre or reachability witness is supplied. For positive time, the final actual wordStep output bounds every coefficient by18, so the literal returned centre supplies its own bound. Zero-time equality separately forces zero gain. The strongest clock theorem therefore requires only the complete raw return and either conservative reserve or an actual proved shield. Coefficient bounds, phase closure and8|T are derived.

## Source correspondence

- lean/P196/Periodic/Rec0/ReturnReachability/Residues.lean: literal return, ordinary residues and complete orbit separation.
- lean/P196/Periodic/Rec0/ReturnReachability/Clock.lean: exact centre length and period/gain accounting.
- lean/P196/Periodic/Rec0/ReturnReachability/Phase.lean: exact phase identification from the two-coefficient cap prefix.
- lean/P196/Periodic/Rec0/ReturnReachability/Admissibility.lean: bounds derived from the final actual word and exact zero-time handling.
- lean/P196/Periodic/Rec0/ReturnReachability/Bridge.lean: necessary240-step period for an actual orbit intersection.
- lean/P196/Periodic/Rec0/ReturnReachability/Trace.lean: exact lifting and all-time safety from one finite protected source trajectory.
- lean/P196/Periodic/Rec0/ReturnReachability/Numerical.lean: terminal numeric/literal equivalence and exact finite-length search correspondence.
- lean/P196/Periodic/Rec0/ReturnReachability/Reentry.lean: complete finite counterexample to backward closure of the protected class.
- lean/P196/Periodic/Rec0/ReturnReachability/Check.lean: executable actual-trajectory certificate, soundness and exact completeness for protected positive-time returns.
- lean/P196/Periodic/Rec0/ReturnReachability/Charge.lean: target divisibility by 11 after at least six steps and the necessary odd-centre alternating-sum restriction.
- lean/registry.d/periodic/rec0/return-reachability/P8ReturnReachability.json: exact endpoints and hypotheses.

The underlying paper mass filter is credited to reports/boundaries/complement-compatibility/complemented-centre-modular-feasibility.md and docs/history/certificates/literal-return-clock-and-growth.md; paper overflow accounting is credited to results/boundaries/renewal-ledgers/p8-rec0-collar-refund.md. Existing P8UniversalPump, P8SharpShield, PaperLength, Agent315 and Agent423 formalizations are imported unchanged. The distinct N152 separation theorem provided an established composition pattern.

## Checkpoint and verification

Claim: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021377587
Base: f0226331937874c910faa84d6bf48c4f426e94a3
Research branch: research/494839-p8-return-reachability

The local execution environment went offline during this run. Verification was recovered through a dedicated research-branch GitHub Actions workflow. The first three modules passed run51515212464 at source15412ba3821f450af03f424cc7848ed11d9fd5ca. The workflow invokes the unchanged canonical tools/verify.py --changed gate, with one compiler/replay worker and replay batches of one. It uses the pinned toolchain and official checker through the repository verifier. Each successful run commits its matching receipt and generated catalogs to the research branch only after the gate passes. A draft is not a checked theorem.

The latest exact source-bound receipt is reports/periodic/period-eight/return-reachability-from-orbit196/evidence/verification.json. Compilation, official replay and endpoint axioms are separate fields, with source hashes and the base commit. Coverage is changed-source-only, not a full repository replay. The full centre-return existence problem remains open. No old UNKNOWN SAT query was restarted.

Independent exact-source review passed for the initial three-module checkpoint and the complete five-module strengthening at source6398770918534fac369439a43fb0cee1fce94b70. No statement that a positive decimal Lychrel seed or a palindrome in196's orbit has been found is made.

## Verification history

- Source15412ba3821f450af03f424cc7848ed11d9fd5ca: three modules,20 endpoint entries; canonical changed-source build, official replay, axiom audit, catalog and reference checks passed in run51515212464. Independent exact-source semantic review passed.
- Sourceb63da6d1c77ed8525291f4ba8cf799cf46cdebff: phase extension and two stronger Bridge endpoints passed independent source review. Its workflow was rejected before Lean execution because a generated YAML block had been duplicated by string-replacement interpolation. The workflow literal insertion was corrected; that infrastructure failure is not a Lean proof failure.
- Source6398770918534fac369439a43fb0cee1fce94b70: all five modules passed the canonical changed-source gate in run51516248265; three freshly replayed modules, two unchanged checked keys,37 endpoint audits. Catalog/reference checks and independent exact-source review passed. Checkpoint64afc4248cc9f7557b69d8f31280f85c98e3165d was published on main; normal verify run51516948103 also passed.
- The continuation retains the same canonical verifier and pinned toolchain. Its receipt is created before catalog generation so it is included in the inventory.

## Per-seed finite trajectory

Trace.lean defines TraceShield(q,T,C) using only the actual finite trajectory of this one source. At every n<=T it must equal template(phaseIter(0,n),1,D_n) for an actual bounded residual word D_n. No other initial centre or starting reserve is quantified. Exact insertion along that trajectory yields every larger reserve; a complete return supplies all macro-boundaries, and the lifted finite trace covers each intermediate ordinary time. trace_return_lychrel remains conditional on both this finite protection and the full returned word. The original displayed reserve can be small or zero: protection is a property of the actual word. trace_reference_clock and trace_intersection_period240 reuse the checked conservative clock after lifting. The paper argument is credited to reports/boundaries/centre-renewal/coupled-defect-packet.md and the original N10 insertion lemma.

Admissibility.raw_return_centre_symmetric derives C.reverse=C from any positive-time full return, using existing pairs_reverse, reverse_rp and template_injective_core. Thus boundedness and symmetry restrictions remove no positive-time raw-return candidate. At T=0,e=0, arbitrary asymmetric centres do return, so positivity is essential for this search restriction.

## Exact numerical-return reformulation

Numerical.lean imports the existing ReverseAddInverse.symmetric_value_injective theorem. Its list adapter follows the already verified V3NumericalReturn/Bridge.lean application at source9d74a17303f094e88d4192e3f1a50b989facff65 (issue476 comment8021639783); no foundational injectivity theorem is reproved.

The new template_value_phase_and_length uses exact canonical normalization: the first two normalized cap digits distinguish all eight phases. Equal numerical values of two protected templates therefore force equal phases. Canonical digit length is raw coefficient length plus the phase marker length, so their raw lengths agree. This structural step needs bounded centres but no symmetry. Existing fixed-length bounded symmetric injectivity then supplies literal equality in the return application.

protected_numeric_return_iff_raw_return assumes a bounded symmetric C, actual terminal protection wordIter(T,P(q,C))=template(phaseIter(0,T),1,D) for bounded D, and positive target reserve q+e. It equates the exact ordinary numerical return with the complete raw return. No clock, phase closure, intermediate protection, endpoint length or positive-time premise is added. Terminal protection alone suffices for this equivalence, but not for all-time safety.

shielded_numeric_return_iff_raw_return uses an actual universal RawShield and q>=qmin to supply terminal protection and positive reserve. Positivity follows by applying that universal shield at time0 with the empty centre; it cannot be inferred from an arbitrary nonempty centre. shielded_return_exists_iff_numeric preserves any specified centre length L and proves that the bounded-symmetric numerical search loses no positive-time literal candidate.

trace_numeric_return_certificate combines the terminal equivalence with the entire per-seed TraceShield, a positive time and a positive target reserve. It derives the exact clock and a positive ordinary Lychrel seed conditionally on that complete finite protected trajectory and exact numerical equality. No candidate satisfies these obligations in this package.

## A failed backward-protection argument

Reentry.lean contains an explicit119-coefficient symmetric source, all entries at most18, whose complete actual wordStep is template7 1 [0]. Its prefix[4,6] excludes every rec0 template at every phase and reserve. This refutes one-step backward invariance of the protected class. It does not refute a stronger assertion using a complete returned orbit, and supplies no Lychrel witness. The inverse-carry equations are prior work in reports/boundaries/inverse-returns/binary-emitter-gate.md. Complete schoolbook normalization and an independent BigInt/digit calculation checked the exact finite word before Lean verification.

All extension sources were preserved remotely before verification. Repaired sourceced1e76c1d8cac2d0124a08a7c7d154c941c4544 passed run51518580788: eight selected modules built, five fresh official replays plus three unchanged checked keys,55 endpoint audits, with only the three permitted standard axioms. Catalog and reference checks passed. Independent exact-source semantic review passed for51faf17c79ac825ece5ff343933fbf235ed4f8c4; the repair only reduces the displayed congrArg beta redexes before the same rewrites, leaving every statement unchanged. Checked checkpoint8eac9e026b19eb26355cae8fb85df967fb1dc8dc preserves the receipt. Concurrent main2444c69616bf22aed70d623b2cbc2ec0b98e368b, including its verified V3 numerical bridge, is retained during integration.

Source51faf17c79ac825ece5ff343933fbf235ed4f8c4 failed its first build gate in run51518136880: the prefix rewrite retained a congrArg beta redex. The unchanged Trace theorem built successfully, but no replay or final axiom pass is inferred from that partial build. Explicit reduction before rewriting repaired the elaboration issue without altering theorem statements; the full changed-source gate subsequently passed onced1e76c1d8cac2d0124a08a7c7d154c941c4544.

## Executable per-seed certificate

Check.lean evaluates one actual wordStep per transition and checks every row, including time0 and timeT, against its complete phase-correct one-tile frame. A total drop/take extracts the centre; complete list equality rejects an incorrect frame. checkB checks positive time, positive target reserve, bounded symmetric source centre, the finite protected trace and exact numerical closure. checked_certificate reuses Numerical.lean to give literal closure, the exact clock, positivity and ordinary Lychrel safety. No universal shield is needed for this check. No concrete accepted input is supplied. The additional extractCentre_template, guardB_complete, run_complete, run_of_traceShield, checkB_complete and checkB_iff prove that the executable predicate accepts exactly the stated positive-time, positive-target-reserve, bounded symmetric actual protected raw-return specification. Completeness still includes the actual intermediate TraceShield premise; it does not assert that a terminal return alone supplies that protection. All ten checker endpoints passed the subsequent exact-source gate.

Coordination continues in existing open issue481 after issue476 reached GitHub's2500-comment cap: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022288595 . Prior claim/result links remain in476. The separate q11/T240 shield is documented in reports/periodic/period-eight/sharp-240-step-shield.md.

The first combined checkpoint1892b2ad7faf453e1e3845a1d47aafd8f179ee13 failed its Check module build in run51520458782. The pinned Lean Bool API uses and_eq_true_iff for Iff.mp/mpr; the draft mistakenly used the underlying proposition-equality theorem and_eq_true. The correction changes no executable predicate or mathematical statement. A failure-only diagnostic build now preserves full source errors without changing or replacing the canonical gate. Independent exact-source review passed for the shield and checker soundness; the six completeness additions were also source-reviewed separately and passed the subsequent compilation/replay gate.

The corrected source4b1a58ca797b59fb66e2bc66ac3f5b360a9666b7 passed run51521307358/job159225539941. All ten Check endpoints and all65registered Reachability endpoints were audited; its one new Check module was freshly replayed. The combined receipt records24selected modules,14fresh replays plus10unchanged accepted keys,111audited endpoints across Reachability, SharpShield240 and the preserved V3 bridges. This is scoped changed-source coverage, not a full-repository replay or111new mathematical discoveries. Catalog and local-reference checks passed. Checked checkpoint308a8fb12bbbe28b9de5fee517e0c6bc825a1bdd preserves the receipt.

## Odd-centre charge restriction

Charge.lean is a thin application of the existing AstraModular six-step ordinary divisibility theorem, PaperMod11 word algebra, RootedAllPhaseMod11 value/charge identity and PaperX07Predecessors ordinary-orbit bridge. It does not reprove those mechanisms.

For every literal rec0 return at T>=6 with odd C.length, raw_return_odd_centre_mod11 gives alternatingSum(C)%11=4. No shield, symmetry, chosen clock, reserve or moving-cap-family premise is assumed. Any needed coefficient bounds follow from the actual positive-time return. The exact exterior charges are24 for cap0 and44 for tile0, so the complete odd-centre template charge is48-88*q-alternatingSum(C). Existing ordinary divisibility forces the returned target's charge to vanish modulo11.

This restriction must not be imposed on even centres. It also does not import the T160 modulo3 restriction into T240: the latter has a different modulo9 clock. No candidate, all-length exclusion or P196 verdict is supplied. The three Charge endpoints passed compilation, official kernel replay and endpoint axiom audit at source `906458d586bf16d6b0717afaa9f8c3516a873377`. The retained [source-bound receipt](return-reachability-from-orbit196/evidence/verification.json) records 25 selected modules, one fresh replay plus 24 unchanged accepted keys, and 114 endpoint entries across four projects, including all 68 P8ReturnReachability endpoints. This is changed-source coverage, not a new whole-repository verification.
